"""Rebuild every proof in an empty directory and audit the result.

python3 verify.py            compile and check everything
python3 verify.py records    compare the files and the stored records, without Lean
python3 verify.py tests      run the exact examples only
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
LEAN = ROOT/"lean"
CHECKS = ROOT/"checks"
RECORDS = ROOT/"evidence"
DIGESTS = RECORDS/"SHA256SUMS"
VERSION = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
COPIES = ("Access", "Bands")
TRUST = {"propext", "Classical.choice", "Quot.sound"}
LOGS = ("Statements", "Routes", "Inspect")
AXIOMS = re.compile(r"'(\S+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
# Each edit changes a statement and must break its proof.
WRONG = [
    ("Halves", "allThr ρ ≤ 1 / 2 := by", "allThr ρ ≤ 1 / 3 := by"),
    ("Thresholds", "0 < weakThr ρ := by", "weakThr ρ < 0 := by"),
    ("Extend", "splitThr (part ρ f) θ ≤ δ / mass ρ f)", "splitThr (part ρ f) θ ≤ δ * mass ρ f)"),
    ("Joint", "testValue ρ o δ' 1 < ⊤} < δ) ∧", "testValue ρ o δ' 1 < ⊤} ≤ δ) ∧"),
    ("Losses", "∂(gmat m d) + ε := by", "∂(gmat m d) - ε := by"),
    ("Likelihood", "(weakThr ρ ≤ δ → (∀ A L J r, ¬Solves", "(weakThr ρ ≤ δ → (∀ A L J r, Solves"),
    ("Converse", "(h : Solves ρ δ A L J r) : δ < weakThr ρ := by", "(h : Solves ρ δ A L J r) : δ < weakThr ρ / 2 := by"),
    ("Shares", "      2 * K * ((n : ℝ)⁻¹", "      K * ((n : ℝ)⁻¹"),
    ("Shape", "allThr ρ = curve ρ B 0 := by", "allThr ρ = curve ρ B 1 := by"),
    ("Three", "nullCurve l 0 = 5 / 12 := by", "nullCurve l 0 = 1 / 2 := by"),
    ("Growth", "(2 * Real.log (n + 2) / (n + 2))) atTop (𝓝 1) := by", "(Real.log (n + 2) / (n + 2))) atTop (𝓝 1) := by"),
    ("Rare", "∧ (1 - ε) / 2 ≤ allThr (oneMark (rare ε)) := by", "∧ 1 / 2 ≤ allThr (oneMark (rare ε)) := by"),
]


def need(ok, reason):
    if not ok:
        sys.exit("FAILED: " + reason)


def listing():
    paths = [p for d in (LEAN, CHECKS, ROOT/"tests") for p in d.rglob("*")
             if p.is_file() and ".lake" not in p.parts and "__pycache__" not in p.parts]
    paths += [RECORDS/(n+".log") for n in LOGS]
    paths += [ROOT/n for n in ("verify.py", "README.md", "PROOFS.md", "VERIFY.md")]
    return "".join(f"{sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT).as_posix()}\n" for p in sorted(paths))


def imports(text):
    return re.findall(r"^import (\S+)$", text, re.M)


def modules():
    """Every module of the repository with its imports inside the repository."""
    text = {".".join(p.relative_to(LEAN).with_suffix("").parts): p.read_text()
            for p in LEAN.rglob("*.lean") if ".lake" not in p.parts}
    for name, body in text.items():
        need("." not in name or name.split(".")[0] in COPIES, "unexpected folder for " + name)
        code = re.sub(r"(?m)^#print axioms .*$|--.*$", "", re.sub(r"(?s)/-.*?-/", "", body))
        need(not re.search(r"\b(axiom|admit|sorry|sorryAx|unsafe|native_decide|run_cmd|extern|opaque)\b", code),
             "unexpected declaration in " + name)
    deps = {n: [m for m in imports(b) if m in text] for n, b in text.items()}
    for name, body in text.items():
        for m in imports(body):
            need(m in text or m.startswith("Mathlib."), f"unknown import {m} in {name}")
    need(set(imports(text["All"])) == {n for n in text if "." not in n} - {"All"}, "All.lean does not import every module")
    return deps


def audit(logs, deps):
    """Check the saved or fresh outputs of the three check files."""
    want = re.findall(r"^#print axioms (\S+)$", (CHECKS/"Statements.lean").read_text(), re.M)
    seen = AXIOMS.findall(logs["Statements"])
    need([n for n, _ in seen] == want, "axiom reports differ from the list of statements")
    for name, axs in seen:
        need(set(filter(None, re.split(r",\s*", axs))) <= TRUST, "unexpected axiom behind " + name)
    text = logs["Inspect"]
    need({m for m, _ in re.findall(r"^MODULE (\S+) (\d+)$", text, re.M)} == set(deps), "inspected modules")
    found = re.findall(r"^AXIOMS (.*)$", text, re.M)
    need(len(found) == 1 and set(found[0].split()) == TRUST, "unexpected axiom")
    need(re.search(rf"^PASS {len(deps)} modules, ", text, re.M), "inspection summary")
    need("Proof dependency routes passed." in logs["Routes"], "proof routes")
    need(not any(re.search(r"error:|warning:|sorryAx", t) for t in logs.values()), "diagnostic in a record")
    return re.search(r"^PASS (.*)$", text, re.M)[1]


def environment(packages, out):
    """Check the revisions and the compiler. LEAN_COMPILED can name a faster copy of the compiled packages."""
    copy = Path(os.environ["LEAN_COMPILED"]).resolve() if os.environ.get("LEAN_COMPILED") else None
    pins = json.loads((LEAN/"lake-manifest.json").read_text())["packages"]
    need(len(pins) == 9, "dependency count")
    paths = [str(out)]
    for p in pins:
        repo = packages/p["name"]
        rev = subprocess.run(["git", "--no-optional-locks", "-C", str(repo), "rev-parse", "HEAD"],
                             stdout=subprocess.PIPE, universal_newlines=True).stdout.strip()
        need(rev == p["rev"], "wrong revision of " + p["name"])
        print("Pinned", p["name"], rev, flush=True)
        paths.append(str(copy/p["name"] if copy else repo/".lake/build/lib/lean"))
    need(any((Path(p)/"Mathlib.olean").exists() for p in paths), "no compiled Mathlib, run lake exe cache get in lean/")
    lean = os.environ.get("LEAN_BIN") or shutil.which("lean")
    need(lean, "lean is not on the command path")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths), LEAN_NUM_THREADS="2")
    version = subprocess.run([lean, "--version"], cwd=LEAN, env=env, stdout=subprocess.PIPE, universal_newlines=True).stdout.strip()
    need("version 4.33.1," in version and VERSION in version, "wrong compiler: " + version)
    print(version, flush=True)
    return lean, env


def compile_all(lean, env, out, deps, jobs):
    """Compile each module after its imports. Every warning is an error, and only axiom reports may be printed."""
    def one(name):
        path = LEAN/(name.replace(".", "/")+".lean")
        target = out/(name.replace(".", "/")+".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        r = subprocess.run([lean, "-DwarningAsError=true", "-R", str(LEAN), "-o", str(target), str(path)],
                           cwd=LEAN, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, universal_newlines=True)
        return r.returncode, r.stdout

    done, running, waiting, reports = set(), {}, set(deps), 0
    with ThreadPoolExecutor(jobs) as pool:
        while waiting or running:
            for name in sorted(waiting):
                if len(running) < jobs and all(m in done for m in deps[name]):
                    running[pool.submit(one, name)] = name
                    waiting.discard(name)
            need(running, "import cycle")
            for task in wait(running, return_when=FIRST_COMPLETED)[0]:
                name = running.pop(task)
                code, text = task.result()
                need(code == 0, f"{name} does not compile\n{text[-4000:]}")
                need(not AXIOMS.sub("", text).strip(), f"unexpected output in {name}\n{text[-2000:]}")
                for _, axs in AXIOMS.findall(text):
                    reports += 1
                    need(set(filter(None, re.split(r",\s*", axs))) <= TRUST, "unexpected axiom in " + name)
                done.add(name)
                print(f"Checked {name} ({len(done)}/{len(deps)})", flush=True)
    print("Compiled", len(done), "modules with", reports, "axiom reports", flush=True)


def run_check(lean, env, name):
    r = subprocess.run([lean, "-DwarningAsError=true", str(CHECKS/(name+".lean"))], cwd=CHECKS, env=env,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, universal_newlines=True)
    text = re.sub(r"(?m)^\S*?(\w+\.lean:\d+:\d+: )", r"\1", r.stdout)
    need(r.returncode == 0, f"{name} fails\n{text[-4000:]}")
    return text


def reject_changes(lean, env, out):
    for name, old, new in WRONG:
        body = (LEAN/(name+".lean")).read_text()
        need(body.count(old) == 1, "stale changed statement for " + name)
        path = out/"Wrong.lean"
        path.write_text(body.replace(old, new))
        r = subprocess.run([lean, str(path)], cwd=out, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, universal_newlines=True)
        need(r.returncode != 0 and "error" in r.stdout and "unknown module" not in r.stdout, "a changed statement was accepted in " + name)
        print("Rejected a changed statement in", name, flush=True)


def kernel(env, out, names, jobs):
    tool = shutil.which("leanchecker", path=os.pathsep.join([str(Path(os.environ.get("LEAN_BIN", "")).parent), os.environ["PATH"]]))
    need(tool, "leanchecker is not on the command path")

    def one(name):
        r = subprocess.run([tool, name], cwd=out, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, universal_newlines=True)
        return name, r.returncode, r.stdout
    with ThreadPoolExecutor(max(1, jobs//2)) as pool:
        for name, code, text in pool.map(one, names):
            need(code == 0, f"kernel replay of {name}\n{text[-2000:]}")
    print("Replayed", len(names), "modules in the Lean kernel", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("mode", nargs="?", default="all", choices=["all", "records", "tests", "digests"])
    parser.add_argument("--jobs", type=int, default=4, help="modules compiled at once")
    parser.add_argument("--save", action="store_true", help="write new records instead of comparing")
    args = parser.parse_args()
    if args.mode == "digests":
        return print(listing(), end="")
    if args.mode in ("all", "tests"):
        subprocess.run([sys.executable, "-B", str(ROOT/"tests/exact.py")], check=True)
        if args.mode == "tests":
            return None
    deps = modules()
    if not args.save:
        need(DIGESTS.read_text() == listing(), "the files differ from evidence/SHA256SUMS")
        print("Matched", len(DIGESTS.read_text().splitlines()), "file digests", flush=True)
        old = {n: (RECORDS/(n+".log")).read_text() for n in LOGS}
        print("Records:", audit(old, deps), flush=True)
    if args.mode == "records":
        return print("Stored records only. Nothing was compiled.")
    packages = Path(os.environ.get("MATHLIB_PACKAGES", LEAN/".lake/packages")).resolve()
    with tempfile.TemporaryDirectory(prefix="separation-") as tmp:
        out = Path(tmp)
        lean, env = environment(packages, out)
        compile_all(lean, env, out, deps, args.jobs)
        logs = {n: run_check(lean, env, n) for n in LOGS}
        print("PASS", audit(logs, deps), flush=True)
        reject_changes(lean, env, out)
        kernel(env, out, sorted(n for n in deps if "." not in n and n != "All"), args.jobs)
        if args.save:
            RECORDS.mkdir(exist_ok=True)
            for n in LOGS:
                (RECORDS/(n+".log")).write_text(logs[n])
            return print("Saved new records. Update evidence/SHA256SUMS with verify.py digests.")
        for n in LOGS:
            need(logs[n].split() == old[n].split(), "fresh output differs from the record of " + n)
    print("PASS fresh build, axioms, routes, kernel replay and changed statements")


if __name__ == "__main__":
    main()
