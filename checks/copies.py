"""Copy the published modules this development uses, with only their imports renamed.

Each source is a public repository at a fixed commit. Pass the folder that holds the clones.
With --check, nothing is written and every copy is compared with its source.
"""
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent / "lean"
SOURCES = {
    "Access": ("projection-access", "56cf4b77c06987b555c1e49f4ae91bbf41c8214b"),
    "Bands": ("empty-bands", "c7da10ed03adb2cf11c4f48f977b5d89a7c9b4c3"),
}
# Modules used directly. Everything they import from the same two sources is copied too.
ROOTS = {
    "Access": ["Alignment", "Fields", "Limit", "Samples", "Shade", "Smooth", "Sums"],
    "Bands": ["TameEvent"],
}
IMPORT = re.compile(r"^import (\S+)$", re.M)


def files(clones, folder):
    name, commit = SOURCES[folder]
    repo = clones / name
    run = lambda *a: subprocess.run(["git", "-C", str(repo), *a], check=True, capture_output=True, text=True).stdout
    names = [p for p in run("ls-tree", "--name-only", f"{commit}:lean").split() if p.endswith(".lean")]
    return {p[:-5]: (lambda p=p: run("show", f"{commit}:lean/{p}")) for p in names}


def main():
    args = [a for a in sys.argv[1:] if a != "--check"]
    check = "--check" in sys.argv
    clones = Path(args[0])
    tree = {folder: files(clones, folder) for folder in SOURCES}
    # A module of empty-bands imports its own modules and those of projection-access.
    scope = {"Access": ["Access"], "Bands": ["Bands", "Access"]}
    text = {}

    def place(folder, module):
        return next((f for f in scope[folder] if module in tree[f]), None)

    def add(folder, module):
        if (folder, module) in text:
            return
        source = tree[folder][module]()
        text[folder, module] = IMPORT.sub(
            lambda m: f"import {f}.{m[1]}" if (f := place(folder, m[1])) else m[0], source)
        for m in IMPORT.findall(source):
            if f := place(folder, m):
                add(f, m)

    for folder, modules in ROOTS.items():
        for module in modules:
            add(folder, module)
    bad = []
    for (folder, module), body in sorted(text.items()):
        path = HERE / folder / f"{module}.lean"
        if check:
            if not path.exists() or path.read_text() != body:
                bad.append(f"{folder}/{module}")
        else:
            path.parent.mkdir(exist_ok=True)
            path.write_text(body)
    extra = [str(p.relative_to(HERE)) for f in SOURCES for p in sorted((HERE / f).glob("*.lean"))
             if (f, p.stem) not in text]
    print({f: sum(k[0] == f for k in text) for f in SOURCES}, "different:", bad, "extra:", extra)
    if bad or extra:
        sys.exit(1)


if __name__ == "__main__":
    main()
