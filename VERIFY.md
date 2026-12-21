# Replay instructions

Run from the root of a clean checkout.

```sh
python3 -B verify.py
```

## Pinned environment

Use Python 3.10 or later, Bash, Git, cmp, elan, Lean and Lake. Only the Python standard library is needed. The [toolchain](lean/lean-toolchain) selects Lean 4.33.1 at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The [Lake configuration](lean/lakefile.toml) and [lock file](lean/lake-manifest.json) pin mathlib v4.33.1 at `0df444a360eaa60ab8c11dca51a86af692955474` plus eight packages. Use the matching leanchecker executable in the toolchain's bin directory.

If there is no dependency cache, the driver runs `lake exe cache get` under lean/. Allow network access and sufficient disk space for first use. For an offline replay set `MATHLIB_PACKAGES` to the absolute path of a directory containing the nine pinned Git checkouts with their built libraries. Put the pinned compiler on PATH or set `LEAN_BIN` to its absolute path. The recorded replay used the offline route on Linux x86-64 and Python 3.12.11. First-use network provisioning was not tested.

## What runs

1. [verify.py](verify.py) validates the [source inventory](evidence/sources.sha256), module order and imports. It runs [exact.py](tests/exact.py) on finite examples.
2. [check.sh](lean/check.sh) uses [dependencies.py](lean/dependencies.py) to match all nine Git HEADs to their pins. It checks the compiler version and commit, and compiles every local module in [dependency order](lean/modules.txt) with warnings fatal. It uses a fresh temporary directory and replaces the ambient Lean import path.
3. [Routes.lean.in](lean/Routes.lean.in) checks selected paths from 14 endpoints by inspecting declaration bodies, including theorem proofs, within the project namespace. It checks expected absences as well. For instance `boundary` reaches the strict loss improvement and departure from a ball. It takes the bounded comparisons as inputs. See [PROOFS.md](PROOFS.md). The paths do not interpret hypotheses or establish mathematical independence.
4. Lean's own `leanchecker -v` must report exactly the requested module for each of the 28 project modules. Each replay checks the declarations in the environment of its imports. This is a second check using Lean's kernel. It does not rebuild mathlib or provide an independently implemented kernel.
5. [inspect_reports.py](lean/inspect_reports.py) compares the exact ordered names of the 103 reports to the declarations in each source file. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The driver also tests that a forbidden axiom, renamed result, empty log and duplicated report sequence are rejected. It checks the complete source inventory again.

The final line of a successful fresh replay is

```text
Fresh Lean and exact checks passed.
```

## Exact examples and negative controls

The independent diagnostic script uses integers and rational numbers. The seeded matrix examples use 120 cases in dimension two. The code evaluates the weighted bracket directly in both orders and compares their sum to the squared-difference formula. Negative overlap or unequal gradient Grams can give the wrong sign. A singular target tests the inverse multiplication order and the orthogonal completion. The coupling grid checks scalar combinations. Opposite noises with equal residuals meet both individual budgets and violate the sum budget. A second example passes all coordinate prices and fails a strictly positive matrix price.

The pair examples check distinct representatives with overlapping supports, and show why a one-sided mark gap can destroy a vertex tie. A synthetic price table on all five partitions of three labels tests the refinement order and the distinction between arbitrary partitions and binary partitions. Its prices are constructed test data. It makes no claim that this table is realized by a particular Gaussian model. The last grid uses 256 positive rational softmax rescalings. A tied group that fails to beat a rival keeps positive mass outside the group. A two-by-two game shows the danger of assuming minimax equality on nonconvex cells.

No example estimates a critical ratio or replaces a proof.

## Saved evidence and trust

`python3 -B verify.py tests` checks the source inventory and examples only. `python3 -B verify.py records` verifies the [record hashes](evidence/records.sha256), parses the [clean transcript](evidence/clean.log) and repeats the report damage tests. It runs neither the examples nor Lean. The archived log covers the source and proof replay, before the final documentary record hashes are made.

The allocation used node-local copies for speed. [mirror.py](evidence/mirror.py) compared each regular file in the initial mirror with its counterpart in the toolchain or dependency installation. The [mirror record](evidence/mirror.log) contains the resulting digests and a separate byte comparison by SHA-256 for leanchecker added to the local copy. `LEAN_BINARY_MIRROR` is a deployment override for those verified import directories. Leave it unset in ordinary use. The tools trust the compiler, cached imports, interpreter and host. Checking the pinned HEADs cannot authenticate the dependency binaries or untracked changes. The manifests are integrity checks relative to a trusted copy, without a signature.
