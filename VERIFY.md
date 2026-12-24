# Reproducing the checks

```sh
cd lean
lake exe cache get
cd ..
python3 verify.py --jobs 8
```

Use Python 3.10 or newer, Git, and Lean with Lake from elan. [lean-toolchain](lean/lean-toolchain) selects Lean 4.33.1, and the [lock file](lean/lake-manifest.json) selects mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its eight dependencies. `MATHLIB_PACKAGES` can name another directory with the same Git checkouts and their compiled files, and `LEAN_BIN` another path to the compiler. `LEAN_COMPILED` can name a copy of the compiled packages on a faster disk, with one folder for each package. The recorded run used such a copy on a node of a Linux cluster.

## What the command does

1. It runs the exact examples in [tests/exact.py](tests/exact.py).
2. It compares every file with [evidence/SHA256SUMS](evidence/SHA256SUMS), and checks that no module declares an axiom or contains `sorry`, `native_decide` or similar.
3. It checks the compiler commit and the revisions of the nine dependencies.
4. It compiles all modules, copied ones included, into a new temporary directory. Warnings are errors. A module may print only axiom reports, and these may name only `propext`, `Classical.choice` and `Quot.sound`.
5. [checks/Statements.lean](checks/Statements.lean) displays the main definitions and statements with their axioms. [checks/Routes.lean](checks/Routes.lean) follows references between theorems and checks that some are present and others absent. [checks/Inspect.lean](checks/Inspect.lean) visits every constant of every module, follows all references through mathlib and lists the axioms it reaches. The outputs must equal the stored ones in [evidence](evidence).
6. It changes twelve statements, one at a time, and checks that Lean rejects each changed file.
7. It replays each module of this paper with `leanchecker`, which sends the compiled declarations through the Lean kernel again. The copied modules are not replayed here. Their own repositories do that or describe their checks.

`python3 verify.py records` does step 2 and checks the stored outputs, without Lean. `python3 verify.py tests` runs the examples only.

`python3 checks/copies.py --check DIR` compares the copied modules with their sources, where `DIR` holds clones of the two source repositories.

## What is trusted

The checks trust the Lean compiler and kernel, the compiled mathlib files from the cache, Python, and the machine. The digests detect changes to a known copy and are not signatures. A successful run says that the displayed statements follow from the three axioms above. [PROOFS.md](PROOFS.md) says how the statements relate to the paper.

## Exact examples

[tests/exact.py](tests/exact.py) uses integers and rational numbers only.

* The seeded matrix examples use 120 cases in dimension two. They evaluate the weighted bracket of the interpolation argument in both orders and compare the sum to the formula with squared differences. A negative overlap or unequal gradient Grams can give the wrong sign.
* A singular target tests the order of multiplication by the inverse and the orthogonal completion.
* The coupling grid checks scalar combinations of two fits. Opposite noises with equal residuals meet both individual budgets and violate the budget of the sum. A second example passes all coordinate prices and fails a strictly positive matrix price.
* The pair examples check distinct representatives with overlapping supports, and show why a one-sided gap of the marks can destroy a tie of vertices.
* A constructed price table on all five partitions of three labels tests the order of refinement and the difference between arbitrary and binary partitions. No claim is made that a Gaussian model has these prices.
* A grid of 256 positive rational rescalings tests the distance between full and conditional probabilities. A tied group that does not beat a rival keeps positive mass outside the group.
* A two-by-two game shows that a minimax equality can fail on cells that are not convex.

They are examples, not proofs, and no Lean theorem uses them.
