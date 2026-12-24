# Partial separation in multinomial regression

Lean companion for Joshua Nunley's paper, [Hexagon 2612.05541](https://hexagonmath.org/abs/2612.05541).

A multinomial model can lose its finite maximum likelihood estimate while two classes are still inseparable. In a proportional Gaussian design the paper identifies which pairs of classes can split, the groups that must stay together, the best joint margin, and the limits of maximum likelihood fits before, at and after the first split. It allows a fixed number of observed features, whose coefficients can be charged or left free.

[From the paper to Lean](PROOFS.md) · [Reproducing the checks](VERIFY.md) · [Statements as Lean displays them](evidence/Statements.log)

## What is proved

All numbered results of the paper, Theorems 1 to 4 and 9, Corollaries 5 and 10 and Lemmas 6 to 8, are proved in Lean, without unproved hypotheses. So are the formulas, constants and examples in the text around them that the table lists.

| Claim in the paper | Lean |
|---|---|
| Theorem 1, thresholds of pairs and partitions, strict separation, and maximum likelihood within the groups | `class_partition` |
| Theorem 2, least cost of a unit margin, best margin, laws of nearly optimal fits, support fraction | `joint_margin` |
| The matrix test is equivalent to one displacement | `testValue_eq`, `Affordable.passes` |
| Theorem 3, one rotation for every test and for sets of pairs | `rotate`, `pair_frame` |
| Theorem 4, the matrix Gaussian min–max theorem | `ordered`, `Ordered.chain`, `Ordered.agree` |
| Corollary 5, convex losses | `convex_rotate` |
| Lemma 6, correcting small errors on every row | `correct_margin` |
| Lemma 7, keeping a specified pair apart | `pair_split` |
| Lemma 8, extending a conditional split | `refine_split` |
| Theorem 9, the limiting maximum likelihood equations, their unique solution exactly below the first split, and divergence from the first split on | `likelihood` |
| The full likelihood beyond the first split: limit of the least loss, laws of the groups, limit of the fitted probabilities | `likelihood_groups` |
| Corollary 10, symmetric classes: thresholds, best margin, orthonormal coefficients, limiting laws | `symmetric_classes` |
| Labels without signal: the one-dimensional formula, two classes, `c(0) = 5/12` for three classes, growth like `2 log k / k` | `nullCurve_formula`, `nullCurve_two`, `nullCurve_three`, `nullCurve_growth` |
| Mixtures at the vertices of a simplex: the curve and the limiting test error | `blend_curve`, `symmetric_error`, `blend_error` |
| The symmetric multinomial teacher satisfies the assumptions of Corollary 10 | `teacher_law`, `teacher_exchangeable` |
| A rare third class: bounds on both transitions, which differ when the class is rare enough | `rare_class`, `rare_early`, `rare_apart` |
| The finest separable partition changes at most `k - 1` times | `finest_changes` |

No file contains `sorry`, an added axiom or `native_decide`.

## Replay

You need Python 3.10 or later, Git and [elan](https://github.com/leanprover/elan).

```sh
cd lean
lake exe cache get
cd ..
python3 verify.py
```

This compiles every module in a new directory with warnings as errors, follows every constant to its axioms, compares the displayed statements with the stored ones, replays this paper's modules in the Lean kernel and checks that changed statements are rejected. `python3 verify.py records` checks the stored records without Lean. See [VERIFY.md](VERIFY.md).

## Folders

* [lean](lean) holds the modules of this paper. [Classes.lean](lean/Classes.lean), [Joint.lean](lean/Joint.lean), [Likelihood.lean](lean/Likelihood.lean) and [Symmetric.lean](lean/Symmetric.lean) contain the main theorems and are good places to start.
* [lean/Access](lean/Access) and [lean/Bands](lean/Bands) are copies of modules from [projection-access](https://github.com/joshnunley/projection-access) and [empty-bands](https://github.com/joshnunley/empty-bands). Only their import lines differ. [checks/copies.py](checks/copies.py) has the commits and compares the copies with them.
* [v1.0.0](https://github.com/joshnunley/multinomial-separation/tree/v1.0.0) is the companion cited by version 1 of the paper. Its 28 modules are unchanged here.

## Who wrote this

Joshua Nunley directed this work. OpenAI Codex (GPT-6) contributed extensively to the mathematics and the writing of the paper, and wrote the 28 modules of v1.0.0. Claude (Anthropic) formalized the results for random samples, their limits and the examples in Lean (97 of the 125 modules in `lean/`, not counting the file that imports them all), working from the written proofs by Codex. The two source repositories state who wrote the copied modules. No human has independently reviewed the Lean files.
