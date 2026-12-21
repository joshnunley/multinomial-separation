# Partial separation in multinomial regression

Proof companion for Joshua Nunley's paper, version 1.0.0.

A model can lose its finite maximum likelihood estimate while two classes are still inseparable. In a proportional Gaussian design, the paper identifies which class pairs can split, the groups forced to stay together, the limiting fitted probabilities and the behavior of near optimizers at the first split. It allows a fixed number of signal features and an optional intercept. The noise coefficient Gram is a variable and may be singular. A separate hard-margin result identifies a training law and a support fraction.

**Verification is partial.** The [proof map](PROOFS.md) distinguishes each checked implication from its inputs. In particular the Gaussian interpolation, continuity and existence of the covariance coupling, passage between the population and the sample, and existence of the matrix multiplier need the written arguments. No numerical calculation enters a theorem.

## Start here

* [Unique finite block fit](lean/Unique.lean) proves existence and uniqueness from a finite linear design with no nonzero weak separator.
* [Partial separation](lean/Sample.lean) starts from the individual block minima and a strict separator of the groups. It identifies the full loss infimum and proves nonattainment. [Fitted probabilities](lean/Probability.lean) bounds the total distance to the conditional fits by twice the excess loss.
* [The first boundary](lean/Boundary.lean) handles departure from any fixed norm ball given a weak population witness, a pair of bounded comparisons and a vanishing optimization error.
* [Specified pair](lean/Retain.lean), [refinement](lean/Assemble.lean) and [thresholds](lean/Hierarchy.lean) check different stages of the classification argument. The proof map lists the intervening steps.
* [Matrix sign](lean/Interpolation.lean), [cell order](lean/Cells.lean) and [completion](lean/Completion.lean) check three parts of the comparison and its application.

## Replay

Use Python 3.10 or newer, Git, Bash and elan. From a clean checkout run

```sh
python3 -B verify.py
```

The driver checks [source hashes](evidence/sources.sha256), runs [exact diagnostics](tests/exact.py), compiles all 28 project modules with Lean 4.33.1, audits named axiom reports and selected proof dependencies, and replays the modules through Lean’s kernel. See [reproduction details](VERIFY.md) and [recorded output](evidence/clean.log).

As a finite example take two groups, {1,2} and {3}. For a row of label 1 with exponentiated scores (2,3,1), adding log m to the first two logits gives probabilities (2m,3m,1)/(5m+1). The conditional probability vector is (2/5,3/5,0). Their distance in the sum of absolute values equals 2/(5m+1). No finite positive m suppresses the third class entirely. The code tests this identity on a grid of exact rational probabilities. The theorem treats linear scores simultaneously on all rows.

## Provenance

This companion includes all local proof sources. The price argument adapts the separation method in the author's *Multiclass separation at every real margin*. That paper studies an orthonormal frame and independent uniform labels. No theorem or build artifact from that repository is required here. The manuscript discusses Panchenko's positivity principle and prior Gaussian comparisons. It does not require the author's projection law.

Joshua Nunley directed the research. OpenAI Codex (GPT-6) contributed extensively to the arguments, writing, proof code, verification and technical review. Model review is distinct from human review.
