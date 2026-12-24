# From the paper to Lean

Section and theorem numbers are those of *Partial separation in multinomial regression*. Declarations have the prefix `MNL.` unless another one is given. The [stored output](evidence/Statements.log) shows the main definitions and statements exactly as Lean displays them, with the axioms behind each result.

## Setting

* A row is `Row η κ = (η → ℝ) × κ`, the marks $T$ and the label $l$. `Model ρ o` lists the assumptions on its law `ρ`: finite second moments, positive definite $\mathbb E\,TT^\top$, every label possible given the marks, and either a constant among the linear combinations of the marks or no one-sided combination. `o` is the optional free row of the coefficients, whose mark is one.
* `data ρ n d` is the law of `n` independent rows and an independent standard Gaussian $n\times d$ matrix. `scores x Q L` is $XQ+TL$.
* The paper uses orthonormal coordinates on the space $E$ of centered scores. The code uses the original class coordinates and coefficients whose rows sum to zero, `Flat`. The change of coordinates is orthogonal and leaves Gram matrices, norms and costs unchanged. `sqn` is the squared Frobenius norm.
* `Keeps (even κ t) l y` is $y\in K_l(t)$. `Holds` says that every row of the sample does this. `charge` is the cost of a fit, without the free row, `leastCost` the least cost of a unit margin and `best o c` the best margin at cost at most `c`.
* `Affordable ρ δ t A L` is the test over all prices $P$, `testValue ρ o δ 1` is $V_\delta$. `Fits ρ δ A P N b R` says that $N\sim N(0,A)$ is independent of the row `b` and that $\mathbb E RR^\top\preceq\delta A$. `Passes` says that such a displacement puts the scores in the cones. `Affordable.passes` and `Passes.affordable` prove that the two are equivalent.
* `Weak ρ δ A L` is membership of $\mathcal W_\delta$. `pairThr`, `weakThr`, `splitThr` and `allThr` are $\tau_{ij}$, $\delta_0$, $d_\pi$ and $\delta_{\rm all}$. Partitions are Mathlib's `Setoid`.
* `W2` is the quadratic Wasserstein distance. `code` embeds scores, marks and label isometrically in a Euclidean space in which two distinct labels are at distance one.
* "With high probability" is written out as convergence of a probability to zero or one along sequences `N j`, `D j` with `N j → ∞` and `D j / N j → δ`.

## Section 2, comparison

* **Theorem 3.** `rotate` in [Losses](lean/Losses.lean) is the comparison of minima, and `pair_frame` in [Frames](lean/Frames.lean) the one for compact sets of pairs, under the weaker premise with probability $e^{-o(n)}$. Both are stated with explicit order of quantifiers: for each error there is a size from which the bound holds for all domains and all losses with the given constants. The proof starts from a Gaussian comparison with positive overlaps in [Access](lean/Access), and goes through one Gram matrix ([Contract](lean/Contract.lean)), all Gram matrices ([Rotate](lean/Rotate.lean)) and frames.
* **Theorem 4.** `ordered` in [Saddle](lean/Saddle.lean) gives the four values in order in mean, with their concentration. `Ordered.chain` is the statement in $L^1$ and `Ordered.agree` the equality of all values when the primary problem has no gap. `value_exists` covers convex–concave payoffs. [Middle](lean/Middle.lean) and [Grid](lean/Grid.lean) compare the two middle values through the ordinary payoff on cells of both roots.
* **Corollary 5.** `convex_rotate` in [Convex](lean/Convex.lean). The domain is a compact convex set in any topological vector space, so that extra coordinates are allowed.

## Section 3, from the population to the sample

* **Lemma 6.** `correct_margin` in [Repair](lean/Repair.lean), with an exponentially small probability of failure.
* **Samples to population.** `necessity` in [Necessity](lean/Necessity.lean), with [Typical](lean/Typical.lean), [Transfer](lean/Transfer.lean) and [Extract](lean/Extract.lean): coefficients of bounded size that are met with probability bounded below have a limit that is a population fit.
* **Population to samples.** `sufficiency` in [Sufficiency](lean/Sufficiency.lean) for every convex row loss, from `convex_rotate`, and [Exact](lean/Exact.lean) with Lemma 6 for every row at once.
* **The coupling** of two witnesses is `couple` in [Couple](lean/Couple.lean). Its fixed point uses Brouwer's theorem, which Mathlib does not have. `Ball.brouwer` in [Brouwer](lean/Brouwer.lean) proves it, from the volume argument in [Retraction](lean/Retraction.lean).
* **Uniqueness.** [Single](lean/Single.lean) for noise, paid coefficients and displacement, and [Free](lean/Free.lean) for a free intercept.
* **Theorem 2.** `joint_margin` in [Joint](lean/Joint.lean) has all parts: convergence of the least cost in $[0,\infty]$, finiteness exactly above $\delta_{\rm all}$, the best margin, the unique $A$, $L$ and $R$ with $\mathbb E RR^\top=\delta A$, the limits of the parameters, of the training law in $W_2$ and of the fresh law for all nearly optimal fits, and the fraction of rows with a tight comparison for exact minimizers ([Least](lean/Least.lean), [Delete](lean/Delete.lean), [Support](lean/Support.lean), [Fraction](lean/Fraction.lean)). An empty minimum is infinite. A nearly optimal fit is one whose cost is at most `c j`, for any sequence `c j` that tends to the least cost.

## Section 4, splits

* **Lemma 7** is `pair_split` in [Vertex](lean/Vertex.lean), with the two cases of the assumption on the marks in [Pair](lean/Pair.lean) and [Vertex](lean/Vertex.lean). **Lemma 8** is `refine_split` in [Extend](lean/Extend.lean).
* **Theorem 1.** `class_partition` in [Classes](lean/Classes.lean). The identities between the thresholds are in [Levels](lean/Levels.lean), [Thresholds](lean/Thresholds.lean) and [Halves](lean/Halves.lean), strict separation of a partition with coefficients of any size in [Finest](lean/Finest.lean), the absence of weak separators inside a group in [Rigid](lean/Rigid.lean), and the likelihood of the sample in [Estimates](lean/Estimates.lean). `Split π x` collects the simultaneous conclusions for one sample. `estimate_below` and `estimate_above` give the remark on the existence of the full estimate on the two sides of $\delta_0$.

## Section 5, maximum likelihood

* **Theorem 9.** `likelihood` in [Likelihood](lean/Likelihood.lean). `Solves ρ δ A L J r` is the system of equations. In the paper's notation `J` is the matrix of the quadratic penalty on the displacement and `r` is the proximal displacement. `likely_exists` and `Likely.unique` treat the population problem, `Likely.solves` derives the equations from first order conditions ([Variation](lean/Variation.lean), [Equate](lean/Equate.lean), [Balance](lean/Balance.lean)), and [Converse](lean/Converse.lean) proves that a solution is an optimal fit and that there is none for $\delta\ge\delta_0$. `diverge` is the divergence of nearly optimal fits from $\delta_0$ on, the endpoint included.
* **After the first split.** `likelihood_groups` in [Shares](lean/Shares.lean) is the discussion after Theorem 9, for a ratio different from all pair thresholds. The least average loss tends to $\sum_g p_g J^{(g)}_{\delta/p_g}$. For every nearly optimal fit, the centered coefficients and scores of each group have the limits of that group, the average probability outside the group of the row vanishes, and the joint law of the rows and the fitted probabilities tends to the mixture, tested on bounded continuous functions that are Lipschitz in the probabilities. `leak_dist` is the identity for the distance of the two probability vectors, and [Mixture](lean/Mixture.lean) has the decomposition of the excess loss.

## Section 6, symmetric classes

* **The assumption.** `Exchangeable ρ o B` says that the marks apart from the optional intercept are the vector $T\in E$ in orthonormal coordinates, given by the matrix `B`, and that the law of $(T,l)$ does not change when all classes are permuted. `B = 0` is the case without paid marks. `curve ρ B` is $f$, `value ρ B t b` the expression whose minimum over $b$ it is, `shrink b` is $q=1/\sqrt{1+b^2}$, and `nullCurve l` is $c$.
* **Corollary 10.** `symmetric_classes` in [Symmetric](lean/Symmetric.lean) has all parts. The reduction to scalars is in [Exchange](lean/Exchange.lean), [Turn](lean/Turn.lean) and [Scalar](lean/Scalar.lean), the inverse formula and the thresholds in [Shape](lean/Shape.lean), and the best margins with the limits of nearly optimal fits in [Dilate](lean/Dilate.lean) and [Maximal](lean/Maximal.lean). [Near](lean/Near.lean) treats the distance to a cone. For orthonormal coefficients, [Spread](lean/Spread.lean) finds the frame with bounded entries at vertices of a polytope, and [Columns](lean/Columns.lean) appends it. The limits are stated for all fits whose margins tend to $t$ at costs that tend to $k-1$.
* **Labels without signal.** [Null](lean/Null.lean) has the formula for $(k-1)c(t)$ with one real variable and the case of two classes, [Three](lean/Three.lean) has $c(0)=5/12$, and [Growth](lean/Growth.lean) has $c(t)\sim2\log k/k$ for every fixed $t$, from the bounds in [Crowd](lean/Crowd.lean). `three_labels` in [Teacher](lean/Teacher.lean) says that both thresholds are $5/12$ for three equally likely labels independent of the features, with or without an intercept.
* **Mixtures.** `blend_curve` in [Simplex](lean/Simplex.lean) is the formula for $f$ with $c(t-\mu x)/(1-x^2)$. `symmetric_error` in [Mistake](lean/Mistake.lean) gives the limit of the test error for every law with symmetric classes, and `blend_error` its value $1-\mathbb E\,\Phi(N_0+\mu x)^{k-1}$ for the mixture. A tie counts as an error, and has probability zero in the limit.
* **Teachers.** `teacher_law` in [Teacher](lean/Teacher.lean) is the conditional law of the label, and `teacher_exchangeable` proves the assumption of Corollary 10.

## Sections 1 and 2, the examples

* **A rare third class.** [Rare](lean/Rare.lean). `splits_shift` bounds the threshold of one label against the others for any model with an intercept, and `full_late` the last threshold from below when the marks are constant. `rare_class` has both bounds for the law in the paper, `rare_early` the limit zero of the first threshold as $\epsilon\downarrow0$, and `rare_apart` the difference of the two transitions for small $\epsilon$.
* **The number of splits.** `finest_changes` in [Changes](lean/Changes.lean): as the ratio grows, the finest separable partition only gets finer and takes at most $k$ values.

## The modules of v1.0.0

These 28 modules prove single steps from stated inputs. The new results use [Softmax](lean/Softmax.lean), [Infimum](lean/Infimum.lean) and [Unique](lean/Unique.lean), with the modules they import, for the finite computations with the loss. They do not use the others, which check steps of the written argument:

* [Interpolation](lean/Interpolation.lean), [Derivative](lean/Derivative.lean) and [Cells](lean/Cells.lean) for the comparison,
* [Prices](lean/Prices.lean), [Preimage](lean/Preimage.lean), [Completion](lean/Completion.lean), [Coupling](lean/Coupling.lean) and [Marginal](lean/Marginal.lean) for the population problem,
* [Weights](lean/Weights.lean), [Retain](lean/Retain.lean), [Slacks](lean/Slacks.lean), [Refine](lean/Refine.lean), [Assemble](lean/Assemble.lean), [Partitions](lean/Partitions.lean) and [Hierarchy](lean/Hierarchy.lean) for the splits,
* [Sample](lean/Sample.lean) and [Probability](lean/Probability.lean) for fitted probabilities on a finite sample, and [Break](lean/Break.lean), [Escape](lean/Escape.lean), [Boundary](lean/Boundary.lean), [Regression](lean/Regression.lean) and [Stationarity](lean/Stationarity.lean) for the likelihood.

[checks/Routes.lean](checks/Routes.lean) lists selected dependencies between theorems, including dependencies that must be absent. For example, `likelihood` does not reach `class_partition`, and `likelihood_groups` does.
