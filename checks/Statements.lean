import All
/-! The main definitions and results as Lean states them, with the axioms behind each result. -/
set_option linter.hashCommand false

-- the data
#print MNL.Row
#print MNL.Model
#print MNL.data
#print MNL.Sample
#print MNL.scores
#print Access.Hull.sqn
#print MNL.Flat
#print MNL.cent

-- margins and their cost on the sample
#print MNL.even
#print MNL.Keeps
#print MNL.Holds
#print MNL.charge
#print MNL.leastCost
#print MNL.best
#print MNL.Tight
#print MNL.tightFrac

-- the matrix test and witnesses
#print MNL.root
#print MNL.gauss
#print MNL.base
#print MNL.seen
#print MNL.Fits
#print MNL.Fit
#print MNL.out
#print MNL.Passes
#print MNL.cost
#print MNL.price
#print MNL.Price
#print MNL.Affordable
#print MNL.testValue
#print MNL.trained
#print MNL.witLaw
#print MNL.fresh
#print MNL.freshLimit

-- thresholds and partitions
#print MNL.diff
#print MNL.Weak
#print MNL.pairThr
#print MNL.weakThr
#print MNL.allThr
#print MNL.Block
#print MNL.cls
#print MNL.splitThr
#print MNL.mass
#print MNL.part
#print MNL.refined
#print MNL.regroup
#print MNL.Separable

-- maximum likelihood
#print MNL.loss
#print MNL.normal
#print MNL.fullLoss
#print MNL.predictor
#print MNL.groupLoss
#print MNL.Estimate
#print MNL.Weakly
#print MNL.Split
#print MNL.avgLoss
#print MNL.minLoss
#print MNL.soft
#print MNL.grad
#print MNL.Prox
#print MNL.Solves
#print MNL.leak
#print MNL.plus
#print MNL.Share
#print MNL.stretch
#print MNL.predLaw
#print MNL.strayed
#print MNL.mixed

-- the Gaussian comparisons
#print MNL.frames
#print MNL.aux
#print MNL.two
#print MNL.both
#print MNL.Loss
#print MNL.primPay
#print MNL.lowPay
#print MNL.rotPay
#print MNL.highPay
#print MNL.Duel
#print MNL.Ordered
#print MNL.Mends

-- Theorem 1
#check @MNL.class_partition
#print axioms MNL.class_partition
#check @MNL.finest_iff
#print axioms MNL.finest_iff
#check @MNL.separable_above
#print axioms MNL.separable_above
#check @MNL.separable_below'
#print axioms MNL.separable_below'
#check @MNL.estimate_below
#print axioms MNL.estimate_below
#check @MNL.estimate_above
#print axioms MNL.estimate_above

-- Theorem 2
#check @MNL.joint_margin
#print axioms MNL.joint_margin
#check @MNL.testValue_eq
#print axioms MNL.testValue_eq
#check @MNL.couple
#print axioms MNL.couple

-- Theorem 3
#check @MNL.rotate
#print axioms MNL.rotate
#check @MNL.pair_frame
#print axioms MNL.pair_frame

-- Theorem 4
#check @MNL.ordered
#print axioms MNL.ordered
#check @MNL.Ordered.chain
#print axioms MNL.Ordered.chain
#check @MNL.Ordered.agree
#print axioms MNL.Ordered.agree

-- Corollary 5
#check @MNL.convex_rotate
#print axioms MNL.convex_rotate

-- Lemma 6
#check @MNL.correct_margin
#print axioms MNL.correct_margin
#check @MNL.Mends.columns
#print axioms MNL.Mends.columns

-- Lemmas 7 and 8
#check @MNL.pair_split
#print axioms MNL.pair_split
#check @MNL.refine_split
#print axioms MNL.refine_split

-- Theorem 9
#check @MNL.likelihood
#print axioms MNL.likelihood
#check @MNL.likely_exists
#print axioms MNL.likely_exists
#check @MNL.solves_iff
#print axioms MNL.solves_iff

-- the full likelihood beyond the first split
#check @MNL.likelihood_groups
#print axioms MNL.likelihood_groups
#check @MNL.leak_dist
#print axioms MNL.leak_dist
#check @MNL.group_below
#print axioms MNL.group_below

-- a theorem that Mathlib does not have
#check @Ball.brouwer
#print axioms Ball.brouwer
