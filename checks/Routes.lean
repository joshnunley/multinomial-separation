import All
import Lean
/-! Dependencies between theorems. Traverse references in declaration
bodies inside the MNL and Ball namespaces, including opaque theorem proofs.
Type signatures alone are not traversed as separate dependencies. -/
open Lean
namespace Routes

def localName (n : Name) : Bool :=
  (`MNL).isPrefixOf n || (`Ball).isPrefixOf n ||
    (n.toString.startsWith "_private." && (n.toString.contains "MNL." || n.toString.contains "Ball."))

partial def routes (env : Environment) (root : Name) :
    Std.HashMap Name (List Name) := Id.run do
  let mut table := (∅ : Std.HashMap Name (List Name)).insert root [root]
  let mut queue := #[root]
  let mut i := 0
  while h : i < queue.size do
    let cur := queue[i]
    i := i + 1
    let some info := env.find? cur | continue
    let some e := info.value? true | continue
    for child in e.getUsedConstants do
      if localName child && !table.contains child then
        table := table.insert child (child :: table.getD cur [])
        queue := queue.push child
  return table

def tests : List (Name × List Name × List Name) :=
  [(`MNL.fitted,
    [`MNL.partial_fit,
     `MNL.combine,
     `MNL.inside,
     `MNL.Groups.unattained,
     `MNL.Groups.exact_inf,
     `MNL.Groups.path_limit,
     `MNL.along,
     `MNL.Groups.error,
     `MNL.across,
     `MNL.group_gap,
     `MNL.strict_group,
     `MNL.row_distance,
     `MNL.total_prob], [`MNL.Block.unique]),
   (`MNL.Block.unique,
    [`MNL.Block.strict,
     `MNL.Block.mid,
     `MNL.Block.midway,
     `MNL.Block.normalized,
     `MNL.Block.attained,
     `MNL.Block.coercive,
     `MNL.Block.cont_worst,
     `MNL.Block.cont_risk,
     `MNL.Block.below,
     `MNL.true_gap], [`MNL.partial_fit]),
   (`MNL.Split.Marks.separate,
    [`MNL.Split.Marks.retained,
     `MNL.Split.Marks.equality,
     `MNL.Split.choose_groups,
     `MNL.Split.distinct,
     `MNL.Split.Mix.only,
     `MNL.Split.Mix.support,
     `MNL.Split.Mix.tie,
     `MNL.Split.Mix.le], [`MNL.Threshold.finest]),
   (`MNL.Split.assemble,
    [`MNL.Split.repaired,
     `MNL.Split.integrated,
     `MNL.Split.tails,
     `MNL.Split.bound,
     `MNL.refine_budget,
     `MNL.fill,
     `MNL.young,
     `MNL.Coupled.mix,
     `MNL.scaled], [`MNL.Threshold.half]),
   (`MNL.Threshold.finest,
    [`MNL.Threshold.collect,
     `MNL.Threshold.above,
     `MNL.Threshold.le_split], [`MNL.Block.attained]),
   (`MNL.Threshold.half,
    [`MNL.Threshold.complete,
     `MNL.Threshold.collect,
     `MNL.Threshold.tau_le,
     `MNL.Threshold.le_split], [`MNL.Split.assemble]),
   (`MNL.Likelihood.variational,
    [`MNL.Likelihood.from_push,
     `MNL.Likelihood.transfer,
     `MNL.Likelihood.optimum,
     `MNL.Likelihood.regression,
     `MNL.Likelihood.station,
     `MNL.Likelihood.linear_zero], [`MNL.boundary]),
   (`MNL.boundary,
    [`MNL.improving,
     `MNL.no_flat,
     `MNL.divergence,
     `MNL.leave_ball,
     `MNL.escape,
     `MNL.population_drop,
     `MNL.weak_drop,
     `MNL.strict_drop], [`MNL.Likelihood.optimum]),
   (`MNL.unit_cost,
    [`MNL.Coupled.same,
     `MNL.Coupled.diff,
     `MNL.Coupled.mix], [`MNL.boundary]),
   (`MNL.Coupled.logit,
    [`MNL.Coupled.same,
     `MNL.Coupled.diff,
     `MNL.Coupled.mix], [`MNL.unit_cost]),
   (`MNL.Upper.joint,
    [`MNL.Upper.perturb,
     `MNL.Upper.dual], [`MNL.Auxiliary.construct]),
   (`MNL.Auxiliary.construct,
    [`MNL.Auxiliary.inverse,
     `MNL.Auxiliary.fill,
     `MNL.Auxiliary.realize,
     `MNL.Auxiliary.budget,
     `MNL.Auxiliary.pre_target,
     `MNL.Auxiliary.pre_gram,
     `MNL.Auxiliary.complete], [`MNL.Interpolation.comparison]),
   (`MNL.Interpolation.comparison,
    [`MNL.Interpolation.symmetry,
     `MNL.Interpolation.sign,
     `MNL.Interpolation.reduction,
     `MNL.Interpolation.positive,
     `MNL.Interpolation.equal_grams,
     `MNL.Interpolation.expand], [`MNL.Cells.sandwich]),
   (`MNL.Cells.sandwich,
    [`MNL.Cells.expected,
     `MNL.Cells.weak,
     `MNL.Cells.order], [`MNL.Interpolation.comparison]),
   -- the results for random samples
   (`MNL.rotate, [`MNL.pair_frame, `MNL.pair_contr], [`MNL.convex_rotate]),
   (`MNL.ordered, [`MNL.rotate, `MNL.first, `MNL.last], [`MNL.convex_rotate]),
   (`MNL.convex_rotate, [`MNL.ordered, `MNL.value_exists], [`MNL.correct_margin]),
   (`MNL.correct_margin, [`MNL.spread], [`MNL.rotate]),
   (`MNL.joint_margin,
    [`MNL.necessity,
     `MNL.sufficiency,
     `MNL.convex_rotate,
     `MNL.correct_margin,
     `MNL.couple,
     `MNL.same,
     `MNL.nearly_optimal,
     `MNL.Affordable.passes,
     `MNL.support_fraction], [`MNL.class_partition, `MNL.likely_exists]),
   (`MNL.pair_split, [`MNL.pair_sign, `MNL.pair_const], [`MNL.refine_split]),
   (`MNL.refine_split, [`MNL.Parted.spread, `MNL.Fit.extend, `MNL.couple], [`MNL.pair_split]),
   (`MNL.class_partition,
    [`MNL.pair_split,
     `MNL.refine_split,
     `MNL.group_rigid,
     `MNL.split_of,
     `MNL.full_infimum,
     `MNL.allThr_half], [`MNL.likely_exists, `MNL.support_fraction]),
   (`MNL.likely_exists, [`MNL.hinge_floor, `MNL.attain], [`MNL.couple]),
   (`MNL.Likely.solves, [`MNL.first_order, `MNL.Likely.vary, `MNL.Likely.linear], [`MNL.likely_exists]),
   (`MNL.Solves.below, [`MNL.improve, `MNL.weak_at], [`MNL.likely_exists]),
   (`MNL.likelihood,
    [`MNL.likely_exists,
     `MNL.Likely.solves,
     `MNL.Solves.below,
     `MNL.Likely.unique,
     `MNL.couple,
     `MNL.Best.bottom,
     `MNL.Best.close,
     `MNL.diverge,
     `MNL.necessity,
     `MNL.sufficiency], [`MNL.class_partition]),
   (`MNL.likelihood_groups,
    [`MNL.class_partition,
     `MNL.group_below,
     `MNL.Best.lift,
     `MNL.Best.tested,
     `MNL.leak_dist], [`MNL.likelihood, `MNL.diverge]),
   -- symmetric classes and the examples
   (`MNL.symmetric_classes,
    [`MNL.curve_inverse,
     `MNL.Exchangeable.scalar,
     `MNL.scalar_passes,
     `MNL.weakThr_curve,
     `MNL.margin_fits,
     `MNL.couple,
     `MNL.exact_frames,
     `MNL.spread_columns], [`MNL.class_partition, `MNL.likelihood]),
   (`MNL.nullCurve_three, [`MNL.near_level, `MNL.flankA, `MNL.apexPart], [`MNL.symmetric_classes]),
   (`MNL.nullCurve_growth, [`MNL.crowd_lower, `MNL.crowd_upper, `MNL.near_level], [`MNL.symmetric_classes]),
   (`MNL.three_labels, [`MNL.nullCurve_three, `MNL.weakThr_curve, `MNL.allThr_curve], [`MNL.rare_class]),
   (`MNL.blend_curve, [`MNL.near_shift, `MNL.pair_scale, `MNL.curve_att], [`MNL.symmetric_classes]),
   (`MNL.symmetric_error, [`MNL.symmetric_fits, `MNL.limitError_tendsto, `MNL.spot_ties], [`MNL.exact_frames]),
   (`MNL.rare_apart, [`MNL.rare_class, `MNL.full_late, `MNL.splits_shift, `MNL.tail_far], [`MNL.symmetric_classes])]

set_option maxHeartbeats 2000000 in
run_cmd do
  let env ← getEnv
  for (root,yes,no) in tests do
    unless env.contains root do throwError "Unknown root {root}"
    let t := routes env root
    logInfo m!"{root} reaches {t.size} project constants including itself"
    for n in yes ++ no do
      unless env.contains n do throwError "Unknown declaration {n}"
      unless t.contains n == yes.contains n do throwError "Dependency mismatch {root} -> {n}"
      match t[n]? with
      | some path => logInfo m!"    {String.intercalate " -> " (path.reverse.map fun x => x.toString)}"
      | none => logInfo m!"    NO ROUTE to {n}"
  logInfo "Proof dependency routes passed."
end Routes
