import Softmax


noncomputable section
namespace MNL
open Real Filter Topology
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- At one row, ties on the true group are retained and all other
relative probabilities disappear as we scale the separating scores. -/
theorem along (y w : I → ℝ) (l : I) {s : Finset I} (hl : l ∈ s)
    (ties : ∀ i ∈ s, w i = w l) (strict : ∀ i ∉ s, w i < w l) :
    Tendsto (fun t : ℝ => loss (y+t • w) l) atTop (𝓝 (log (normal y l s))) := by
  have each (i : I) :
      Tendsto (fun t : ℝ => exp ((y+t • w) i - (y+t • w) l))
        atTop (𝓝 (if i ∈ s then exp (y i-y l) else 0)) := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    by_cases hi : i ∈ s
    · simp [hi,ties i hi]
    rw [if_neg hi]
    apply tendsto_exp_atBot.comp
    apply tendsto_atBot.2
    intro b
    filter_upwards [eventually_ge_atTop ((y i-y l-b)/(w l-w i))] with t ht
    linarith [(div_le_iff₀ (sub_pos.mpr (strict i hi))).mp ht]
  have sum := tendsto_finsetSum Finset.univ (fun i _ => each i)
  have a : (∑ i, if i ∈ s then exp (y i-y l) else 0) = normal y l s := by
    rw [← Finset.sum_filter]
    simp [normal]
  rw [a] at sum
  exact sum.log (normal_pos y l hl).ne'

omit [DecidableEq I] in
theorem across {R : Type*} [Fintype R] (y : R → I → ℝ) (l : R → I)
    (s : R → Finset I) (hl : ∀ i, l i ∈ s i) :
    (∑ i, (1-normal (y i) (l i) (s i)/normal (y i) (l i) Finset.univ)) ≤
      (∑ i, loss (y i) (l i)) - (∑ i, log (normal (y i) (l i) (s i))) := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum (fun i _ => (group_gap _ _ (hl i)).2)

end MNL
#print axioms MNL.along
#print axioms MNL.across
