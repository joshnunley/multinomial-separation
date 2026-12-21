import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Finite-row log loss, with logits relative to the true label. -/
noncomputable section
namespace MNL
open Real
variable {I : Type*} [Fintype I]

def normal (y : I → ℝ) (l : I) (s : Finset I) := ∑ i ∈ s, exp (y i-y l)
def loss (y : I → ℝ) (l : I) := log (normal y l Finset.univ)

omit [Fintype I] in
theorem normal_pos (y : I → ℝ) (l : I) {s : Finset I} (h : l ∈ s) :
    0 < normal y l s :=
  Finset.sum_pos (fun _ _ => exp_pos _) ⟨l,h⟩

theorem strict_drop {y w : I → ℝ} {l : I} (h : ∀ i, w i ≤ w l)
    (g : ∃ j, w j < w l) : loss (y+w) l < loss y l := by
  apply log_lt_log (normal_pos _ _ (Finset.mem_univ l))
  obtain ⟨j,hj⟩ := g
  apply Finset.sum_lt_sum
  · intro i _
    simp only [Pi.add_apply,exp_le_exp]
    linarith [h i]
  · refine ⟨j,Finset.mem_univ _,?_⟩
    simp only [Pi.add_apply,exp_lt_exp]
    linarith

theorem true_gap (y : I → ℝ) (l j : I) : y j-y l ≤ loss y l := by
  have h : exp (y j-y l) ≤ normal y l Finset.univ :=
    Finset.single_le_sum (f:=fun i => exp (y i-y l))
      (fun _ _ => (exp_pos _).le) (Finset.mem_univ _)
  exact (log_exp _).symm.le.trans (log_le_log (exp_pos _) h)

theorem group_gap (y : I → ℝ) (l : I) {s : Finset I} (h : l ∈ s) :
    0 ≤ 1 - normal y l s / normal y l Finset.univ ∧
    1 - normal y l s / normal y l Finset.univ ≤ loss y l - log (normal y l s) := by
  have a := normal_pos y l h
  have b := normal_pos y l (Finset.mem_univ l)
  have le : normal y l s ≤ normal y l Finset.univ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => (exp_pos _).le)
  refine ⟨sub_nonneg.mpr ((div_le_one b).mpr le),?_⟩
  have g := log_le_sub_one_of_pos (div_pos a b)
  rw [log_div a.ne' b.ne'] at g
  unfold loss
  linarith

theorem strict_group (y : I → ℝ) (l : I) {s : Finset I} (h : l ∈ s)
    (g : s ≠ Finset.univ) : log (normal y l s) < loss y l := by
  apply log_lt_log (normal_pos y l h)
  classical
  obtain ⟨j,hj⟩ : ∃ j, j ∉ s := by
    by_contra! a
    exact g (by ext i; simp [a])
  apply lt_of_lt_of_le _ (show normal y l (insert j s) ≤ normal y l Finset.univ from
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => (exp_pos _).le))
  unfold normal
  rw [Finset.sum_insert hj]
  exact lt_add_of_pos_left _ (exp_pos _)

end MNL
#print axioms MNL.normal_pos
#print axioms MNL.strict_drop
#print axioms MNL.true_gap
#print axioms MNL.group_gap
#print axioms MNL.strict_group
