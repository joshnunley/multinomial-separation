import Sample
import Mathlib.Tactic.FieldSimp

/-! Compare the whole fitted probability vector with the conditional
softmax extended by zeros outside the group of the correct label. -/
noncomputable section
namespace MNL
open Real
variable {I R H D : Type*} [Fintype I] [DecidableEq I]

def prob (y : I → ℝ) (l : I) (s : Finset I) (j : I) :=
  if j ∈ s then exp (y j-y l)/normal y l s else 0

theorem total_prob (y : I → ℝ) (l : I) {s : Finset I} (hl : l ∈ s) :
    ∑ j, prob y l s j = 1 := by
  unfold prob
  rw [← Finset.sum_filter]
  have e : Finset.univ.filter (fun j => j ∈ s) = s := by ext; simp
  rw [e]
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  exact mul_inv_cancel₀ (normal_pos _ _ hl).ne'

theorem row_distance (y : I → ℝ) (l : I) {s : Finset I} (hl : l ∈ s) :
    ∑ j, |prob y l Finset.univ j - prob y l s j| =
      2*(1-normal y l s/normal y l Finset.univ) := by
  let c := normal y l s / normal y l Finset.univ
  have hc : c ≤ 1 := sub_nonneg.mp (group_gap y l hl).1
  have one (i : I) : |prob y l Finset.univ i - prob y l s i| =
      prob y l Finset.univ i + (1-2*c)*prob y l s i := by
    by_cases hi : i ∈ s
    · have h : prob y l Finset.univ i = c*prob y l s i := by
        simp only [prob,Finset.mem_univ,hi,if_true,c]
        have a := normal_pos y l hl
        have b := normal_pos y l (Finset.mem_univ l)
        field_simp
      have hp : 0 ≤ prob y l s i := by
        rw [prob,if_pos hi]
        exact div_nonneg (exp_pos _).le (normal_pos y l hl).le
      rw [h,abs_of_nonpos (sub_nonpos.mpr (mul_le_of_le_one_left hp hc))]
      ring
    have hp := div_pos (exp_pos (y i-y l)) (normal_pos y l (Finset.mem_univ _))
    simp [prob,hi,abs_of_pos hp]
  simp only [one,Finset.sum_add_distrib,← Finset.mul_sum,total_prob y l hl,
    total_prob y l (Finset.mem_univ l),c]
  ring

variable [Fintype R] [Fintype H] [DecidableEq H] [AddCommGroup D] [Module ℝ D]

theorem fitted (X : R → D →ₗ[ℝ] ℝ) (l : R → I) (π : I → H)
    (a : H → I → D) (w : H → D)
    (opt : ∀ g b, block X l π (a g) g ≤ block X l π b g)
    (strict : ∀ i g, g ≠ π (l i) → X i (w g) < X i (w (π (l i))))
    (split : ∃ i j, π j ≠ π (l i)) (b : I → D) :
    let G := sample X l π
    let V := G.part (fit X (fun j => a (π j) j))
    let z := fit X b
    (∑ i, ∑ j, |prob (z i) (l i) Finset.univ j - prob (z i) (l i) (G.s i) j|) ≤
      2*(G.full z-V) := by
  intro G V z
  have h := (partial_fit X l π a w opt strict split).2 z ⟨b,rfl⟩
  have e (i : R) : l i ∈ G.s i := G.member i
  simp only [row_distance _ _ (e _),← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h.2 (by norm_num)

end MNL
#print axioms MNL.total_prob
#print axioms MNL.row_distance
#print axioms MNL.fitted
