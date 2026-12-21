import Coupling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
open scoped RealInnerProductSpace
namespace MNL
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem young (r x : E) (s : ℝ) :
    s*‖r+x‖^2 ≤ (1+s)*(s*‖r‖^2+‖x‖^2) := by
  have a := sq_nonneg ‖s • r-x‖
  rw [norm_sub_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    real_inner_smul_left] at a
  rw [norm_add_sq_real]
  linarith

theorem slack {d u : ℝ} (hd : 0 < d) (g : d < u) :
    ∃ s : ℝ, 0 < s ∧ (1+s)*d ≤ u := by
  refine ⟨(u-d)/d,div_pos (sub_pos.mpr g) hd,?_⟩
  field_simp
  linarith

variable {d u s : ℝ} {n r m y z x : E}

theorem fill (b : Budget d n r) (hs : 0 < s) (hu : (1+s)*d ≤ u)
    (independent : ⟪n,z⟫ = 0) (small : (1+s)*‖x‖^2 ≤ s*u*‖z‖^2) :
    Budget u (n+z) (r+x) := by
  unfold Budget at *
  rw [norm_add_sq_real n z,independent]
  apply le_of_mul_le_mul_left _ hs
  have a := mul_le_mul_of_nonneg_left b (show 0 ≤ (1+s)*s by positivity)
  have c := mul_le_mul_of_nonneg_right hu (show 0 ≤ s*‖n‖^2 by positivity)
  linarith only [young r x s,a,c,small]

theorem refine_budget (b : Coupled d n r m y) (t : ℝ)
    (hs : 0 < s) (hu : (1+s)*d ≤ u)
    (independent : ⟪t • n + m,z⟫ = 0) (small : (1+s)*‖x‖^2 ≤ s*u*‖z‖^2) :
    Budget u (t • n + m+z) (t • r + y+x) := by
  have e := b.mix t 1
  rw [one_smul,one_smul] at e
  exact fill e hs hu independent small

theorem small_change (b : Budget d n r) (hs : 0 < s)
    (small : (1+s)*‖x‖^2 ≤ s*(u-(1+s)*d)*‖n‖^2) :
    Budget u n (r+x) := by
  unfold Budget at *
  apply le_of_mul_le_mul_left _ hs
  have a := mul_le_mul_of_nonneg_left b (show 0 ≤ (1+s)*s by positivity)
  linarith only [young r x s,a,small]

end MNL
#print axioms MNL.young
#print axioms MNL.slack
#print axioms MNL.fill
#print axioms MNL.refine_budget
#print axioms MNL.small_change
