import Coupling
import Mathlib.Tactic.FieldSimp

/-! The fixed point is sought among bilinear forms with a positive
semidefinite block completion. Apply to every pair of test directions. -/
noncomputable section
open scoped RealInnerProductSpace
namespace MNL
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {d : ℝ} {n r m s : E}

theorem admissible (hd : 0 < d) (h : Budget d n r) (g : Budget d m s) :
    0 ≤ ‖n‖^2+2*(⟪r,s⟫/d)+‖m‖^2 := by
  have a := sq_nonneg ‖r+s‖
  rw [norm_add_sq_real] at a
  unfold Budget at *
  apply nonneg_of_mul_nonneg_right _ hd
  field_simp
  linarith

theorem no_flat (h : d < 1) (b : Budget d n r) (l : E)
    (orth : ⟪n,l⟫ = 0) (nz : 0 < ‖n‖^2+‖l‖^2) :
    n+l+r ≠ 0 := by
  intro he
  have e : r = -(n+l) := by rw [← neg_eq_iff_add_eq_zero.mpr he]
  unfold Budget at b
  rw [e,norm_neg,norm_add_sq_real,orth] at b
  nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (sq_nonneg ‖n‖),
    mul_pos (sub_pos.mpr h) nz]

theorem unit_cost (h : Coupled d n r m s) {D : Type*} [NormedAddCommGroup D]
    [InnerProductSpace ℝ D] {p q : D}
    (a : ‖n‖^2 + ‖p‖^2 = ‖m‖^2 + ‖q‖^2)
    (mid : ‖n‖^2 + ‖p‖^2 ≤ ‖(2:ℝ)⁻¹ • (n+m)‖^2 + ‖(2:ℝ)⁻¹ • (p+q)‖^2) :
    n=m ∧ p=q ∧ r=s ∧ ‖r‖^2 = d*‖n‖^2 := by
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num),
      mul_pow,mul_pow,norm_add_sq_real,norm_add_sq_real] at mid
  have e : ‖n-m‖^2+‖p-q‖^2 ≤ 0 := by
    rw [norm_sub_sq_real,norm_sub_sq_real]
    linarith
  have u : ‖n-m‖ = 0 := by nlinarith [sq_nonneg ‖p-q‖]
  have v : ‖p-q‖ = 0 := by nlinarith [sq_nonneg ‖n-m‖]
  have g := sub_eq_zero.mp (norm_eq_zero.mp u)
  exact ⟨g,sub_eq_zero.mp (norm_eq_zero.mp v),h.same g⟩

end MNL
#print axioms MNL.admissible
#print axioms MNL.no_flat
#print axioms MNL.unit_cost
