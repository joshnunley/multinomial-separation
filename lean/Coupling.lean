import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! At a fixed test direction, noise and displacement belong to the
same real L² space. The estimate holds for *all* scalar combinations. -/
noncomputable section
open scoped RealInnerProductSpace
namespace MNL
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Budget (d : ℝ) (n r : E) : Prop := ‖r‖^2 ≤ d*‖n‖^2

theorem scaled {d : ℝ} {n r : E} (h : Budget d n r) (x : ℝ) :
    Budget d (x • n) (x • r) := by
  unfold Budget at *
  simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg x)]

structure Coupled (d : ℝ) (n r m s : E) : Prop where
  one : Budget d n r
  two : Budget d m s
  cross : ⟪r,s⟫ = d*⟪n,m⟫

namespace Coupled
variable {d : ℝ} {n r m s : E} (h : Coupled d n r m s)
include h

theorem mix (x y : ℝ) : Budget d (x • n + y • m) (x • r + y • s) := by
  have a := scaled h.one x
  have b := scaled h.two y
  unfold Budget at *
  rw [norm_add_sq_real,norm_add_sq_real]
  simp only [real_inner_smul_left,real_inner_smul_right,h.cross]
  nlinarith only [a,b]

theorem diff : Budget d (n-m) (r-s) := by
  simpa [sub_eq_add_neg] using h.mix 1 (-1)

theorem same (e : n = m) : r = s ∧ ‖r‖^2 = d*‖n‖^2 := by
  have a := h.diff
  unfold Budget at a
  rw [e,sub_self,norm_zero] at a
  have t : ‖r-s‖ = 0 := by nlinarith
  have b := sub_eq_zero.mp (norm_eq_zero.mp t)
  have g := h.cross
  rw [← e,← b,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at g
  exact ⟨b,g⟩

theorem logit (hd : d < 1) (l l' : E) (orth : ⟪n-m,l-l'⟫ = 0)
    (e : n+l+r=m+l'+s) : n=m ∧ l=l' ∧ r=s ∧ ‖r‖^2 = d*‖n‖^2 := by
  have a := h.diff
  have b : r-s = -((n-m)+(l-l')) := by
    rw [show r-s = (n+l+r)-(m+l'+s)-((n-m)+(l-l')) by abel,e,sub_self,zero_sub]
  unfold Budget at a
  rw [b,norm_neg,norm_add_sq_real,orth] at a
  have u : ‖n-m‖^2 = 0 := by
    by_contra he
    nlinarith only [a, mul_pos (sub_pos.mpr hd) (lt_of_le_of_ne (sq_nonneg ‖n-m‖) (Ne.symm he)),
      sq_nonneg ‖l-l'‖]
  have v : ‖l-l'‖ = 0 := by nlinarith [a]
  have g := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp u))
  exact ⟨g,sub_eq_zero.mp (norm_eq_zero.mp v),h.same g⟩

end Coupled
end MNL
#print axioms MNL.scaled
#print axioms MNL.Coupled.mix
#print axioms MNL.Coupled.diff
#print axioms MNL.Coupled.same
#print axioms MNL.Coupled.logit
