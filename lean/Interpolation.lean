import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring

/-! The analytic interpolation supplies the derivative. Its signed
bracket after replacing the overlap is checked here for real matrices. -/
noncomputable section
namespace MNL.Interpolation
open Matrix
variable {n r : ℕ}
abbrev Mat (n r : ℕ) := Matrix (Fin n) (Fin r) ℝ
def gram (V : Mat n r) := Vᵀ * V

theorem equal_grams {V U : Mat n r} {W : Mat r r} (h : Uᵀ*U=1)
    (v : U*(Uᵀ*V) = V) (w : W = -(Uᵀ*V)) : gram W = gram V := by
  have e : V = -(U*W) := by rw [w,Matrix.mul_neg,neg_neg,v]
  calc
    _ = gram (-(U*W)) := by
      simp only [gram,transpose_neg,transpose_mul,Matrix.neg_mul, Matrix.mul_neg, neg_neg,← Matrix.mul_assoc]
      rw [Matrix.mul_assoc Wᵀ Uᵀ,h,Matrix.mul_one]
    _ = _ := by rw [← e]

def pair (A B : Mat r r) := (A*B).trace
theorem positive {A : Mat r r} (h : A.PosSemidef) (X : Mat n r) :
    0 ≤ pair A (gram X) := by
  unfold pair gram
  rw [← Matrix.mul_assoc,Matrix.trace_mul_cycle]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (h.mul_mul_conjTranspose_same X).trace_nonneg

def term (K B : Mat r r) (V V' : Mat n r) (W W' : Mat r r) :=
    pair K (gram W) - pair (K-B) (Vᵀ * V') - pair B (Wᵀ * W')

theorem expand (A : Mat r r) (X Y : Mat n r) :
    pair A (gram (X-Y)) =
       pair A (gram X) + pair A (gram Y) - pair A (Xᵀ*Y) - pair A (Yᵀ*X) := by
  simp only [pair,gram,transpose_sub,Matrix.sub_mul,Matrix.mul_sub,trace_sub]
  ring

theorem reduction (K B : Mat r r) {V V' : Mat n r} {W W' : Mat r r}
    (e : gram W = gram V) (f : gram W' = gram V') :
    term K B V V' W W' + term K B V' V W' W =
      pair (K-B) (gram (V-V')) + pair B (gram (W-W')) := by
  unfold term
  rw [expand,expand,e,f]
  simp only [pair,Matrix.sub_mul,trace_sub]
  ring

theorem sign {K B : Mat r r} {V V' : Mat n r} {W W' : Mat r r}
    (h : B.PosSemidef) (g : (K-B).PosSemidef)
    (e : gram W = gram V) (f : gram W' = gram V') :
    0 ≤ term K B V V' W W' + term K B V' V W' W := by
  rw [reduction _ _ e f]
  exact add_nonneg (positive g _) (positive h _)

end MNL.Interpolation
#print axioms MNL.Interpolation.equal_grams
#print axioms MNL.Interpolation.positive
#print axioms MNL.Interpolation.expand
#print axioms MNL.Interpolation.reduction
#print axioms MNL.Interpolation.sign
