import Interpolation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

noncomputable section
namespace MNL.Interpolation
open Matrix MeasureTheory
variable {n r : ℕ} {Ω : Type*} [MeasurableSpace Ω]

structure Gradient (n r : ℕ) where
  U : Mat n r
  V : Mat n r
  W : Mat r r
  frame : Uᵀ*U=1
  range : U*(Uᵀ*V)=V
  pull : W= -(Uᵀ*V)

def signedTerm (K B : Mat r r) (X Y : Gradient n r) :=
  term K B X.V Y.V X.W Y.W

theorem symmetry (K : Mat r r) (B : Ω → Mat r r)
    (X Y : Ω → Gradient n r) {μ : Measure Ω}
    (psd : ∀ᵐ i ∂μ, (B i).PosSemidef ∧ (K-B i).PosSemidef)
    (hi : Integrable (fun i => signedTerm K (B i) (X i) (Y i)) μ)
    (hj : Integrable (fun i => signedTerm K (B i) (Y i) (X i)) μ)
    (swap : (∫ i, signedTerm K (B i) (X i) (Y i) ∂μ) =
      ∫ i, signedTerm K (B i) (Y i) (X i) ∂μ) :
    0 ≤ ∫ i, signedTerm K (B i) (X i) (Y i) ∂μ := by
  have a : 0 ≤ ∫ i, signedTerm K (B i) (X i) (Y i) + signedTerm K (B i) (Y i) (X i) ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [psd] with i h
    exact sign h.1 h.2
      (equal_grams (X i).frame (X i).range (X i).pull)
      (equal_grams (Y i).frame (Y i).range (Y i).pull)
  rw [integral_add hi hj,← swap] at a
  linarith

/-- After mollification passes to the limit, integrate jointly over time,
fields and the two replicas. The error covers the replacement of B. -/
theorem comparison (K : Mat r r) (B : Ω → Mat r r)
    (X Y : Ω → Gradient n r) {μ : Measure Ω}
    (psd : ∀ᵐ i ∂μ, (B i).PosSemidef ∧ (K-B i).PosSemidef)
    (hi : Integrable (fun i => signedTerm K (B i) (X i) (Y i)) μ)
    (hj : Integrable (fun i => signedTerm K (B i) (Y i) (X i)) μ)
    (swap : (∫ i, signedTerm K (B i) (X i) (Y i) ∂μ) =
      ∫ i, signedTerm K (B i) (Y i) (X i) ∂μ)
    {actual err coeff hess start finish : ℝ}
    (perturb : (∫ i, signedTerm K (B i) (X i) (Y i) ∂μ) ≤ actual + err)
    (hc : 0 ≤ coeff) (derivative : coeff*actual-hess ≤ finish-start) :
    start ≤ finish + hess + coeff*err := by
  have a := (symmetry K B X Y psd hi hj swap).trans perturb
  linarith [mul_nonneg hc a]

end MNL.Interpolation
#print axioms MNL.Interpolation.symmetry
#print axioms MNL.Interpolation.comparison
