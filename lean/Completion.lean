import Preimage
noncomputable section
namespace MNL.Auxiliary
open Matrix Interpolation
open scoped MatrixOrder
variable {d r : ℕ} {H V : Mat d r} {W A : Mat r r}

theorem fill (orth : Hᵀ * V = 0) (frame : gram V = 1)
    (D : Mat r r) (h : D.PosSemidef) :
    ∃ F : Mat d r, Hᵀ * F = 0 ∧ gram F = D := by
  have hs : (CFC.sqrt D)ᵀ=CFC.sqrt D := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)).isHermitian
  refine ⟨V * CFC.sqrt D,by rw [← Matrix.mul_assoc,orth,zero_mul],?_⟩
  unfold gram at *
  rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Vᵀ,frame,one_mul,hs,
    CFC.sqrt_mul_sqrt_self D h.nonneg]

theorem inverse {M : Mat r r} {k : ℝ} (hm : M.PosDef)
    (lower : (k • M - 1).PosSemidef) :
    (k • (1 : Mat r r) - M⁻¹).PosSemidef := by
  have hd := (isUnit_iff_isUnit_det M).mp hm.isUnit
  have right : (k • M - 1) * M⁻¹ = k • (1 : Mat r r) - M⁻¹ := by
    rw [Matrix.sub_mul,Matrix.smul_mul,mul_nonsing_inv _ hd,one_mul]
  have hc : Commute (k • M - 1) M⁻¹ := by
    show (k • M - 1)*M⁻¹ = M⁻¹*(k • M - 1)
    rw [right,Matrix.mul_sub,Matrix.mul_smul,nonsing_inv_mul _ hd,mul_one]
  rw [← right]
  exact nonneg_iff_posSemidef.mp (hc.mul_nonneg lower.nonneg hm.inv.posSemidef.nonneg)

theorem construct {k : ℝ} (hm : (gram H).PosDef)
    (lower : (k • gram H - 1).PosSemidef)
    (cost : (A-k • gram W).PosSemidef)
    (orth : Hᵀ * V = 0) (frame : gram V = 1) :
    ∃ Q, gram Q = A ∧ Hᵀ * Q = W := by
  apply realize (mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hm.isUnit)) _
    (inverse hm lower) cost (fill orth frame)
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hm.inv.isHermitian

end MNL.Auxiliary
#print axioms MNL.Auxiliary.fill
#print axioms MNL.Auxiliary.inverse
#print axioms MNL.Auxiliary.construct
