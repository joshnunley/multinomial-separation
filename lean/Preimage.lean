import Interpolation

noncomputable section
namespace MNL.Auxiliary
open Matrix Interpolation
variable {d r : ℕ} {H : Mat d r} {J W A : Mat r r}

/-- J will be the inverse Gram. A includes the entire available noise
budget, potentially on a proper subspace. -/
def pre (H : Mat d r) (J W : Mat r r) := H * (J * W)

theorem pre_target (hj : gram H * J = 1) (W : Mat r r) :
    Hᵀ * pre H J W = W := by
  unfold gram at hj
  rw [pre,← Matrix.mul_assoc,← Matrix.mul_assoc,hj,one_mul]

theorem pre_gram (hj : gram H * J = 1) (sj : Jᵀ=J) (W : Mat r r) :
    gram (pre H J W) = Wᵀ * J * W := by
  have a := pre_target hj W
  change (H * (J*W))ᵀ * pre H J W = _
  rw [transpose_mul,Matrix.mul_assoc,a,transpose_mul,sj]

theorem budget (hj : gram H * J = 1) (sj : Jᵀ=J) {k : ℝ}
    (hinv : (k • (1 : Mat r r)-J).PosSemidef)
    (hroot : (A-k • gram W).PosSemidef) :
    (A - gram (pre H J W)).PosSemidef := by
  have g := hinv.conjTranspose_mul_mul_same W
  rw [conjTranspose_eq_transpose_of_trivial,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one] at g
  rw [pre_gram hj sj]
  have a := hroot.add g
  unfold gram at a
  rwa [sub_add_sub_cancel] at a

theorem complete (hj : gram H * J = 1) {F : Mat d r} (orth : Hᵀ * F = 0)
    (size : gram F = A - gram (pre H J W)) :
    ∃ Q, gram Q = A ∧ Hᵀ * Q = W := by
  refine ⟨pre H J W + F,?_,?_⟩
  · have e : (pre H J W)ᵀ * F = 0 := by rw [pre,transpose_mul,Matrix.mul_assoc,orth,mul_zero]
    have f : Fᵀ * pre H J W = 0 := by simpa using congrArg Matrix.transpose e
    unfold gram at *
    rw [transpose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
      e,f,add_zero,zero_add,size,add_sub_cancel]
  rw [Matrix.mul_add,orth,add_zero,pre_target hj]

theorem realize (hj : gram H * J = 1) (sj : Jᵀ=J) {k : ℝ}
    (hinv : (k • (1 : Mat r r)-J).PosSemidef)
    (hroot : (A-k • gram W).PosSemidef)
    (complement : ∀ D : Mat r r, D.PosSemidef → ∃ F : Mat d r, Hᵀ * F = 0 ∧ gram F = D) :
    ∃ Q, gram Q = A ∧ Hᵀ * Q = W := by
  obtain ⟨_,ho,hf⟩ := complement _ (budget hj sj hinv hroot)
  exact complete hj ho hf

end MNL.Auxiliary
#print axioms MNL.Auxiliary.pre_target
#print axioms MNL.Auxiliary.pre_gram
#print axioms MNL.Auxiliary.budget
#print axioms MNL.Auxiliary.complete
#print axioms MNL.Auxiliary.realize
