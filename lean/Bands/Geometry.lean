import Bands.Prices
import Mathlib.Analysis.Matrix.Order

/-! The two frame corrections in terms of actual rectangular matrices.
Gram square roots enter only through the displayed identities. -/
noncomputable section
namespace Band
open Matrix
variable {n d k m r : ℕ}
abbrev Mat (n r : ℕ) := Matrix (Fin n) (Fin r) ℝ
def gram (X : Mat n r) := Xᵀ * X
def Frame (Q : Mat d r) := gram Q = 1
def tangent (Q G : Mat d r) := G - Q * (Qᵀ * G)

theorem orthogonal {Q : Mat d r} (h : Frame Q) (G : Mat d r) :
    Qᵀ * tangent Q G = 0 := by
  change Qᵀ * Q = 1 at h
  rw [tangent,Matrix.mul_sub,← Matrix.mul_assoc Qᵀ Q,h,Matrix.one_mul,sub_self]

theorem tangent_gram {Q : Mat d r} (h : Frame Q) (G : Mat d r) :
    gram (tangent Q G) + gram (Qᵀ * G) = gram G := by
  have hq := orthogonal h G
  have hqt : (tangent Q G)ᵀ * Q = 0 := by
    simpa using congrArg Matrix.transpose hq
  calc
    _ = (tangent Q G)ᵀ * G + gram (Qᵀ * G) := by
      unfold gram
      congr 1
      rw [show (tangent Q G)ᵀ * tangent Q G =
        (tangent Q G)ᵀ * (G - Q * (Qᵀ * G)) from rfl,
        Matrix.mul_sub, ← Matrix.mul_assoc, hqt, Matrix.zero_mul, sub_zero]
    _ = _ := by
      simp only [gram,tangent,transpose_sub,transpose_mul,Matrix.sub_mul,
        Matrix.mul_assoc,sub_add_cancel]

theorem retract {Q : Mat d r} (h : Frame Q) (G : Mat d r) (t : ℝ)
    (R : Mat r r) (root : Rᵀ * (1 + (t*t) • gram (tangent Q G)) * R = 1) :
    Frame ((Q - t • tangent Q G) * R) := by
  let H := tangent Q G
  have hq : Qᵀ * H = 0 := orthogonal h G
  have hqt : Hᵀ * Q = 0 := by simpa using congrArg Matrix.transpose hq
  change Qᵀ * Q = 1 at h
  have gi : gram (Q - t • H) = 1 + (t*t) • gram H := by
    simp only [gram,transpose_sub,transpose_smul,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.smul_mul,Matrix.mul_smul,h,hq,hqt,smul_zero,sub_zero,zero_sub,
      smul_neg,sub_neg_eq_add,smul_smul]
  change Rᵀ * (1 + (t*t) • gram H) * R = 1 at root
  rw [← gi] at root
  simpa only [Frame,gram,transpose_mul,Matrix.mul_assoc,H] using root

def stack {α β : Type} (A : Matrix α (Fin r) ℝ) (B : Matrix β (Fin r) ℝ) :
    Matrix (α ⊕ β) (Fin r) ℝ := Matrix.of fun i j => Sum.elim (A · j) (B · j) i

theorem stack_gram {α β : Type} [Fintype α] [Fintype β]
    (A : Matrix α (Fin r) ℝ) (B : Matrix β (Fin r) ℝ) :
    (stack A B)ᵀ * stack A B = Aᵀ * A + Bᵀ * B := by
  ext i j
  simp [stack,Matrix.mul_apply,Fintype.sum_sum_type]

/-- Q stays fixed on old coordinates up to a scalar. The two fresh
blocks transfer exactly the missing squared length. -/
theorem fresh_frame {Q : Mat d r} (h : Frame Q) (V : Mat m r) (P : Mat r r)
    (s t : ℝ) (hs : s^2+t^2 = 1) (hp : gram P = s^2 • (1:Mat r r) - gram V) :
    let F := stack (t • Q) (stack V P)
    Fᵀ * F = 1 := by
  dsimp
  rw [stack_gram,stack_gram]
  unfold gram at hp
  rw [hp]
  change Qᵀ * Q = 1 at h
  rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,h,smul_smul,← sq,
    add_sub_cancel,← add_smul,add_comm,hs,one_smul]

/-- The conditional mean of the correction equals the requested error.
The columns of B only need to span E, including when E has rank zero. -/
theorem fresh_mean (B : Mat n k) (E : Mat n r) (W : Mat m k) (R : Mat k k)
    (span : B * (Bᵀ * E) = E) (inv : gram W * R = 1) :
    (B * Wᵀ) * (W * R * (Bᵀ * E)) = E := by
  have a : Wᵀ * (W * R) = 1 := by rw [← Matrix.mul_assoc]; exact inv
  rw [Matrix.mul_assoc,← Matrix.mul_assoc Wᵀ,a, Matrix.one_mul,span]

end Band
