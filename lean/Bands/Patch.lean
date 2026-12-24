import Bands.Shrink
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Correcting the rows of a projected matrix by moving the frame, Lemma 4 of the paper. The bounds
on the matrix are the event of the lemma. The statement holds simultaneously for all frames and all
arrays of targets. -/

noncomputable section
namespace Band
open Matrix
open scoped Matrix.Norms.Frobenius

/-- Bounds on a matrix with `n` rows: the operator norm is at most `L`, and the transpose expands
vectors supported on at most `N` rows by at least `c`. -/
structure Tame {n d : ℕ} (A : Mat n d) (L c N : ℝ) : Prop where
  upper : ∀ v : Fin d → ℝ, ∑ i, (A *ᵥ v) i ^ 2 ≤ L ^ 2 * ∑ j, v j ^ 2
  lower : ∀ v : Fin n → ℝ, ∀ I : Finset (Fin n), (I.card : ℝ) ≤ N → (∀ i ∉ I, v i = 0) →
    c ^ 2 * ∑ i, v i ^ 2 ≤ ∑ j, (Aᵀ *ᵥ v) j ^ 2

namespace Tame
variable {n d r : ℕ} {A : Mat n d} {L c N : ℝ} (hA : Tame A L c N)
include hA

lemma mul_le (hL : 0 ≤ L) (M : Mat d r) : ‖A * M‖ ≤ L * ‖M‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_sq, norm_sq, Finset.sum_comm, Finset.sum_comm (γ := Fin d), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hA.upper fun a => M a j

lemma trans_le (hL : 0 ≤ L) (M : Mat n r) : ‖Aᵀ * M‖ ≤ L * ‖M‖ := by
  rcases (norm_nonneg (Aᵀ * M)).eq_or_lt with h | h
  · rw [← h]; positivity
  refine le_of_mul_le_mul_right ?_ h
  calc ‖Aᵀ * M‖ * ‖Aᵀ * M‖ = pairing (A * (Aᵀ * M)) M := by
        rw [pairing_mul, pairing_self, sq]
    _ ≤ ‖A * (Aᵀ * M)‖ * ‖M‖ := pairing_le _ _
    _ ≤ L * ‖Aᵀ * M‖ * ‖M‖ := by gcongr; exact hA.mul_le hL _
    _ = _ := by ring

lemma le_trans (M : Mat n r) {I : Finset (Fin n)} (hI : (I.card : ℝ) ≤ N)
    (hM : ∀ i ∉ I, ∀ j, M i j = 0) : c * ‖M‖ ≤ ‖Aᵀ * M‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, norm_sq, norm_sq, Finset.sum_comm, Finset.sum_comm (γ := Fin d), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hA.lower (fun a => M a j) I hI fun i hi => hM i hi j

end Tame

variable {n d r : ℕ}

/-- The backward request at `Q`: the residual of the forward reply `P = A Q`. -/
def ask (τ : ℝ) (y P : Mat n r) : Mat n r := resid τ (P - y)

/-- One correction. It uses the products `P = A Q` and `G = Aᵀ (ask τ y P)`. -/
def fix (γ : ℝ) (Q G : Mat d r) : Mat d r := move γ Q (tangent Q G)

/-- The frame after `k` corrections. Every correction uses two products. -/
def patch (A : Mat n d) (y : Mat n r) (τ γ : ℝ) (Q : Mat d r) : ℕ → Mat d r
  | 0 => Q
  | k + 1 => fix γ (patch A y τ γ Q k) (Aᵀ * ask τ y (A * patch A y τ γ Q k))

section Step
variable {A : Mat n d} {L c N τ γ s c₀ : ℝ} {y : Mat n r} {Q : Mat d r}

/-- One correction reduces the residual by a fixed factor. -/
theorem fix_step (hA : Tame A L c N) (hc : 0 < c) (hcL : c ≤ L) (hτ : 0 < τ) (hγ : 0 < γ)
    (hγ1 : γ * (2 * L + 4 * L ^ 2) ≤ 1) (hQ : Frame Q)
    (hy : ∀ I : Finset (Fin n), (I.card : ℝ) ≤ N → ∑ i ∈ I, ∑ j, y i j ^ 2 ≤ c₀ ^ 2) (hc₀ : 0 ≤ c₀)
    (hs : ‖A * Q - y‖ ≤ s) (hs1 : s ≤ 1) (hsN : s ^ 2 ≤ N * τ ^ 2) (hsc : c₀ + s ≤ c / 2) :
    let e := resid τ (A * Q - y)
    let Q' := fix γ Q (Aᵀ * ask τ y (A * Q))
    Frame Q' ∧ ‖resid τ (A * Q' - y)‖ ≤ (1 - γ * c ^ 2 / 8) * ‖e‖ ∧ ‖Q' - Q‖ ≤ 2 * γ * L * ‖e‖ := by
  intro e Q'
  have hL : 0 < L := hc.trans_le hcL
  set G := Aᵀ * e with hG
  set H := tangent Q G with hH
  have hQ' : Q' = move γ Q H := rfl
  have hQH : Qᵀ * H = 0 := orthogonal hQ G
  set I := viol τ (A * Q - y) with hI
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hs
  have hIN : (I.card : ℝ) ≤ N := by
    have h1 := viol_card hτ.le (A * Q - y)
    have h2 : ‖A * Q - y‖ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
    exact le_of_mul_le_mul_right (h1.trans (h2.trans hsN)) (by positivity)
  have he : ‖e‖ ≤ s := (resid_le hτ.le _).trans hs
  have hGL : ‖G‖ ≤ L * ‖e‖ := hA.trans_le hL.le e
  have hGc : c * ‖e‖ ≤ ‖G‖ := hA.le_trans e hIN fun i hi j => resid_zero hτ.le _ hi j
  -- the component along the frame
  have hQG : ‖Qᵀ * G‖ ≤ c / 2 * ‖e‖ := by
    have h1 : Qᵀ * G = (keep I (A * Q))ᵀ * e := by
      rw [hG, ← Matrix.mul_assoc, ← transpose_mul]
      exact trans_resid hτ.le _ _
    have h2 : ‖keep I (A * Q)‖ ≤ c / 2 := by
      have h3 : keep I (A * Q) = keep I y + keep I (A * Q - y) := by
        rw [← keep_add, add_sub_cancel]
      have h4 : ‖keep I y‖ ≤ c₀ := le_of_sq_le_sq (by rw [keep_sq]; exact hy I hIN) hc₀
      rw [h3]
      exact (norm_add_le _ _).trans ((add_le_add h4 ((keep_le _ _).trans hs)).trans hsc)
    rw [h1]
    refine (norm_mul_le' _ _).trans ?_
    rw [norm_trans]; gcongr
  have hen : ∀ M : Mat d r, energy M = ‖M‖ ^ 2 := fun M => by
    rw [energy, gram, ← pairing_trace, pairing_self]
  have hsum : ‖H‖ ^ 2 + ‖Qᵀ * G‖ ^ 2 = ‖G‖ ^ 2 := by
    have h1 := congrArg trace (tangent_gram hQ G)
    rw [trace_add] at h1
    simpa only [gram, ← pairing_trace, pairing_self] using h1
  have hHG : ‖H‖ ≤ ‖G‖ := le_of_sq_le_sq (by linarith [sq_nonneg ‖Qᵀ * G‖]) (norm_nonneg _)
  have hHc : (c / 2 * ‖e‖) ^ 2 ≤ ‖H‖ ^ 2 := by
    have h1 : (c * ‖e‖) ^ 2 ≤ ‖G‖ ^ 2 := pow_le_pow_left₀ (by positivity) hGc 2
    have h2 : ‖Qᵀ * G‖ ^ 2 ≤ (c / 2 * ‖e‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hQG 2
    linarith [sq_nonneg (c * ‖e‖)]
  have hpair : pairing G H = ‖H‖ ^ 2 := by
    have h1 : G = H + Q * (Qᵀ * G) := by rw [hH, tangent, sub_add_cancel]
    have h2 : pairing (Q * (Qᵀ * G)) H = 0 := by
      rw [pairing_mul, hQH]; simp [pairing]
    rw [pairing_comm]
    conv_lhs => rw [h1]
    rw [pairing_add, pairing_self, pairing_comm H, h2, add_zero]
  have hHe : ‖H‖ ≤ L * ‖e‖ := hHG.trans hGL
  have hγL : γ * L ≤ 1 / 2 := by
    have : 0 ≤ γ * L ^ 2 := by positivity
    linarith
  have hHs : ‖H‖ ≤ L := hHe.trans (mul_le_of_le_one_right hL.le (he.trans hs1))
  have hγH : γ * ‖H‖ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hHs hγ.le).trans hγL
  have hF : Frame Q' := move_frame γ hQ hQH
  have herr : ‖Q' - Q + γ • H‖ ≤ γ ^ 2 * ‖H‖ ^ 2 := move_error hγ.le hQ (hγH.trans (by norm_num))
  have hmove : ‖Q' - Q‖ ≤ 2 * γ * ‖H‖ := by
    have h1 : Q' - Q = (Q' - Q + γ • H) - γ • H := by abel
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
    have h2 : γ ^ 2 * ‖H‖ ^ 2 ≤ 1 / 2 * (γ * ‖H‖) := by
      calc γ ^ 2 * ‖H‖ ^ 2 = γ * ‖H‖ * (γ * ‖H‖) := by ring
        _ ≤ _ := by gcongr
    have : 0 ≤ γ * ‖H‖ := by positivity
    linarith
  refine ⟨hF, ?_, hmove.trans ?_⟩
  · set V := A * (Q' - Q) with hV
    have h1 : A * Q' - y = A * Q - y + V := by rw [hV, Matrix.mul_sub]; abel
    have h2 : ‖resid τ (A * Q' - y)‖ ^ 2 ≤ ‖e + V‖ ^ 2 := by
      rw [h1]; exact pow_le_pow_left₀ (norm_nonneg _) (resid_add hτ.le _ _) 2
    have h3 : pairing e V ≤ -(γ * ‖H‖ ^ 2) + ‖G‖ * (γ ^ 2 * ‖H‖ ^ 2) := by
      have h4 : pairing e V = pairing G (Q' - Q) := by
        rw [hV, pairing_comm, pairing_mul, pairing_comm]
      have h5 : Q' - Q = (Q' - Q + γ • H) + (-γ) • H := by rw [neg_smul]; abel
      rw [h4, h5, pairing_add, pairing_smul, hpair]
      have h6 := (pairing_le G (Q' - Q + γ • H)).trans
        (mul_le_mul_of_nonneg_left herr (norm_nonneg G))
      linarith
    have h4 : ‖V‖ ^ 2 ≤ L ^ 2 * (2 * γ * ‖H‖) ^ 2 := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ((hA.mul_le hL.le _).trans ?_) 2
      gcongr
    have hG1 : ‖G‖ ≤ L := hGL.trans (mul_le_of_le_one_right hL.le (he.trans hs1))
    have h5 : ‖e + V‖ ^ 2 ≤ ‖e‖ ^ 2 - γ * ‖H‖ ^ 2 := by
      rw [norm_add_two]
      have h6 : ‖G‖ * (γ ^ 2 * ‖H‖ ^ 2) ≤ L * (γ ^ 2 * ‖H‖ ^ 2) := by gcongr
      have h7 := mul_le_mul_of_nonneg_right hγ1 (show 0 ≤ γ * ‖H‖ ^ 2 by positivity)
      linarith
    have hq : 0 ≤ 1 - γ * c ^ 2 / 8 := by
      have h6 : γ * c ^ 2 ≤ γ * L ^ 2 := by gcongr
      have h7 : 0 ≤ γ * L := by positivity
      linarith
    refine le_of_sq_le_sq ?_ (by positivity)
    have h6 := mul_le_mul_of_nonneg_left hHc hγ.le
    have h7 : 0 ≤ (γ * c ^ 2 / 8 * ‖e‖) ^ 2 := by positivity
    calc _ ≤ ‖e‖ ^ 2 - γ * ‖H‖ ^ 2 := h2.trans h5
      _ ≤ ‖e‖ ^ 2 - γ * (c / 2 * ‖e‖) ^ 2 := by linarith
      _ ≤ _ := by linarith
  · calc 2 * γ * ‖H‖ ≤ 2 * γ * (L * ‖e‖) := by gcongr
      _ = _ := by ring

/-- All corrections stay near the initial frame and the residual decays geometrically. -/
theorem patch_all (hA : Tame A L c N) (hc : 0 < c) (hcL : c ≤ L) (hτ : 0 < τ) (hγ : 0 < γ)
    (hγ1 : γ * (2 * L + 4 * L ^ 2) ≤ 1) (hQ : Frame Q)
    (hy : ∀ I : Finset (Fin n), (I.card : ℝ) ≤ N → ∑ i ∈ I, ∑ j, y i j ^ 2 ≤ c₀ ^ 2) (hc₀ : 0 ≤ c₀)
    (hs1 : s ≤ 1) (hsN : s ^ 2 ≤ N * τ ^ 2) (hsc : c₀ + s ≤ c / 2)
    (hδ : (1 + 16 * L ^ 2 / c ^ 2) * ‖A * Q - y‖ ≤ s) (k : ℕ) :
    Frame (patch A y τ γ Q k) ∧
    ‖patch A y τ γ Q k - Q‖ ≤ 16 * L / c ^ 2 * ‖A * Q - y‖ ∧
    ‖resid τ (A * patch A y τ γ Q k - y)‖ ≤ (1 - γ * c ^ 2 / 8) ^ k * ‖A * Q - y‖ := by
  have hL : 0 < L := hc.trans_le hcL
  set δ := ‖A * Q - y‖ with hδd
  have hδ0 : 0 ≤ δ := norm_nonneg _
  set q := 1 - γ * c ^ 2 / 8 with hq
  have hγc : 0 < γ * c ^ 2 := by positivity
  have hq0 : 0 ≤ q := by
    have h6 : γ * c ^ 2 ≤ γ * L ^ 2 := by gcongr
    have h7 : 0 ≤ γ * L := by positivity
    linarith
  have hq1 : q < 1 := by linarith
  -- the total movement
  set P : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k,
    2 * γ * L * ‖resid τ (A * patch A y τ γ Q j - y)‖ with hP
  have key : ∀ k, Frame (patch A y τ γ Q k) ∧ ‖patch A y τ γ Q k - Q‖ ≤ P k ∧
      (1 - q) * P k + 2 * γ * L * ‖resid τ (A * patch A y τ γ Q k - y)‖ ≤ 2 * γ * L * δ ∧
      ‖resid τ (A * patch A y τ γ Q k - y)‖ ≤ q ^ k * δ := by
    intro k
    induction k with
    | zero =>
      have h1 : ‖resid τ (A * Q - y)‖ ≤ δ := resid_le hτ.le _
      refine ⟨hQ, by simp [hP, patch], ?_, by simpa [patch] using h1⟩
      simp only [hP, Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, patch]
      gcongr
    | succ k ih =>
      obtain ⟨i1, i2, i3, i4⟩ := ih
      set R := patch A y τ γ Q k with hR
      set e := ‖resid τ (A * R - y)‖ with he
      have he0 : 0 ≤ e := norm_nonneg _
      have h1 : P k ≤ 16 * L / c ^ 2 * δ := by
        have h2 : γ * c ^ 2 / 8 * P k ≤ 2 * γ * L * δ := by
          have : 0 ≤ 2 * γ * L * e := by positivity
          have h3 : 1 - q = γ * c ^ 2 / 8 := by rw [hq]; ring
          rw [h3] at i3; linarith
        have h3 : P k = γ * c ^ 2 / 8 * P k * (8 / (γ * c ^ 2)) := by field_simp
        rw [h3]
        calc _ ≤ 2 * γ * L * δ * (8 / (γ * c ^ 2)) := by gcongr
          _ = _ := by field_simp; ring
      have h2 : ‖A * R - y‖ ≤ s := by
        have h3 : A * R - y = A * (R - Q) + (A * Q - y) := by rw [Matrix.mul_sub]; abel
        rw [h3]
        refine (norm_add_le _ _).trans (le_trans ?_ hδ)
        have h4 := (hA.mul_le hL.le (R - Q)).trans
          (mul_le_mul_of_nonneg_left (i2.trans h1) hL.le)
        calc _ ≤ L * (16 * L / c ^ 2 * δ) + δ := add_le_add h4 le_rfl
          _ = _ := by ring
      obtain ⟨j1, j2, j3⟩ := fix_step hA hc hcL hτ hγ hγ1 i1 hy hc₀ h2 hs1 hsN hsc
      have j2 : ‖resid τ (A * fix γ R (Aᵀ * ask τ y (A * R)) - y)‖ ≤ q * e := j2
      have j3 : ‖fix γ R (Aᵀ * ask τ y (A * R)) - R‖ ≤ 2 * γ * L * e := j3
      have hPk : P (k + 1) = P k + 2 * γ * L * e := by
        rw [hP]; exact Finset.sum_range_succ _ _
      have hnext : patch A y τ γ Q (k + 1) = fix γ R (Aᵀ * ask τ y (A * R)) := rfl
      rw [hnext, hPk]
      refine ⟨j1, ?_, ?_, ?_⟩
      · calc _ = ‖(fix γ R (Aᵀ * ask τ y (A * R)) - R) + (R - Q)‖ := by rw [sub_add_sub_cancel]
          _ ≤ _ := (norm_add_le _ _).trans (by linarith)
      · have h3 := mul_le_mul_of_nonneg_left j2 (show 0 ≤ 2 * γ * L by positivity)
        linarith
      · refine j2.trans ?_
        rw [pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left i4 hq0
  obtain ⟨h1, h2, h3, h4⟩ := key k
  refine ⟨h1, h2.trans ?_, h4⟩
  have h5 : γ * c ^ 2 / 8 * P k ≤ 2 * γ * L * δ := by
    have h6 : 0 ≤ 2 * γ * L * ‖resid τ (A * patch A y τ γ Q k - y)‖ := by positivity
    have h7 : 1 - q = γ * c ^ 2 / 8 := by rw [hq]; ring
    rw [h7] at h3; linarith
  have h6 : P k = γ * c ^ 2 / 8 * P k * (8 / (γ * c ^ 2)) := by field_simp
  rw [h6]
  calc _ ≤ 2 * γ * L * δ * (8 / (γ * c ^ 2)) := by gcongr
    _ = _ := by field_simp; ring

end Step

end Band
