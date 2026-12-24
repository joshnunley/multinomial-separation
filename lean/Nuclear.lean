import Losses

/-! **The nuclear norm** of a rectangular matrix, as the trace of the root of its Gram matrix. It is
the largest pairing with a contraction, and a frame attains it. -/

open MeasureTheory ProbabilityTheory Matrix Real Set Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {m d s t : Type} [Fintype m] [Fintype d] [Fintype s] [Fintype t] [DecidableEq s]

/-- The nuclear norm. -/
def nuc (M : Matrix m s ℝ) : ℝ := (rt M).trace

theorem nuc_cont : Continuous fun M : Matrix m s ℝ => nuc M := continuous_rt.matrix_trace

theorem frame_contr {W U : Matrix m s ℝ} (hW : W ∈ frames m s) (hU : U ∈ contractions m s) :
    Wᵀ * U ∈ contractions s s := fun y => by
  rw [← mulVec_mulVec]
  exact (transpose_mem (frames_sub hW) _).trans (hU y)

theorem psd_pair {S K : Matrix s s ℝ} (hS : S.PosSemidef) (hK : K ∈ contractions s s) : dot S K ≤ S.trace := by
  obtain ⟨r, r1, r2⟩ : ∃ r : Matrix s s ℝ, rᵀ = r ∧ r * r = S :=
    ⟨CFC.sqrt S, psd_symm (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)),
      CFC.sqrt_mul_sqrt_self _ (nonneg_iff_posSemidef.mpr hS)⟩
  have e1 : dot S K = dot r (K * r) := by
    rw [dot_eq_trace, dot_eq_trace, ← r2, transpose_mul, r1, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  have e2 : S.trace = sqn r := by rw [sqn_trace, r1, r2]
  rw [e1, e2]
  have h1 := (le_abs_self _).trans (abs_dot_le r (K * r))
  have h2 := sqrt_le_sqrt (sqn_mul_le hK r)
  have h3 := mul_le_mul_of_nonneg_left h2 (sqrt_nonneg (sqn r))
  rw [mul_self_sqrt (sqn_nonneg r)] at h3
  exact h1.trans h3

theorem dot_frame {W : Matrix m s ℝ} (A : Matrix s s ℝ) (U : Matrix m s ℝ) : dot (W * A) U = dot A (Wᵀ * U) := by
  rw [dot_comm, dot_mul_right, dot_comm]

theorem dot_le_nuc (hsm : Fintype.card s ≤ Fintype.card m) (M : Matrix m s ℝ) {U : Matrix m s ℝ}
    (hU : U ∈ contractions m s) : dot M U ≤ nuc M := by
  obtain ⟨W, hW, e⟩ := polar hsm M
  calc dot M U = dot (rt M) (Wᵀ * U) := by conv_lhs => rw [e, dot_frame]
    _ ≤ _ := psd_pair (rt_psd M) (frame_contr hW hU)

theorem nuc_att (hsm : Fintype.card s ≤ Fintype.card m) (M : Matrix m s ℝ) :
    ∃ W ∈ frames m s, dot M W = nuc M := by
  obtain ⟨W, hW, e⟩ := polar hsm M
  refine ⟨W, hW, ?_⟩
  conv_lhs => rw [e, dot_frame, show Wᵀ * W = 1 from hW, dot_eq_trace, Matrix.mul_one, rt_symm]
  rfl

/-- The nuclear norm is the largest pairing with a contraction. -/
theorem nuc_greatest (hsm : Fintype.card s ≤ Fintype.card m) (M : Matrix m s ℝ) :
    IsGreatest ((fun U => dot M U) '' contractions m s) (nuc M) := by
  obtain ⟨W, hW, e⟩ := nuc_att hsm M
  refine ⟨⟨W, frames_sub hW, e⟩, ?_⟩
  rintro _ ⟨U, hU, rfl⟩
  exact dot_le_nuc hsm M hU

theorem nuc_lip (hsm : Fintype.card s ≤ Fintype.card m) (M N : Matrix m s ℝ) :
    |nuc M - nuc N| ≤ √(Fintype.card s) * √(sqn (M - N)) := by
  have key : ∀ M N : Matrix m s ℝ, nuc M - nuc N ≤ √(Fintype.card s) * √(sqn (M - N)) := fun M N => by
    obtain ⟨W, hW, e⟩ := nuc_att hsm M
    have h1 := dot_le_nuc hsm N (frames_sub hW)
    have h2 := (le_abs_self _).trans (abs_dot_le (M - N) W)
    rw [dot_sub_left, frame_size hW] at h2
    linarith
  have h1 := key M N
  have h2 := key N M
  rw [sqn_sub_comm N M] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

/-- An orthogonal matrix turns the nuclear norm of `B Qᵀ H` into a linear payoff. -/
theorem nuc_rot (hsm : Fintype.card s ≤ Fintype.card m) (B : Matrix m s ℝ) (Q H : Matrix d s ℝ) :
    ∃ O ∈ frames s s, dot Q (H * O * rt B) = -nuc (B * Qᵀ * H) := by
  obtain ⟨V, hV, eB⟩ := polar hsm B
  obtain ⟨N, hN⟩ : ∃ N, N = rt B * Qᵀ * H := ⟨_, rfl⟩
  have eM : B * Qᵀ * H = V * N := by
    conv_lhs => rw [eB]
    simp only [hN, Matrix.mul_assoc]
  have en : nuc (B * Qᵀ * H) = nuc N := by
    unfold nuc
    congr 1
    refine rt_unique (rt_psd N) ?_
    rw [rt_sq, eM, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, show Vᵀ * V = 1 from hV, Matrix.one_mul]
  obtain ⟨W, hW, e⟩ := nuc_att le_rfl N
  refine ⟨-Wᵀ, ?_, ?_⟩
  · change (-Wᵀ)ᵀ * -Wᵀ = 1
    rw [transpose_neg, transpose_transpose, neg_mul_neg]
    exact mul_eq_one_comm.1 hW
  · have h0 : dot Q (H * Wᵀ * rt B) = dot N W := by
      rw [dot_comm N W, dot_eq_trace, dot_eq_trace, hN]
      have := trace_mul_comm (Qᵀ * H) (Wᵀ * rt B)
      simpa only [Matrix.mul_assoc] using this
    have h1 : dot Q (H * -Wᵀ * rt B) = -dot N W := by
      rw [Matrix.mul_neg, Matrix.neg_mul, ← h0, dot_eq_trace, dot_eq_trace, Matrix.mul_neg, trace_neg]
    rw [h1, e, en]

end MNL
