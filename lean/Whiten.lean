import Fitted
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-! **Dividing by the noise root.** A displacement within the budget is `√A` times a vector whose
second moment is at most `δ`. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

/-- Cauchy--Schwarz for integrals. -/
theorem int_mul_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have i1 : Integrable (fun x => f x ^ 2) μ := hf.integrable_sq
  have i2 : Integrable (fun x => g x ^ 2) μ := hg.integrable_sq
  have i3 : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  have key : ∀ t : ℝ, 0 ≤ (∫ x, f x ^ 2 ∂μ) * (t * t) + (2 * ∫ x, f x * g x ∂μ) * t + ∫ x, g x ^ 2 ∂μ := fun t => by
    have h : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have e : ∀ x, (t * f x + g x) ^ 2 = t * t * f x ^ 2 + 2 * t * (f x * g x) + g x ^ 2 := fun x => by ring
    have j1 : Integrable (fun x => t * t * f x ^ 2) μ := i1.const_mul _
    have j2 : Integrable (fun x => 2 * t * (f x * g x)) μ := i3.const_mul _
    have j3 : Integrable (fun x => t * t * f x ^ 2 + 2 * t * (f x * g x)) μ := j1.add j2
    simp only [e] at h
    rw [integral_add j3 i2, integral_add j1 j2, integral_const_mul, integral_const_mul] at h
    linarith
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

variable {s B : Type} [Fintype s] [DecidableEq s] [MeasurableSpace B]

/-- A symmetric generalized inverse of the root. -/
theorem pseudo (S : Matrix s s ℝ) (hS : S.PosSemidef) : ∃ W : Matrix s s ℝ, (S * W)ᵀ = S * W ∧ Wᵀ = W ∧ S * W * S = S := by
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ S) := fun f => (Matrix.finite_real_spectrum (A := S)).continuousOn f
  have hS' : IsSelfAdjoint S := hS.isHermitian
  have e : S * cfc (fun x : ℝ => x⁻¹) S = cfc (fun x : ℝ => x * x⁻¹) S := by
    rw [cfc_mul (fun x : ℝ => x) (fun x : ℝ => x⁻¹) S (hc _) (hc _), cfc_id' ℝ S]
  refine ⟨cfc (fun x : ℝ => x⁻¹) S, ?_, ?_, ?_⟩
  · rw [e, ← conjTranspose_eq_transpose_of_trivial]
    exact (cfc_predicate (p := IsSelfAdjoint) (fun x : ℝ => x * x⁻¹) S)
  · rw [← conjTranspose_eq_transpose_of_trivial]
    exact (cfc_predicate (p := IsSelfAdjoint) (fun x : ℝ => x⁻¹) S)
  · rw [e]
    nth_rw 2 [← cfc_id' ℝ S]
    rw [← cfc_mul (fun x : ℝ => x * x⁻¹) (fun x : ℝ => x) S (hc _) (hc _)]
    conv_rhs => rw [← cfc_id' ℝ S]
    refine cfc_congr fun x _ => ?_
    rcases eq_or_ne x 0 with rfl | h
    · simp
    · field_simp

variable {ρ : Measure B} [IsProbabilityMeasure ρ] {δ : ℝ} {A : Matrix s s ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A displacement within the budget is a multiple of the noise root. -/
theorem whiten (δ0 : 0 ≤ δ) (hA : A.PosSemidef) {R : Ω → s → ℝ} (h2 : MemLp R 2 P)
    (h : ∀ v : s → ℝ, ∫ ω, (v ⬝ᵥ R ω) ^ 2 ∂P ≤ δ * (v ⬝ᵥ A *ᵥ v)) :
    ∃ W : Matrix s s ℝ, (∀ᵐ ω ∂P, root A *ᵥ (W *ᵥ R ω) = R ω) ∧ MemLp (fun ω => W *ᵥ R ω) 2 P ∧
      ∀ v : s → ℝ, ∫ ω, (v ⬝ᵥ (W *ᵥ R ω)) ^ 2 ∂P ≤ δ * len v := by
  obtain ⟨W, h1, h3, h4⟩ := pseudo (root A) (root_psd A)
  obtain ⟨S, hS⟩ : ∃ S, S = root A := ⟨_, rfl⟩
  rw [← hS] at h1 h4
  have Ss : Sᵀ = S := by rw [hS, root_symm]
  have h5 : S * (S * W) = S := by
    have := congrArg transpose h4
    rwa [transpose_mul, h1, Ss] at this
  have mv : ∀ (M : Matrix s s ℝ) (v : s → ℝ) ω, v ⬝ᵥ (M *ᵥ R ω) = (Mᵀ *ᵥ v) ⬝ᵥ R ω := fun M v ω => by
    rw [dotProduct_mulVec, mulVec_transpose]
  have two : ∀ M : Matrix s s ℝ, MemLp (fun ω => M *ᵥ R ω) 2 P := fun M => by
    refine memLp_pi_iff.2 fun i => ?_
    exact dot_memLp h2 (M i)
  refine ⟨W, ?_, two W, fun v => ?_⟩
  · have z : ∀ i : s, ∀ᵐ ω ∂P, (Pi.single i 1 - (S * W) *ᵥ Pi.single i 1) ⬝ᵥ R ω = 0 := fun i => by
      have n : ∫ ω, ((Pi.single i 1 - (S * W) *ᵥ Pi.single i 1) ⬝ᵥ R ω) ^ 2 ∂P ≤ 0 := by
        refine (h _).trans (le_of_eq ?_)
        rw [← root_len hA, ← hS, mulVec_sub, mulVec_mulVec, h5, sub_self]
        simp [len]
      have n' := le_antisymm n (integral_nonneg fun _ => sq_nonneg _)
      have := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (dot_memLp h2 _).integrable_sq).1 n'
      filter_upwards [this] with ω hω
      exact pow_eq_zero_iff two_ne_zero |>.1 hω
    filter_upwards [ae_all_iff.2 z] with ω hω
    rw [mulVec_mulVec, ← hS]
    funext i
    have := hω i
    rw [sub_dotProduct, single_one_dotProduct, sub_eq_zero] at this
    rw [this]
    conv_rhs => rw [← h1]
    rw [← mv, single_one_dotProduct]
  · simp only [mv W v]
    refine (h _).trans (mul_le_mul_of_nonneg_left ?_ δ0)
    rw [h3, ← root_len hA, ← hS, mulVec_mulVec]
    unfold len
    have e1 : ((S * W) *ᵥ v) ⬝ᵥ ((S * W) *ᵥ v) = v ⬝ᵥ ((S * W) *ᵥ v) := by
      rw [dotProduct_mulVec, vecMul_mulVec, h1, ← Matrix.mul_assoc, h4, dotProduct_mulVec, dotProduct_comm]
    have e2 : 0 ≤ (v - (S * W) *ᵥ v) ⬝ᵥ (v - (S * W) *ᵥ v) := len_nonneg _
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, e1, dotProduct_comm ((S * W) *ᵥ v) v] at e2
    linarith

end MNL
