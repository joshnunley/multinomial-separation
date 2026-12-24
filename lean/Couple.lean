import Mixed
import Brouwer
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! **The covariance coupling.** Two fits for the same rows and the same ratio have a coupling with a
common row and a jointly normal pair of noises whose displacements satisfy `E R₁ R₂ᵀ = δ E N₁ N₂ᵀ`.
Every linear combination is then a fit with its own noise covariance. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder BoundedContinuousFunction

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

/-- A second moment moves along a measure preserving map. -/
theorem moved {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} {g : Ω → Ω'}
    (mp : MeasurePreserving g μ ν) {f : Ω' → ℝ} (hf : MemLp f 2 ν) : ∫ ω, f (g ω) ^ 2 ∂μ = ∫ x, f x ^ 2 ∂ν := by
  have h := hf.integrable_sq.1
  rw [← mp.map_eq] at h ⊢
  exact (integral_map mp.measurable.aemeasurable h).symm

/-- Brouwer's theorem for a compact convex set of matrices. -/
theorem fixed_matrix {s t : Type} [Fintype s] [Fintype t] {K : Set (Matrix s t ℝ)} (kK : IsCompact K) (cK : Convex ℝ K)
    (nK : K.Nonempty) {f : Matrix s t ℝ → Matrix s t ℝ} (hf : ContinuousOn f K) (hK : MapsTo f K K) : ∃ x ∈ K, f x = x := by
  let e : Matrix s t ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ (Matrix s t ℝ))) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have k1 : IsCompact (e '' K) := kK.image e.continuous
  have k2 : Convex ℝ (e '' K) := cK.linear_image e.toLinearEquiv.toLinearMap
  have k3 : ContinuousOn (fun x => e (f (e.symm x))) (e '' K) := by
    refine e.continuous.comp_continuousOn (hf.comp e.symm.continuous.continuousOn ?_)
    rintro _ ⟨x, hx, rfl⟩
    simpa using hx
  obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := Ball.brouwer k1 k2 (nK.image _) k3 (by
    rintro _ ⟨x, hx, rfl⟩
    simpa using hK hx)
  exact ⟨x, hx, e.injective (by simpa using h)⟩

variable {s t B : Type} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t] [MeasurableSpace B]
  [TopologicalSpace B] [PolishSpace B] [BorelSpace B] {ρ : Measure B} [IsProbabilityMeasure ρ] {δ : ℝ}

/-- A bilinear form bounded by the product of the norms is a contraction. -/
theorem contraction_of {K : Matrix s t ℝ} (h : ∀ u v, (u ⬝ᵥ K *ᵥ v) ^ 2 ≤ len u * len v) : K ∈ contractions s t := by
  intro v
  have := h (K *ᵥ v) v
  change len (K *ᵥ v) ^ 2 ≤ _ at this
  change len (K *ᵥ v) ≤ len v
  rcases (len_nonneg (K *ᵥ v)).eq_or_lt with h0 | h0
  · rw [← h0]; exact len_nonneg v
  · rw [sq] at this
    exact le_of_mul_le_mul_left this h0

/-- The fixed point: a cross covariance that agrees with the mixed moment of the displacements. -/
theorem match_moments (δ0 : 0 < δ) {p : (s → ℝ) × B → s → ℝ} {q : (t → ℝ) × B → t → ℝ}
    (hp : MemLp p 2 (base s ρ)) (hq : MemLp q 2 (base t ρ))
    (bp : ∀ v, ∫ ω, (v ⬝ᵥ p ω) ^ 2 ∂(base s ρ) ≤ δ * len v) (bq : ∀ v, ∫ ω, (v ⬝ᵥ q ω) ^ 2 ∂(base t ρ) ≤ δ * len v) :
    ∃ K ∈ contractions s t, ∀ u v,
      ∫ ω, (u ⬝ᵥ p (ω.1.1, ω.2)) * (v ⬝ᵥ q (turn K ω, ω.2)) ∂(twin s t ρ) = δ * (u ⬝ᵥ K *ᵥ v) := by
  let F : Matrix s t ℝ → Matrix s t ℝ := fun K => Matrix.of fun i j =>
    δ⁻¹ * ∫ ω, p (ω.1.1, ω.2) i * q (turn K ω, ω.2) j ∂(twin s t ρ)
  have ep : ∀ i, MemLp (fun ω => p ω i) 2 (base s ρ) := memLp_pi_iff.1 hp
  have eq : ∀ i, MemLp (fun ω => q ω i) 2 (base t ρ) := memLp_pi_iff.1 hq
  have form : ∀ K ∈ contractions s t, ∀ u v, u ⬝ᵥ F K *ᵥ v =
      δ⁻¹ * ∫ ω, (u ⬝ᵥ p (ω.1.1, ω.2)) * (v ⬝ᵥ q (turn K ω, ω.2)) ∂(twin s t ρ) := fun K hK u v => by
    have i0 : ∀ i j, Integrable (fun ω : Twin s t B => p (ω.1.1, ω.2) i * q (turn K ω, ω.2) j) (twin s t ρ) := fun i j =>
      ((ep i).comp_measurePreserving fst_law).integrable_mul ((eq j).comp_measurePreserving (snd_law hK))
    have e : ∀ ω : Twin s t B, (u ⬝ᵥ p (ω.1.1, ω.2)) * (v ⬝ᵥ q (turn K ω, ω.2)) =
        ∑ i, ∑ j, u i * v j * (p (ω.1.1, ω.2) i * q (turn K ω, ω.2) j) := fun ω => by
      unfold dotProduct
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [e]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (i0 i j).const_mul _, Finset.mul_sum]
    unfold dotProduct mulVec dotProduct
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (i0 i j).const_mul _, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
    simp only [F, Matrix.of_apply]
    ring
  have maps : MapsTo F (contractions s t) (contractions s t) := fun K hK => contraction_of fun u v => by
    rw [form K hK, mul_pow]
    have h1 := (dot_memLp hp u).comp_measurePreserving (fst_law (t := t) (ρ := ρ))
    have h2 := (dot_memLp hq v).comp_measurePreserving (snd_law (ρ := ρ) hK)
    have cs := int_mul_sq_le h1 h2
    have e1 : ∫ ω, ((fun ω => u ⬝ᵥ p ω) ∘ fun ω : Twin s t B => (ω.1.1, ω.2)) ω ^ 2 ∂(twin s t ρ) ≤ δ * len u := by
      exact (moved fst_law (dot_memLp hp u)).le.trans (bp u)
    have e2 : ∫ ω, ((fun ω => v ⬝ᵥ q ω) ∘ fun ω : Twin s t B => (turn K ω, ω.2)) ω ^ 2 ∂(twin s t ρ) ≤ δ * len v := by
      exact (moved (snd_law hK) (dot_memLp hq v)).le.trans (bq v)
    have n1 : 0 ≤ ∫ ω, ((fun ω => v ⬝ᵥ q ω) ∘ fun ω : Twin s t B => (turn K ω, ω.2)) ω ^ 2 ∂(twin s t ρ) :=
      integral_nonneg fun _ => sq_nonneg _
    have := cs.trans (mul_le_mul e1 e2 n1 (mul_nonneg δ0.le (len_nonneg u)))
    calc δ⁻¹ ^ 2 * _ ≤ δ⁻¹ ^ 2 * (δ * len u * (δ * len v)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = len u * len v := by field_simp
  have cont : ContinuousOn F (contractions s t) := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    exact continuousOn_const.mul (mixed_cont (ep i) (eq j))
  obtain ⟨K, hK, h⟩ := fixed_matrix isCompact_contractions convex_contractions ⟨0, zero_mem⟩ cont maps
  refine ⟨K, hK, fun u v => ?_⟩
  have := form K hK u v
  rw [h] at this
  rw [this]
  field_simp

/-- The covariance of a combination of two noises with cross covariance `C`. -/
def cov {κ : Type} (A₁ : Matrix s s ℝ) (A₂ : Matrix t t ℝ) (C : Matrix s t ℝ) (M₁ : Matrix κ s ℝ) (M₂ : Matrix κ t ℝ) : Matrix κ κ ℝ :=
  M₁ * A₁ * M₁ᵀ + M₂ * A₂ * M₂ᵀ + M₁ * C * M₂ᵀ + M₂ * Cᵀ * M₁ᵀ

/-- **The coupling.** Both fits live on one space with a common row. Every linear combination of
their noises and displacements is a fit at the same ratio. -/
theorem couple (δ0 : 0 < δ) {A₁ : Matrix s s ℝ} {A₂ : Matrix t t ℝ} {r₁ : (s → ℝ) × B → s → ℝ} {r₂ : (t → ℝ) × B → t → ℝ}
    (h₁ : Fit ρ δ A₁ r₁) (h₂ : Fit ρ δ A₂ r₂) :
    ∃ (C : Matrix s t ℝ) (z : Twin s t B → t → ℝ), MeasurePreserving (fun ω => (z ω, ω.2)) (twin s t ρ) (base t ρ) ∧
      (∃ K : Matrix s t ℝ, C = root A₁ * K * root A₂ ∧ z = turn K) ∧
      (∀ (u : s → ℝ) (v : t → ℝ), ∫ ω, (u ⬝ᵥ r₁ (seen A₁ (ω.1.1, ω.2))) * (v ⬝ᵥ r₂ (seen A₂ (z ω, ω.2))) ∂(twin s t ρ) = δ * (u ⬝ᵥ C *ᵥ v)) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (M₁ : Matrix κ s ℝ) (M₂ : Matrix κ t ℝ),
        Fits ρ δ (cov A₁ A₂ C M₁ M₂) (twin s t ρ)
          (fun ω => M₁ *ᵥ (root A₁ *ᵥ ω.1.1) + M₂ *ᵥ (root A₂ *ᵥ z ω)) Prod.snd
          (fun ω => M₁ *ᵥ r₁ (seen A₁ (ω.1.1, ω.2)) + M₂ *ᵥ r₂ (seen A₂ (z ω, ω.2))) := by
  obtain ⟨W₁, a1, l1, b1⟩ := whiten δ0.le h₁.2.psd h₁.2.sq h₁.2.budget
  obtain ⟨W₂, a2, l2, b2⟩ := whiten δ0.le h₂.2.psd h₂.2.sq h₂.2.budget
  obtain ⟨K, hK, hm⟩ := match_moments δ0 l1 l2 b1 b2
  have mp1 : MeasurePreserving (fun ω : Twin s t B => (ω.1.1, ω.2)) (twin s t ρ) (base s ρ) := fst_law
  have mp2 := snd_law (ρ := ρ) hK
  have cross : ∀ (u : s → ℝ) (v : t → ℝ), ∫ ω, (u ⬝ᵥ r₁ (seen A₁ (ω.1.1, ω.2))) * (v ⬝ᵥ r₂ (seen A₂ (turn K ω, ω.2))) ∂(twin s t ρ) =
      δ * (u ⬝ᵥ (root A₁ * K * root A₂) *ᵥ v) := fun u v => by
    have mv : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) (v x : ι → ℝ), v ⬝ᵥ (root S *ᵥ x) = (root S *ᵥ v) ⬝ᵥ x :=
      fun S v x => by rw [dotProduct_mulVec, ← mulVec_transpose, root_symm]
    have e1 : u ⬝ᵥ (root A₁ * K * root A₂) *ᵥ v = (root A₁ *ᵥ u) ⬝ᵥ K *ᵥ (root A₂ *ᵥ v) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, mv]
    rw [e1, ← hm]
    refine integral_congr_ae ?_
    filter_upwards [mp1.quasiMeasurePreserving.ae a1, mp2.quasiMeasurePreserving.ae a2] with ω h1 h2
    rw [← mv, ← mv, h1, h2]
  refine ⟨root A₁ * K * root A₂, turn K, mp2, ⟨K, rfl, rfl⟩, cross, fun κ _ _ M₁ M₂ => ?_⟩
  obtain ⟨S₁, hS₁⟩ : ∃ S, S = root A₁ := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S, S = root A₂ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = root (1 - Kᵀ * K) := ⟨_, rfl⟩
  have g1 : S₁ᵀ = S₁ := by rw [hS₁, root_symm]
  have g2 : S₂ᵀ = S₂ := by rw [hS₂, root_symm]
  have g3 : S₁ * S₁ = A₁ := by rw [hS₁, root_sq h₁.2.psd]
  have g4 : S₂ * S₂ = A₂ := by rw [hS₂, root_sq h₂.2.psd]
  have g5 : T * Tᵀ = 1 - Kᵀ * K := by rw [hT, root_gram (room hK)]
  rw [← hS₁, ← hS₂]
  have cv : (M₁ * S₁ + M₂ * S₂ * Kᵀ) * (M₁ * S₁ + M₂ * S₂ * Kᵀ)ᵀ + (M₂ * S₂ * T) * (M₂ * S₂ * T)ᵀ =
      cov A₁ A₂ (S₁ * K * S₂) M₁ M₂ := by
    have e : (M₂ * S₂ * T) * (M₂ * S₂ * T)ᵀ = M₂ * S₂ * (T * Tᵀ) * (S₂ * M₂ᵀ) := by
      rw [transpose_mul, transpose_mul, g2]; simp only [Matrix.mul_assoc]
    rw [e, g5]
    unfold cov
    simp only [transpose_add, transpose_mul, transpose_transpose, g1, g2, ← g3, ← g4]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  have psd : (cov A₁ A₂ (S₁ * K * S₂) M₁ M₂).PosSemidef := by
    rw [← cv]
    have p : ∀ {ι : Type} [Fintype ι] (M : Matrix κ ι ℝ), (M * Mᵀ).PosSemidef := fun M => by
      simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose M
    exact (p _).add (p _)
  have ez : ∀ ω : Twin s t B, M₁ *ᵥ (S₁ *ᵥ ω.1.1) + M₂ *ᵥ (S₂ *ᵥ turn K ω) =
      (M₁ * S₁ + M₂ * S₂ * Kᵀ) *ᵥ ω.1.1 + (M₂ * S₂ * T) *ᵥ ω.1.2 := fun ω => by
    unfold turn
    rw [← hT]
    simp only [mulVec_add, add_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    abel
  have m1 : Measurable fun ω : Twin s t B => r₁ (seen A₁ (ω.1.1, ω.2)) := h₁.1.comp ((MNL.seen_law ρ A₁).measurable.comp mp1.measurable)
  have m2 : Measurable fun ω : Twin s t B => r₂ (seen A₂ (turn K ω, ω.2)) := h₂.1.comp ((MNL.seen_law ρ A₂).measurable.comp mp2.measurable)
  have mM : ∀ {ι : Type} [Fintype ι] (M : Matrix κ ι ℝ) {R : Twin s t B → ι → ℝ}, MemLp R 2 (twin s t ρ) →
      MemLp (fun ω => M *ᵥ R ω) 2 (twin s t ρ) := fun M R hR => memLp_pi_iff.2 fun i => dot_memLp hR (M i)
  have sq1 := h₁.2.sq.comp_measurePreserving mp1
  have sq2 := h₂.2.sq.comp_measurePreserving mp2
  refine ⟨psd, ?_, measurable_snd, ?_, ?_, (mM M₁ sq1).add (mM M₂ sq2), fun v => ?_⟩
  · simp only [ez]
    exact ((mulVec_cont _).measurable.comp (measurable_fst.comp measurable_fst)).add
      ((mulVec_cont _).measurable.comp (measurable_snd.comp measurable_fst))
  · exact ((mulVec_cont M₁).measurable.comp m1).add ((mulVec_cont M₂).measurable.comp m2)
  · simp only [ez]
    have h := sum_law (M₁ * S₁ + M₂ * S₂ * Kᵀ) (M₂ * S₂ * T) psd cv
    have mz : Measurable fun z : (s → ℝ) × (t → ℝ) => (M₁ * S₁ + M₂ * S₂ * Kᵀ) *ᵥ z.1 + (M₂ * S₂ * T) *ᵥ z.2 :=
      (((mulVec_cont _).comp continuous_fst).add ((mulVec_cont _).comp continuous_snd)).measurable
    have h' : MeasurePreserving (Prod.map (fun z : (s → ℝ) × (t → ℝ) => (M₁ * S₁ + M₂ * S₂ * Kᵀ) *ᵥ z.1 + (M₂ * S₂ * T) *ᵥ z.2) (id : B → B))
        (((gv s).prod (gv t)).prod ρ) ((gauss (cov A₁ A₂ (S₁ * K * S₂) M₁ M₂)).prod ρ) :=
      (⟨mz, h⟩ : MeasurePreserving _ _ _).prod (MeasurePreserving.id ρ)
    exact h'.map_eq
  · -- the budget
    obtain ⟨u, hu⟩ : ∃ u, u = S₁ *ᵥ (M₁ᵀ *ᵥ v) := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = S₂ *ᵥ (M₂ᵀ *ᵥ v) := ⟨_, rfl⟩
    let q₁ : Twin s t B → s → ℝ := fun ω => W₁ *ᵥ r₁ (seen A₁ (ω.1.1, ω.2))
    let q₂ : Twin s t B → t → ℝ := fun ω => W₂ *ᵥ r₂ (seen A₂ (turn K ω, ω.2))
    have a1' : ∀ᵐ ω ∂(twin s t ρ), S₁ *ᵥ q₁ ω = r₁ (seen A₁ (ω.1.1, ω.2)) := by
      rw [hS₁]; exact mp1.quasiMeasurePreserving.ae a1
    have a2' : ∀ᵐ ω ∂(twin s t ρ), S₂ *ᵥ q₂ ω = r₂ (seen A₂ (turn K ω, ω.2)) := by
      rw [hS₂]; exact mp2.quasiMeasurePreserving.ae a2
    have mv : ∀ {ι τ : Type} [Fintype ι] [Fintype τ] (M : Matrix ι τ ℝ) (v : ι → ℝ) (x : τ → ℝ), v ⬝ᵥ (M *ᵥ x) = (Mᵀ *ᵥ v) ⬝ᵥ x :=
      fun M v x => by rw [dotProduct_mulVec, mulVec_transpose]
    have c1 : MemLp (fun ω => u ⬝ᵥ q₁ ω) 2 (twin s t ρ) := (dot_memLp l1 u).comp_measurePreserving mp1
    have c2 : MemLp (fun ω => w ⬝ᵥ q₂ ω) 2 (twin s t ρ) := (dot_memLp l2 w).comp_measurePreserving mp2
    have i1 : Integrable (fun ω => (u ⬝ᵥ q₁ ω) ^ 2) (twin s t ρ) := c1.integrable_sq
    have i2 : Integrable (fun ω => (w ⬝ᵥ q₂ ω) ^ 2) (twin s t ρ) := c2.integrable_sq
    have i3 : Integrable (fun ω => 2 * ((u ⬝ᵥ q₁ ω) * (w ⬝ᵥ q₂ ω))) (twin s t ρ) := (c1.integrable_mul c2).const_mul 2
    have i4 : Integrable (fun ω => (u ⬝ᵥ q₁ ω) ^ 2 + 2 * ((u ⬝ᵥ q₁ ω) * (w ⬝ᵥ q₂ ω))) (twin s t ρ) := i1.add i3
    have e : ∫ ω, (v ⬝ᵥ (M₁ *ᵥ r₁ (seen A₁ (ω.1.1, ω.2)) + M₂ *ᵥ r₂ (seen A₂ (turn K ω, ω.2)))) ^ 2 ∂(twin s t ρ) =
        ∫ ω, ((u ⬝ᵥ q₁ ω) ^ 2 + 2 * ((u ⬝ᵥ q₁ ω) * (w ⬝ᵥ q₂ ω)) + (w ⬝ᵥ q₂ ω) ^ 2) ∂(twin s t ρ) := by
      refine integral_congr_ae ?_
      filter_upwards [a1', a2'] with ω h1 h2
      rw [dotProduct_add, mv M₁, mv M₂, ← h1, ← h2, mv S₁, mv S₂, g1, g2, ← hu, ← hw]
      ring
    have s1 : ∫ ω, (u ⬝ᵥ q₁ ω) ^ 2 ∂(twin s t ρ) ≤ δ * len u := by
      exact (moved mp1 (dot_memLp l1 u)).le.trans (b1 u)
    have s2 : ∫ ω, (w ⬝ᵥ q₂ ω) ^ 2 ∂(twin s t ρ) ≤ δ * len w := by
      exact (moved mp2 (dot_memLp l2 w)).le.trans (b2 w)
    rw [e, integral_add i4 i2, integral_add i1 i3, integral_const_mul, hm u w]
    have fin : v ⬝ᵥ cov A₁ A₂ (S₁ * K * S₂) M₁ M₂ *ᵥ v = len u + 2 * (u ⬝ᵥ K *ᵥ w) + len w := by
      have f1 : v ⬝ᵥ (M₁ * A₁ * M₁ᵀ) *ᵥ v = len u := by
        rw [hu, ← g3]; unfold len
        rw [← mulVec_mulVec, ← mulVec_mulVec, mv M₁, ← mulVec_mulVec, mv S₁, g1]
      have f2 : v ⬝ᵥ (M₂ * A₂ * M₂ᵀ) *ᵥ v = len w := by
        rw [hw, ← g4]; unfold len
        rw [← mulVec_mulVec, ← mulVec_mulVec, mv M₂, ← mulVec_mulVec, mv S₂, g2]
      have f3 : v ⬝ᵥ (M₁ * (S₁ * K * S₂) * M₂ᵀ) *ᵥ v = u ⬝ᵥ K *ᵥ w := by
        rw [hu, hw]
        rw [← mulVec_mulVec, ← mulVec_mulVec, mv M₁, ← mulVec_mulVec, ← mulVec_mulVec, mv S₁, g1]
      have f4 : v ⬝ᵥ (M₂ * (S₁ * K * S₂)ᵀ * M₁ᵀ) *ᵥ v = u ⬝ᵥ K *ᵥ w := by
        rw [← f3, ← transpose_transpose (M₁ * (S₁ * K * S₂) * M₂ᵀ), mulVec_transpose, dotProduct_comm v (v ᵥ* _), ← dotProduct_mulVec]
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      unfold cov
      simp only [add_mulVec, dotProduct_add]
      rw [f1, f2, f3, f4]
      ring
    rw [fin]
    linarith

end MNL
