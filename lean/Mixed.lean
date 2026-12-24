import Whiten
import Compact
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! **Correlated normal pairs.** A contraction `K` gives a pair of standard normal vectors with cross
covariance `K`. Mixed second moments of square integrable functions of the two vectors depend
continuously on `K`. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder BoundedContinuousFunction

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {s t B : Type} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]

section
open scoped Matrix.Norms.L2Operator

theorem root_cont : ContinuousOn (root (s := s)) {A | A.PosSemidef} :=
  (CFC.continuousOn_sqrt (A := Matrix s s ℝ)).mono fun _ hA => nonneg_iff_posSemidef.mpr hA

end

/-- Two normal vectors and a row. -/
abbrev Twin (s t B : Type) := ((s → ℝ) × (t → ℝ)) × B

/-- The second vector of the pair. -/
def turn (K : Matrix s t ℝ) (ω : Twin s t B) : t → ℝ := Kᵀ *ᵥ ω.1.1 + root (1 - Kᵀ * K) *ᵥ ω.1.2

variable [MeasurableSpace B]

/-- The law of two independent normal vectors and a row. -/
def twin (s t : Type) [Fintype s] [Fintype t] (ρ : Measure B) : Measure (Twin s t B) := ((gv s).prod (gv t)).prod ρ

instance (ρ : Measure B) [IsProbabilityMeasure ρ] : IsProbabilityMeasure (twin s t ρ) := by unfold twin; infer_instance

/-- The law of a sum of independent linear images. -/
theorem sum_law {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ s ℝ) (M' : Matrix κ t ℝ) {A : Matrix κ κ ℝ} (hA : A.PosSemidef)
    (h : M * Mᵀ + M' * M'ᵀ = A) : ((gv s).prod (gv t)).map (fun z => M *ᵥ z.1 + M' *ᵥ z.2) = gauss A := by
  have mp := measurePreserving_sumPiEquivProdPi (X := fun _ : s ⊕ t => ℝ) fun _ => gaussianReal 0 1
  have e : (fun z : (s → ℝ) × (t → ℝ) => M *ᵥ z.1 + M' *ᵥ z.2) ∘ (MeasurableEquiv.sumPiEquivProdPi fun _ : s ⊕ t => ℝ) =
      fun z => (Matrix.of fun i => Sum.elim (M i) (M' i)) *ᵥ z := by
    funext z i
    simp [mulVec, dotProduct, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]
  have ms : Measurable fun z : (s → ℝ) × (t → ℝ) => M *ᵥ z.1 + M' *ᵥ z.2 :=
    (((mulVec_cont M).comp continuous_fst).add ((mulVec_cont M').comp continuous_snd)).measurable
  have h1 : ((gv s).prod (gv t)) = (gv (s ⊕ t)).map (MeasurableEquiv.sumPiEquivProdPi fun _ : s ⊕ t => ℝ) := mp.map_eq.symm
  rw [h1, Measure.map_map ms (MeasurableEquiv.measurable _), e]
  refine image_normal hA _ ?_
  rw [← h]
  ext i j
  simp [Matrix.mul_apply]

theorem turn_meas (K : Matrix s t ℝ) : Measurable (turn (B := B) K) :=
  ((mulVec_cont _).measurable.comp (measurable_fst.comp measurable_fst)).add
    ((mulVec_cont _).measurable.comp (measurable_snd.comp measurable_fst))

theorem normal_one : gauss (1 : Matrix s s ℝ) = gv s := by
  unfold gauss root
  rw [CFC.sqrt_one]
  simp

variable {ρ : Measure B} [IsProbabilityMeasure ρ]

theorem fst_law : MeasurePreserving (fun ω : Twin s t B => (ω.1.1, ω.2)) (twin s t ρ) (base s ρ) :=
  (measurePreserving_fst (μ := gv s) (ν := gv t)).prod (MeasurePreserving.id ρ)

theorem snd_law {K : Matrix s t ℝ} (hK : K ∈ contractions s t) :
    MeasurePreserving (fun ω : Twin s t B => (turn K ω, ω.2)) (twin s t ρ) (base t ρ) := by
  have h : MeasurePreserving (fun z : (s → ℝ) × (t → ℝ) => Kᵀ *ᵥ z.1 + root (1 - Kᵀ * K) *ᵥ z.2) ((gv s).prod (gv t)) (gv t) := by
    refine ⟨(((mulVec_cont _).comp continuous_fst).add ((mulVec_cont _).comp continuous_snd)).measurable, ?_⟩
    have p1 : (1 : Matrix t t ℝ).PosSemidef := PosSemidef.one
    have e : Kᵀ * Kᵀᵀ + root (1 - Kᵀ * K) * (root (1 - Kᵀ * K))ᵀ = 1 := by
      rw [root_gram (room hK), transpose_transpose, add_sub_cancel]
    exact (sum_law Kᵀ (root (1 - Kᵀ * K)) p1 e).trans normal_one
  have h' : MeasurePreserving (Prod.map (fun z : (s → ℝ) × (t → ℝ) => Kᵀ *ᵥ z.1 + root (1 - Kᵀ * K) *ᵥ z.2) (id : B → B))
      (((gv s).prod (gv t)).prod ρ) ((gv t).prod ρ) := h.prod (MeasurePreserving.id ρ)
  exact h'

theorem turn_cont [TopologicalSpace B] (ω : Twin s t B) : ContinuousOn (fun K : Matrix s t ℝ => turn K ω) (contractions s t) := by
  have h1 : ContinuousOn (fun K : Matrix s t ℝ => root (1 - Kᵀ * K)) (contractions s t) :=
    root_cont.comp (continuous_const.sub (continuous_id.matrix_transpose.matrix_mul continuous_id)).continuousOn
      fun K hK => room hK
  have h2 : ContinuousOn (fun K : Matrix s t ℝ => Kᵀ *ᵥ ω.1.1) (contractions s t) :=
    (continuous_id.matrix_transpose.matrix_mulVec continuous_const).continuousOn
  refine h2.add ?_
  exact (Continuous.matrix_mulVec continuous_id continuous_const : Continuous fun M : Matrix t t ℝ => M *ᵥ ω.1.2).comp_continuousOn h1

variable [TopologicalSpace B] [PolishSpace B] [BorelSpace B]

/-- Mixed second moments are continuous in the cross covariance. -/
theorem mixed_cont {f : (s → ℝ) × B → ℝ} {h : (t → ℝ) × B → ℝ} (hf : MemLp f 2 (base s ρ)) (hh : MemLp h 2 (base t ρ)) :
    ContinuousOn (fun K : Matrix s t ℝ => ∫ ω, f (ω.1.1, ω.2) * h (turn K ω, ω.2) ∂(twin s t ρ)) (contractions s t) := by
  refine continuousOn_of_uniform_approx_of_continuousOn fun u hu => ?_
  obtain ⟨ε, ε0, hε⟩ := Metric.mem_uniformity_dist.1 hu
  have f2 : MemLp (fun ω : Twin s t B => f (ω.1.1, ω.2)) 2 (twin s t ρ) := hf.comp_measurePreserving fst_law
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ∫ ω, f (ω.1.1, ω.2) ^ 2 ∂(twin s t ρ) := ⟨_, rfl⟩
  have a0 : 0 ≤ a := ha ▸ integral_nonneg fun _ => sq_nonneg _
  have h' : MemLp h (ENNReal.ofReal 2) (base t ρ) := by simpa using hh
  obtain ⟨g, hg, g2⟩ := h'.exists_boundedContinuous_integral_rpow_sub_le two_pos (ε := ε ^ 2 / (4 * (a + 1))) (by positivity)
  have g2 : MemLp g 2 (base t ρ) := by simpa using g2
  refine ⟨fun K => ∫ ω, f (ω.1.1, ω.2) * g (turn K ω, ω.2) ∂(twin s t ρ), ?_, fun K hK => hε ?_⟩
  · refine continuousOn_of_dominated (bound := fun ω => ‖f (ω.1.1, ω.2)‖ * ‖g‖) (fun K _ => ?_) (fun K _ => ?_) ?_ ?_
    · exact f2.1.mul (g.continuous.measurable.comp ((turn_meas K).prodMk measurable_snd)).aestronglyMeasurable
    · refine Eventually.of_forall fun ω => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (norm_nonneg _)
    · exact (f2.integrable one_le_two).norm.mul_const _
    · refine Eventually.of_forall fun ω => ?_
      exact continuousOn_const.mul (g.continuous.comp_continuousOn ((turn_cont ω).prodMk continuousOn_const))
  · have mp := snd_law (ρ := ρ) hK
    have h2 : MemLp (fun ω : Twin s t B => h (turn K ω, ω.2)) 2 (twin s t ρ) := hh.comp_measurePreserving mp
    have k2 : MemLp (fun ω : Twin s t B => g (turn K ω, ω.2)) 2 (twin s t ρ) := g2.comp_measurePreserving mp
    have i1 : Integrable (fun ω : Twin s t B => f (ω.1.1, ω.2) * h (turn K ω, ω.2)) (twin s t ρ) := f2.integrable_mul h2
    have i2 : Integrable (fun ω : Twin s t B => f (ω.1.1, ω.2) * g (turn K ω, ω.2)) (twin s t ρ) := f2.integrable_mul k2
    rw [Real.dist_eq, ← integral_sub i1 i2]
    refine abs_lt_of_sq_lt_sq ?_ ε0.le
    have cs := int_mul_sq_le f2 (h2.sub k2)
    have e : ∫ ω, ((fun ω : Twin s t B => h (turn K ω, ω.2)) - fun ω => g (turn K ω, ω.2)) ω ^ 2 ∂(twin s t ρ) ≤ ε ^ 2 / (4 * (a + 1)) := by
      refine le_trans (le_of_eq ?_) hg
      rw [← mp.map_eq, integral_map mp.measurable.aemeasurable]
      · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp
      · rw [mp.map_eq]
        exact ((hh.sub g2).1.norm.aemeasurable.pow_const _).aestronglyMeasurable
    rw [← ha] at cs
    have e2 : ∀ ω : Twin s t B, f (ω.1.1, ω.2) * h (turn K ω, ω.2) - f (ω.1.1, ω.2) * g (turn K ω, ω.2) =
        f (ω.1.1, ω.2) * ((fun ω : Twin s t B => h (turn K ω, ω.2)) - fun ω => g (turn K ω, ω.2)) ω := fun ω => by
      simp only [Pi.sub_apply]; ring
    simp only [e2]
    refine lt_of_le_of_lt (cs.trans (mul_le_mul_of_nonneg_left e a0)) ?_
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg ε, pow_pos ε0 2, mul_nonneg a0 (sq_nonneg ε)]

end MNL
