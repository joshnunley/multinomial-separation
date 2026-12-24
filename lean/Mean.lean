import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! **Removing extra randomness.** The conditional mean of a square integrable vector stays in closed
convex sets, does not increase convex functions, and splits every second moment. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology ENNReal

noncomputable section
namespace MNL

variable {κ : Type*} [Fintype κ] {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

theorem dot_abs_le (v y : κ → ℝ) : |v ⬝ᵥ y| ≤ (∑ i, |v i|) * ‖y‖ := by
  unfold dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm y i) (abs_nonneg _)

theorem dot_sq_le (v y : κ → ℝ) : (v ⬝ᵥ y) ^ 2 ≤ (∑ i, |v i|) ^ 2 * ‖y‖ ^ 2 := by
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (dot_abs_le v y) 2

theorem dot_memLp {μ : Measure Ω} {R : Ω → κ → ℝ} (h : MemLp R 2 μ) (v : κ → ℝ) : MemLp (fun ω => v ⬝ᵥ R ω) 2 μ := by
  refine (h.norm.const_mul (∑ i, |v i|)).mono ?_ (Eventually.of_forall fun ω => ?_)
  · have : Continuous fun y : κ → ℝ => v ⬝ᵥ y := by unfold dotProduct; fun_prop
    exact this.comp_aestronglyMeasurable h.1
  · rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (norm_nonneg _))]
    exact dot_abs_le v _

theorem average {P : Measure Ω} [IsProbabilityMeasure P] {x : Ω → X} (mx : Measurable x) {R : Ω → κ → ℝ}
    (mR : Measurable R) (h2 : MemLp R 2 P) :
    ∃ r : X → κ → ℝ, Measurable r ∧ MemLp r 2 (P.map x) ∧
      (∀ C : X → Set (κ → ℝ), MeasurableSet {p : X × (κ → ℝ) | p.2 ∈ C p.1} → (∀ a, Convex ℝ (C a)) → (∀ a, IsClosed (C a)) → (∀ᵐ ω ∂P, R ω ∈ C (x ω)) →
        ∀ᵐ a ∂(P.map x), r a ∈ C a) ∧
      (∀ φ : X → (κ → ℝ) → ℝ, Measurable (Function.uncurry φ) → (∀ a, ConvexOn ℝ univ (φ a)) → (∀ a, Continuous (φ a)) →
        Integrable (fun ω => φ (x ω) (R ω)) P → Integrable (fun a => φ a (r a)) (P.map x) →
        ∫ a, φ a (r a) ∂(P.map x) ≤ ∫ ω, φ (x ω) (R ω) ∂P) ∧
      ∀ v : κ → ℝ, ∫ ω, (v ⬝ᵥ R ω) ^ 2 ∂P = ∫ a, (v ⬝ᵥ r a) ^ 2 ∂(P.map x) + ∫ ω, (v ⬝ᵥ (R ω - r (x ω))) ^ 2 ∂P := by
  have : IsProbabilityMeasure (P.map x) := Measure.isProbabilityMeasure_map mx.aemeasurable
  let K := condDistrib R x P
  have hK : (P.map x) ⊗ₘ K = P.map fun ω => (x ω, R ω) := compProd_map_condDistrib mR.aemeasurable
  have mxR : Measurable fun ω => (x ω, R ω) := mx.prodMk mR
  let r : X → κ → ℝ := fun a => ∫ y, y ∂(K a)
  have mr : Measurable r := (measurable_snd.stronglyMeasurable (β := κ → ℝ) (α := X × (κ → ℝ))).integral_kernel_prod_right'.measurable
  have trans : ∀ {f : X × (κ → ℝ) → ℝ}, Measurable f → (Integrable (fun ω => f (x ω, R ω)) P ↔ Integrable f ((P.map x) ⊗ₘ K)) :=
    fun {f} mf => by rw [hK, integrable_map_measure mf.aestronglyMeasurable mxR.aemeasurable]; rfl
  have eq : ∀ {f : X × (κ → ℝ) → ℝ}, Measurable f → Integrable (fun ω => f (x ω, R ω)) P →
      ∫ ω, f (x ω, R ω) ∂P = ∫ a, ∫ y, f (a, y) ∂(K a) ∂(P.map x) := fun {f} mf hf => by
    rw [← Measure.integral_compProd ((trans mf).1 hf), hK, integral_map mxR.aemeasurable mf.aestronglyMeasurable]
  have aei : ∀ {f : X × (κ → ℝ) → ℝ}, Measurable f → Integrable (fun ω => f (x ω, R ω)) P →
      ∀ᵐ a ∂(P.map x), Integrable (fun y => f (a, y)) (K a) := fun {f} mf hf =>
    ((Measure.integrable_compProd_iff mf.aestronglyMeasurable).1 ((trans mf).1 hf)).1
  have outer : ∀ {f : X × (κ → ℝ) → ℝ}, Measurable f → Integrable (fun ω => f (x ω, R ω)) P →
      Integrable (fun a => ∫ y, f (a, y) ∂(K a)) (P.map x) := fun {f} mf hf => by
    refine ((Measure.integrable_compProd_iff mf.aestronglyMeasurable).1 ((trans mf).1 hf)).2.mono'
      mf.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable (Eventually.of_forall fun a => ?_)
    exact norm_integral_le_integral_norm _
  have n2 : Integrable (fun ω => ‖R ω‖ ^ 2) P := h2.integrable_norm_pow two_ne_zero
  have mn2 : Measurable fun p : X × (κ → ℝ) => ‖p.2‖ ^ 2 := by fun_prop
  have k2 := aei mn2 n2
  have k1 : ∀ᵐ a ∂(P.map x), MemLp (fun y : κ → ℝ => y) 2 (K a) := by
    filter_upwards [k2] with a ha
    exact (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).2 ha
  have ki : ∀ᵐ a ∂(P.map x), Integrable (fun y : κ → ℝ => y) (K a) := by
    filter_upwards [k1] with a ha
    exact ha.integrable one_le_two
  have r2 : MemLp r 2 (P.map x) := by
    refine (memLp_two_iff_integrable_sq_norm mr.aestronglyMeasurable).2 ?_
    have dom : Integrable (fun a => ∫ y, ‖y‖ ^ 2 ∂(K a)) (P.map x) := outer mn2 n2
    refine dom.mono' (by fun_prop) ?_
    filter_upwards [k2, ki] with a h1 h3
    rw [Real.norm_of_nonneg (by positivity)]
    have cv : ConvexOn ℝ univ fun y : κ → ℝ => ‖y‖ ^ 2 := (convexOn_norm convex_univ).pow (fun _ _ => norm_nonneg _) 2
    exact cv.map_integral_le (by fun_prop) isClosed_univ (Eventually.of_forall fun _ => mem_univ _) h3 h1
  refine ⟨r, mr, r2, fun C mC cC kC hC => ?_, fun φ mφ cφ kφ h1 h3 => ?_, fun v => ?_⟩
  · have h1 : ∀ᵐ p ∂((P.map x) ⊗ₘ K), p.2 ∈ C p.1 := by
      rw [hK]
      exact (ae_map_iff mxR.aemeasurable mC).2 hC
    filter_upwards [Measure.ae_ae_of_ae_compProd h1, ki] with a h3 h4
    exact (cC a).integral_mem (kC a) h3 h4
  · refine le_trans ?_ (eq (f := Function.uncurry φ) mφ h1).ge
    refine integral_mono_ae h3 (outer mφ h1) ?_
    filter_upwards [aei mφ h1, ki] with a h4 h5
    exact (cφ a).map_integral_le (kφ a).continuousOn isClosed_univ (Eventually.of_forall fun _ => mem_univ _) h5 h4
  · have cv : Continuous fun y : κ → ℝ => v ⬝ᵥ y := by unfold dotProduct; fun_prop
    have m1 : Measurable fun p : X × (κ → ℝ) => (v ⬝ᵥ p.2) ^ 2 := (cv.measurable.comp measurable_snd).pow_const 2
    have m2 : Measurable fun p : X × (κ → ℝ) => (v ⬝ᵥ (p.2 - r p.1)) ^ 2 :=
      (cv.measurable.comp (measurable_snd.sub (mr.comp measurable_fst))).pow_const 2
    have rx : MemLp (fun ω => r (x ω)) 2 P := r2.comp_measurePreserving ⟨mx, rfl⟩
    have j1 : Integrable (fun ω => (v ⬝ᵥ R ω) ^ 2) P := (dot_memLp h2 v).integrable_sq
    have j2 : Integrable (fun ω => (v ⬝ᵥ (R ω - r (x ω))) ^ 2) P := (dot_memLp (h2.sub rx) v).integrable_sq
    have j3 : Integrable (fun a => (v ⬝ᵥ r a) ^ 2) (P.map x) := (dot_memLp r2 v).integrable_sq
    rw [eq (f := fun p => (v ⬝ᵥ p.2) ^ 2) m1 j1, eq (f := fun p => (v ⬝ᵥ (p.2 - r p.1)) ^ 2) m2 j2,
      ← integral_add j3 (outer (f := fun p => (v ⬝ᵥ (p.2 - r p.1)) ^ 2) m2 j2)]
    refine integral_congr_ae ?_
    filter_upwards [k1, ki] with a h3 h4
    have h5 : Integrable (fun y : κ → ℝ => v ⬝ᵥ y) (K a) := (dot_memLp h3 v).integrable one_le_two
    have h6 : ∫ y, v ⬝ᵥ y ∂(K a) = v ⬝ᵥ r a := by
      unfold dotProduct
      rw [integral_finsetSum _ fun i _ => ((integrable_pi_iff.1 h4) i).const_mul (v i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, ← eval_integral (integrable_pi_iff.1 h4)]
    have h7 : MemLp (fun y : κ → ℝ => y - r a) 2 (K a) := h3.sub (memLp_const _)
    have h8 := (dot_memLp h7 v).integrable_sq
    have h9 : Integrable (fun y : κ → ℝ => 2 * (v ⬝ᵥ r a) * (v ⬝ᵥ y - v ⬝ᵥ r a)) (K a) :=
      (h5.sub (integrable_const _)).const_mul _
    have e : ∀ y : κ → ℝ, (v ⬝ᵥ y) ^ 2 = (v ⬝ᵥ r a) ^ 2 + 2 * (v ⬝ᵥ r a) * (v ⬝ᵥ y - v ⬝ᵥ r a) + (v ⬝ᵥ (y - r a)) ^ 2 :=
      fun y => by rw [dotProduct_sub]; ring
    have h10 : ∫ y, 2 * (v ⬝ᵥ r a) * (v ⬝ᵥ y - v ⬝ᵥ r a) ∂(K a) = 0 := by
      rw [integral_const_mul, integral_sub h5 (integrable_const _), h6, integral_const, probReal_univ, one_smul,
        sub_self, mul_zero]
    have h11 : Integrable (fun y : κ → ℝ => (v ⬝ᵥ r a) ^ 2 + 2 * (v ⬝ᵥ r a) * (v ⬝ᵥ y - v ⬝ᵥ r a)) (K a) :=
      (integrable_const _).add h9
    calc ∫ y, (v ⬝ᵥ y) ^ 2 ∂(K a) = ∫ y, ((v ⬝ᵥ r a) ^ 2 + 2 * (v ⬝ᵥ r a) * (v ⬝ᵥ y - v ⬝ᵥ r a) + (v ⬝ᵥ (y - r a)) ^ 2) ∂(K a) :=
          integral_congr_ae (Eventually.of_forall e)
      _ = _ := by
          rw [integral_add h11 h8, integral_add (integrable_const _) h9, h10, integral_const,
            probReal_univ, one_smul, add_zero]

end MNL
