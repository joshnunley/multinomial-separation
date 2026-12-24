import Access.Limit
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! **Weak limits with bounded second moments.** A nonnegative moment can only drop in the limit,
and variables with bounded second moments have convergent means. -/

open MeasureTheory Filter Set TopologicalSpace
open scoped Topology ENNReal BoundedContinuousFunction

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {α : Type*} {g : Filter α}

/-- A bounded cut of a function. -/
def cut (f : X → ℝ) (hf : Continuous f) (M : ℝ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => max (-|M|) (min (f x) |M|))
    (continuous_const.max (hf.min continuous_const)) |M| fun x => by
      rw [Real.norm_eq_abs]
      exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith [abs_nonneg M]) (min_le_right _ _)⟩

theorem cut_apply (f : X → ℝ) (hf : Continuous f) (M : ℝ) (x : X) : cut f hf M x = max (-|M|) (min (f x) |M|) := rfl

theorem cut_err (f : X → ℝ) (hf : Continuous f) {M : ℝ} (M0 : 0 < M) (x : X) : |f x - cut f hf M x| ≤ f x ^ 2 / M := by
  rw [cut_apply, abs_of_pos M0, le_div_iff₀ M0]
  rcases le_total (f x) M with h1 | h1
  · rcases le_total (-M) (f x) with h2 | h2
    · rw [min_eq_left h1, max_eq_right h2, sub_self, abs_zero, zero_mul]; positivity
    · rw [min_eq_left h1, max_eq_left h2, abs_of_nonpos (by linarith)]
      nlinarith
  · rw [min_eq_right h1, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
    nlinarith

theorem cut_le (f : X → ℝ) (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) (M : ℝ) (x : X) : cut f hf M x ≤ f x := by
  rw [cut_apply]
  exact max_le (by linarith [h0 x, abs_nonneg M]) (min_le_left _ _)

variable [g.NeBot] {π : α → ProbabilityMeasure X} {ν : ProbabilityMeasure X} (h : Tendsto π g (𝓝 ν))
include h

theorem cut_tendsto (f : X → ℝ) (hf : Continuous f) (M : ℝ) :
    Tendsto (fun a => ∫ x, cut f hf M x ∂(π a : Measure X)) g (𝓝 (∫ x, cut f hf M x ∂(ν : Measure X))) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h _

/-- A nonnegative moment can only drop in a weak limit. -/
theorem moment_drop {f : X → ℝ} (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) {c : α → ℝ} {c₀ : ℝ}
    (hi : ∀ a, Integrable f (π a : Measure X)) (hc : ∀ᶠ a in g, ∫ x, f x ∂(π a : Measure X) ≤ c a)
    (hlim : Tendsto c g (𝓝 c₀)) : Integrable f (ν : Measure X) ∧ ∫ x, f x ∂(ν : Measure X) ≤ c₀ := by
  have b : ∀ M : ℝ, ∫ x, cut f hf M x ∂(ν : Measure X) ≤ c₀ := fun M => by
    refine le_of_tendsto_of_tendsto (cut_tendsto h f hf M) hlim ?_
    filter_upwards [hc] with a ha
    exact (integral_mono ((cut f hf M).integrable _) (hi a) (cut_le f hf h0 M)).trans ha
  have n0 : ∀ M x, 0 ≤ cut f hf M x := fun M x => by
    rw [cut_apply]
    exact le_max_of_le_right (le_min (h0 x) (abs_nonneg M))
  have key : ∫⁻ x, ENNReal.ofReal (f x) ∂(ν : Measure X) ≤ ENNReal.ofReal c₀ := by
    have e : ∀ x, ENNReal.ofReal (f x) = ⨆ n : ℕ, ENNReal.ofReal (cut f hf n x) := fun x => by
      refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (cut_le f hf h0 n x))
      obtain ⟨n, hn⟩ := exists_nat_ge (f x)
      refine le_iSup_of_le n (ENNReal.ofReal_le_ofReal ?_)
      rw [cut_apply, abs_of_nonneg (Nat.cast_nonneg n), min_eq_left hn]
      exact le_max_right _ _
    simp only [e]
    rw [lintegral_iSup (fun n => (cut f hf n).continuous.measurable.ennreal_ofReal)]
    · refine iSup_le fun n => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal ((cut f hf n).integrable _) (Eventually.of_forall (n0 n))]
      exact ENNReal.ofReal_le_ofReal (b n)
    · intro n k hnk x
      refine ENNReal.ofReal_le_ofReal ?_
      have : (n : ℝ) ≤ k := by exact_mod_cast hnk
      rw [cut_apply, cut_apply, abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (Nat.cast_nonneg k)]
      have p := h0 x
      have p1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [max_eq_right (by linarith [le_min p p1]), max_eq_right (by linarith [le_min p (p1.trans this)])]
      exact min_le_min_left _ this
  have i : Integrable f (ν : Measure X) :=
    ⟨hf.measurable.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)]
      exact key.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨i, ?_⟩
  have c0 : 0 ≤ c₀ := (integral_nonneg (n0 0)).trans (b 0)
  rw [← ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall h0)] at key
  exact (ENNReal.ofReal_le_ofReal_iff c0).1 key

/-- Variables with bounded second moments have convergent means. -/
theorem mean_tendsto {f : X → ℝ} (hf : Continuous f) {C : ℝ} (hi : ∀ a, Integrable (fun x => f x ^ 2) (π a : Measure X))
    (hC : ∀ᶠ a in g, ∫ x, f x ^ 2 ∂(π a : Measure X) ≤ C) :
    Integrable f (ν : Measure X) ∧
      Tendsto (fun a => ∫ x, f x ∂(π a : Measure X)) g (𝓝 (∫ x, f x ∂(ν : Measure X))) := by
  obtain ⟨i2, m2⟩ := moment_drop h (hf.pow 2) (fun x => sq_nonneg _) hi hC tendsto_const_nhds
  have C0 : 0 ≤ C := (integral_nonneg fun x => sq_nonneg (f x)).trans m2
  have lin : ∀ P : ProbabilityMeasure X, Integrable (fun x => f x ^ 2) (P : Measure X) → Integrable f (P : Measure X) :=
    fun P hP => ((memLp_two_iff_integrable_sq hf.measurable.aestronglyMeasurable).2 hP).integrable one_le_two
  have near : ∀ P : ProbabilityMeasure X, Integrable (fun x => f x ^ 2) (P : Measure X) → ∫ x, f x ^ 2 ∂(P : Measure X) ≤ C →
      ∀ M : ℝ, 0 < M → |∫ x, f x ∂(P : Measure X) - ∫ x, cut f hf M x ∂(P : Measure X)| ≤ C / M := fun P hP hm M M0 => by
    rw [← integral_sub (lin P hP) ((cut f hf M).integrable _)]
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono ((lin P hP).sub ((cut f hf M).integrable _)).abs (hP.div_const M) (cut_err f hf M0)).trans ?_
    rw [integral_div]
    exact div_le_div_of_nonneg_right hm M0.le
  refine ⟨lin ν i2, Metric.tendsto_nhds.2 fun ε ε0 => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 4 * (C + 1) / ε := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  have small : C / M ≤ ε / 4 := by
    rw [hM, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  filter_upwards [hC, Metric.tendsto_nhds.1 (cut_tendsto h f hf M) (ε / 4) (by positivity)] with a h1 h2
  rw [Real.dist_eq] at h2 ⊢
  have n1 := abs_le.1 (near (π a) (hi a) h1 M M0)
  have n2 := abs_le.1 (near ν i2 m2 M M0)
  have n3 := abs_lt.1 h2
  exact abs_lt.2 ⟨by linarith, by linarith⟩

omit h in
/-- Laws with a bounded moment have a weak limit along a subsequence. -/
theorem weak_limit {X : Type*} [TopologicalSpace X] [MetrizableSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {π : ℕ → ProbabilityMeasure X} {f : X → ℝ} (h0 : ∀ x, 0 ≤ f x) (hK : ∀ c : ℝ, IsCompact {x | f x ≤ c})
    {C : ℝ} (hi : ∀ a, Integrable f (π a : Measure X)) (hC : ∀ a, ∫ x, f x ∂(π a : Measure X) ≤ C) :
    ∃ ν : ProbabilityMeasure X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (π ∘ φ) atTop (𝓝 ν) := by
  have ht : IsTightMeasureSet {((μ : ProbabilityMeasure X) : Measure X) | μ ∈ Set.range π} := by
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε => ?_
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
    have hε' : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (|C| + 1) / ε.toReal := ⟨_, rfl⟩
    have b0 : 0 < b := by rw [hb]; positivity
    refine ⟨{x | f x ≤ b}, hK b, ?_⟩
    rintro _ ⟨μ, ⟨k, rfl⟩, rfl⟩
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := (π k : Measure X)) (Eventually.of_forall h0) (hi k) b
    have h2 : (π k : Measure X).real {x | b ≤ f x} ≤ ε.toReal := by
      have h3 : b * (π k : Measure X).real {x | b ≤ f x} ≤ b * ε.toReal := by
        refine h1.trans ((hC k).trans ?_)
        rw [hb, div_mul_cancel₀ _ hε'.ne']
        linarith [le_abs_self C]
      exact le_of_mul_le_mul_left h3 b0
    have h4 : {x | f x ≤ b}ᶜ ⊆ {x | b ≤ f x} := fun x hx => by
      have hx : ¬f x ≤ b := hx
      exact (not_le.1 hx).le
    refine (measure_mono h4).trans ?_
    rw [← ENNReal.ofReal_toReal hεt, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal h2
  have hc := isCompact_closure_of_isTightMeasureSet ht
  obtain ⟨ν, -, φ, hφ, h⟩ := hc.tendsto_subseq fun n => subset_closure (mem_range_self n)
  exact ⟨ν, φ, hφ, h⟩

/-- The law of a random variable. -/
def lawOf {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → X}
    (hf : Measurable f) : ProbabilityMeasure X := ⟨P.map f, Measure.isProbabilityMeasure_map hf.aemeasurable⟩

omit h in
/-- A small change of one coordinate does not change a weak limit. -/
theorem slutsky {B E : Type*} [TopologicalSpace B] [MetrizableSpace B] [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω : ℕ → Type*} [∀ a, MeasurableSpace (Ω a)] {P : ∀ a, Measure (Ω a)} [∀ a, IsProbabilityMeasure (P a)]
    {b : ∀ a, Ω a → B} {Y Y' : ∀ a, Ω a → E} (mb : ∀ a, Measurable (b a)) (mY : ∀ a, Measurable (Y a)) (mY' : ∀ a, Measurable (Y' a))
    {ν : ProbabilityMeasure (B × E)} (h : Tendsto (fun a => lawOf (P a) ((mb a).prodMk (mY a))) atTop (𝓝 ν))
    (hi : ∀ a, Integrable (fun ω => ‖Y' a ω - Y a ω‖) (P a)) (h0 : Tendsto (fun a => ∫ ω, ‖Y' a ω - Y a ω‖ ∂(P a)) atTop (𝓝 0)) :
    Tendsto (fun a => lawOf (P a) ((mb a).prodMk (mY' a))) atTop (𝓝 ν) := by
  let := TopologicalSpace.metrizableSpaceMetric B
  refine tendsto_iff_forall_lipschitz_integral_tendsto.2 fun f ⟨C, hC⟩ ⟨L, hL⟩ => ?_
  have key := tendsto_iff_forall_lipschitz_integral_tendsto.1 h f ⟨C, hC⟩ ⟨L, hL⟩
  have bd : ∀ x, ‖f x‖ ≤ C + ‖f (b 0 (nonempty_of_isProbabilityMeasure (P 0)).some, 0)‖ := fun x => by
    have := hC x (b 0 (nonempty_of_isProbabilityMeasure (P 0)).some, 0)
    rw [dist_eq_norm] at this
    linarith [norm_le_norm_add_norm_sub' (f x) (f (b 0 (nonempty_of_isProbabilityMeasure (P 0)).some, 0))]
  have e : ∀ a, ∀ {Z : Ω a → E} (mZ : Measurable Z), ∫ x, f x ∂(lawOf (P a) ((mb a).prodMk mZ) : Measure (B × E)) = ∫ ω, f (b a ω, Z ω) ∂(P a) :=
    fun a Z mZ => integral_map ((mb a).prodMk mZ).aemeasurable hL.continuous.aestronglyMeasurable
  have i : ∀ a {Z : Ω a → E} (_ : Measurable Z), Integrable (fun ω => f (b a ω, Z ω)) (P a) := fun a Z mZ =>
    (integrable_const _).mono' (hL.continuous.measurable.comp ((mb a).prodMk mZ)).aestronglyMeasurable (Eventually.of_forall fun ω => bd _)
  have key' : Tendsto (fun a => ∫ ω, f (b a ω, Y a ω) ∂(P a)) atTop (𝓝 (∫ x, f x ∂(ν : Measure (B × E)))) :=
    key.congr fun a => e a (mY a)
  refine Tendsto.congr (fun a => (e a (mY' a)).symm) ?_
  have b1 : ∀ a, ‖∫ ω, f (b a ω, Y' a ω) ∂(P a) - ∫ ω, f (b a ω, Y a ω) ∂(P a)‖ ≤ L * ∫ ω, ‖Y' a ω - Y a ω‖ ∂(P a) := fun a => by
    rw [← integral_sub (i a (mY' a)) (i a (mY a)), ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hi a).const_mul _) (Eventually.of_forall fun ω => ?_)
    have := hL.dist_le_mul (b a ω, Y' a ω) (b a ω, Y a ω)
    rwa [dist_eq_norm, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm] at this
  have lim : Tendsto (fun a => ∫ ω, f (b a ω, Y' a ω) ∂(P a) - ∫ ω, f (b a ω, Y a ω) ∂(P a)) atTop (𝓝 0) :=
    squeeze_zero_norm b1 (by simpa using h0.const_mul (L : ℝ))
  simpa using key'.add lim

end MNL
