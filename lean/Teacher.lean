import Mistake
import Soft

/-! **Symmetric multinomial teachers**, and labels that are independent of the features. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {o : Option η} {B : Matrix κ η ℝ} {μ : ℝ}

theorem map_density {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] (P : Measure Ω) {F : Ω → X} (mF : Measurable F) {W : X → ℝ≥0∞} (mW : Measurable W) :
    (P.withDensity fun ω => W (F ω)).map F = (P.map F).withDensity W := by
  refine Measure.ext fun S mS => ?_
  rw [Measure.map_apply mF mS, withDensity_apply _ (mF mS), withDensity_apply _ mS, setLIntegral_map mS mW mF]

/-- Symmetric classes stay symmetric when the law is reweighted by a bounded positive function of the paid marks and the label that does not
change under permutations of the classes. -/
theorem Exchangeable.reweigh (h : Exchangeable ρ o B) {W : (κ → ℝ) × κ → ℝ≥0∞} (mW : Measurable W) (pos : ∀ x, W x ≠ 0) {C : ℝ≥0∞} (hC : C ≠ ⊤) (bd : ∀ x, W x ≤ C)
    (inv : ∀ (σ : Equiv.Perm κ) y l, W (y ∘ σ, σ.symm l) = W (y, l)) : Exchangeable (ρ.withDensity fun b => W (B *ᵥ b.1, b.2)) o B := by
  have mF : Measurable fun b : Row η κ => (B *ᵥ b.1, b.2) := ((mulVec_cont _).measurable.comp measurable_fst).prodMk measurable_snd
  have mw : Measurable fun b : Row η κ => W (B *ᵥ b.1, b.2) := mW.comp mF
  have ac := withDensity_absolutelyContinuous ρ fun b : Row η κ => W (B *ᵥ b.1, b.2)
  have ac' : ρ ≪ ρ.withDensity fun b => W (B *ᵥ b.1, b.2) := withDensity_absolutelyContinuous' mw.aemeasurable (Eventually.of_forall fun b => pos _)
  have le : (ρ.withDensity fun b => W (B *ᵥ b.1, b.2)) ≤ C • ρ := by
    rw [← withDensity_const]
    exact withDensity_mono (Eventually.of_forall fun b => bd _)
  exact {
    two := (h.two.smul_measure hC).mono_measure le
    free := fun i hi => ac.ae_le (h.free i hi)
    frame := h.frame
    span := h.span
    perm := fun σ => by
      have mσ : Measurable fun b : Row η κ => ((B *ᵥ b.1) ∘ σ, σ.symm b.2) :=
        (measurable_pi_iff.2 fun i => (measurable_pi_apply (σ i)).comp (measurable_fst.comp mF)).prodMk ((measurable_of_finite _).comp measurable_snd)
      have e : (fun b : Row η κ => W (B *ᵥ b.1, b.2)) = fun b => W ((B *ᵥ b.1) ∘ σ, σ.symm b.2) := funext fun b => (inv σ _ _).symm
      conv_lhs => rw [e]
      rw [map_density ρ mσ mW, map_density ρ mF mW, h.perm σ]
    overlap := fun j S hS h0 => ac (h.overlap j S hS (ac' h0))
    moves := fun hB h0 => h.moves hB (ac'.ae_le h0) }

/-- The conditional chance of the label under the teacher, `exp (μ T_l) / ∑ exp (μ T_j)`, divided by the chance `1 / k` of a uniform label. -/
def lift (μ : ℝ) (p : (κ → ℝ) × κ) : ℝ≥0∞ := ENNReal.ofReal (Fintype.card κ * soft (μ • p.1) p.2)

/-- **The symmetric multinomial teacher.** The paid marks are a standard normal vector `T` with sum zero, in the coordinates given by `B`, and the
label is `l` with probability `exp (μ T_l) / ∑ exp (μ T_j)`. It is written as a density for a uniform label that is independent of `T`. -/
def teacher [Nonempty κ] (o : Option η) (B : Matrix κ η ℝ) (μ : ℝ) : Measure (Row η κ) := (blend o B 0).withDensity fun b => lift μ (B *ᵥ b.1, b.2)

theorem soft_perm (σ : Equiv.Perm κ) (y : κ → ℝ) (l : κ) : soft (y ∘ σ) (σ.symm l) = soft y l := by
  unfold soft
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  rw [Equiv.sum_comp σ fun j => Real.exp (y j)]

theorem lift_meas [Nonempty κ] (μ : ℝ) : Measurable (lift (κ := κ) μ) := by
  have c : Continuous fun p : κ × (κ → ℝ) => (Fintype.card κ : ℝ) * soft (μ • p.2) p.1 := continuous_prod_of_discrete_left.2 fun l => by
    refine continuous_const.mul ?_
    unfold soft
    exact (by fun_prop : Continuous fun y : κ → ℝ => Real.exp ((μ • y) l)).div (by fun_prop) fun y => (exp_sum_pos _ l).ne'
  exact (c.measurable.comp (measurable_snd.prodMk measurable_fst)).ennreal_ofReal

theorem even_lintegral [Nonempty κ] (f : κ → ℝ≥0∞) : ∫⁻ l, f l ∂(evenLabels κ) = (Fintype.card κ : ℝ≥0∞)⁻¹ * ∑ l, f l := by
  rw [lintegral_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [evenLabels_single, mul_comm]

theorem teacher_mean [Nonempty κ] {H : κ × (κ → ℝ) → ℝ≥0∞} (mH : Measurable H) : ∫⁻ p, H p ∂((evenLabels κ).prod (gv κ)) = ∫⁻ g, (Fintype.card κ : ℝ≥0∞)⁻¹ * ∑ i, H (i, g) ∂(gv κ) := by
  rw [lintegral_prod_symm _ mH.aemeasurable]
  exact lintegral_congr fun g => even_lintegral _

/-- The weight of a row in the coordinates of the noise. -/
def rowWeight (μ : ℝ) (p : κ × (κ → ℝ)) : ℝ≥0∞ := lift μ (cent κ *ᵥ p.2, p.1)

theorem rowWeight_meas [Nonempty κ] (μ : ℝ) : Measurable (rowWeight (κ := κ) μ) :=
  (lift_meas μ).comp (((mulVec_cont (cent κ)).measurable.comp measurable_snd).prodMk measurable_fst)

theorem rowWeight_mean [Nonempty κ] (μ : ℝ) (g : κ → ℝ) (l : κ) : (Fintype.card κ : ℝ≥0∞)⁻¹ * rowWeight μ (l, g) = ENNReal.ofReal (soft (μ • (cent κ *ᵥ g)) l) := by
  have k0 : (Fintype.card κ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  unfold rowWeight lift
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← mul_assoc, ENNReal.inv_mul_cancel k0 (ENNReal.natCast_ne_top _), one_mul]

theorem teacher_apply [Nonempty κ] (fr : Bᵀ * B = Matrix.diagonal fun i => if o = some i then 0 else 1) (sp : B * Bᵀ = cent κ) (μ : ℝ) {E : Set (Row η κ)} (mE : MeasurableSet E) :
    teacher o B μ E = ∫⁻ p in blendRow o B 0 ⁻¹' E, rowWeight μ p ∂((evenLabels κ).prod (gv κ)) := by
  have m := blendRow_meas o B 0
  have mw : Measurable fun b : Row η κ => lift μ (B *ᵥ b.1, b.2) :=
    (lift_meas μ).comp (((mulVec_cont B).measurable.comp measurable_fst).prodMk measurable_snd)
  have e : ∀ p : κ × (κ → ℝ), lift μ (B *ᵥ (blendRow o B 0 p).1, (blendRow o B 0 p).2) = rowWeight μ p := fun p => by
    rw [blend_mark fr, sp, zero_smul, zero_add]; rfl
  unfold teacher
  rw [withDensity_apply _ mE]
  unfold blend
  rw [setLIntegral_map mE mw m]
  simp only [e]

/-- **The conditional law of the label**: the chance that the marks lie in `S` and the label is `l` is the mean of `exp (μ T_l) / ∑ exp (μ T_j)` over `S`. -/
theorem teacher_law [Nonempty κ] (fr : Bᵀ * B = Matrix.diagonal fun i => if o = some i then 0 else 1) (sp : B * Bᵀ = cent κ) (μ : ℝ) {S : Set (η → ℝ)} (hS : MeasurableSet S) (l : κ) :
    teacher o B μ {b | b.1 ∈ S ∧ b.2 = l} = ∫⁻ g in {g | Bᵀ *ᵥ g + still o ∈ S}, ENNReal.ofReal (soft (μ • (cent κ *ᵥ g)) l) ∂(gv κ) := by
  have mE : MeasurableSet {b : Row η κ | b.1 ∈ S ∧ b.2 = l} := (measurable_fst hS).inter (measurable_snd (measurableSet_singleton l))
  have mG : MeasurableSet {g : κ → ℝ | Bᵀ *ᵥ g + still o ∈ S} := (((mulVec_cont Bᵀ).measurable).add_const _) hS
  have pre : blendRow o B 0 ⁻¹' {b : Row η κ | b.1 ∈ S ∧ b.2 = l} = {p | Bᵀ *ᵥ p.2 + still o ∈ S ∧ p.1 = l} := by
    ext p
    change (Bᵀ *ᵥ ((0 : ℝ) • Pi.single p.1 1 + p.2) + still o ∈ S ∧ p.1 = l) ↔ _
    rw [zero_smul, zero_add]; rfl
  have mP : MeasurableSet {p : κ × (κ → ℝ) | Bᵀ *ᵥ p.2 + still o ∈ S ∧ p.1 = l} := by rw [← pre]; exact blendRow_meas o B 0 mE
  rw [teacher_apply fr sp μ mE, pre, ← lintegral_indicator mP, teacher_mean ((rowWeight_meas μ).indicator mP), ← lintegral_indicator mG]
  refine lintegral_congr fun g => ?_
  rw [Finset.sum_eq_single l]
  · by_cases hg : Bᵀ *ᵥ g + still o ∈ S
    · rw [indicator_of_mem (show g ∈ {g : κ → ℝ | Bᵀ *ᵥ g + still o ∈ S} from hg), indicator_of_mem (show (l, g) ∈ {p : κ × (κ → ℝ) | Bᵀ *ᵥ p.2 + still o ∈ S ∧ p.1 = l} from ⟨hg, rfl⟩), rowWeight_mean]
    · rw [indicator_of_notMem (show g ∉ {g : κ → ℝ | Bᵀ *ᵥ g + still o ∈ S} from hg), indicator_of_notMem (show (l, g) ∉ {p : κ × (κ → ℝ) | Bᵀ *ᵥ p.2 + still o ∈ S ∧ p.1 = l} from fun h => hg h.1), mul_zero]
  · exact fun i _ hi => indicator_of_notMem (show (i, g) ∉ {p : κ × (κ → ℝ) | Bᵀ *ᵥ p.2 + still o ∈ S ∧ p.1 = l} from fun h => hi h.2) _
  · exact fun h => (h (Finset.mem_univ l)).elim

theorem teacher_prob [Nonempty κ] (fr : Bᵀ * B = Matrix.diagonal fun i => if o = some i then 0 else 1) (sp : B * Bᵀ = cent κ) (μ : ℝ) : IsProbabilityMeasure (teacher o B μ) := by
  obtain ⟨l₀⟩ := ‹Nonempty κ›
  have ne : Nonempty κ := ⟨l₀⟩
  refine ⟨?_⟩
  rw [teacher_apply fr sp μ MeasurableSet.univ, preimage_univ, Measure.restrict_univ, teacher_mean (rowWeight_meas μ)]
  have e : ∀ g : κ → ℝ, (Fintype.card κ : ℝ≥0∞)⁻¹ * ∑ i, rowWeight μ (i, g) = 1 := fun g => by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => rowWeight_mean μ g i, ← ENNReal.ofReal_sum_of_nonneg fun l _ => (soft_pos _ l).le, soft_sum _ l₀, ENNReal.ofReal_one]
  simp only [e]
  rw [lintegral_one, measure_univ]

/-- **The multinomial teacher has symmetric classes**, so Corollary 10 applies to it with the curve `f` of this law. -/
theorem teacher_exchangeable [Nonempty κ] (fr : Bᵀ * B = Matrix.diagonal fun i => if o = some i then 0 else 1) (sp : B * Bᵀ = cent κ) (μ : ℝ) : Exchangeable (teacher o B μ) o B := by
  refine (blend_exchangeable fr (Or.inl sp) 0).reweigh (W := lift μ) (C := ENNReal.ofReal (Fintype.card κ)) (lift_meas μ) (fun x => ?_) ENNReal.ofReal_ne_top (fun x => ?_) fun σ y l => ?_
  · exact (ENNReal.ofReal_pos.2 (mul_pos (Nat.cast_pos.2 Fintype.card_pos) (soft_pos _ _))).ne'
  · refine ENNReal.ofReal_le_ofReal ?_
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (soft_le _ _)
  · have : μ • (y ∘ σ) = (μ • y) ∘ σ := rfl
    unfold lift
    simp only [this, soft_perm]

/-! Labels without signal -/

/-- With no paid marks both thresholds are `c(0)`. -/
theorem quiet_thresholds {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] (h : Exchangeable ρ o (0 : Matrix κ η ℝ)) (hκ : 2 ≤ Fintype.card κ) (l : κ) :
    weakThr ρ = nullCurve l 0 ∧ allThr ρ = nullCurve l 0 := by
  rw [weakThr_curve h hκ, allThr_curve h hκ, curve_null l]
  exact ⟨rfl, rfl⟩

/-- **Three equally likely independent labels**: both thresholds are `5 / 12`, with or without an intercept. -/
theorem three_labels {ρ : Measure (Row η (Fin 3))} [IsProbabilityMeasure ρ] (h : Exchangeable ρ o (0 : Matrix (Fin 3) η ℝ)) : weakThr ρ = 5 / 12 ∧ allThr ρ = 5 / 12 := by
  have := quiet_thresholds h (by simp) 0
  rwa [nullCurve_three] at this

/-- The law with an intercept as the only mark and equally likely labels. -/
theorem intercept_exchangeable [Nonempty κ] : Exchangeable (blend (some ()) (0 : Matrix κ Unit ℝ) 0) (some ()) (0 : Matrix κ Unit ℝ) :=
  blend_exchangeable (by ext i j; simp [Matrix.diagonal]) (Or.inr rfl) 0

/-- The law without marks and with equally likely labels. -/
theorem bare_exchangeable [Nonempty κ] : Exchangeable (blend none (0 : Matrix κ Empty ℝ) 0) none (0 : Matrix κ Empty ℝ) :=
  blend_exchangeable (by ext i; exact i.elim) (Or.inr rfl) 0

end MNL
