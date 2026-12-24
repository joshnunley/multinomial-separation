import Blend

/-! **The curve of a mixture at the vertices of a simplex**: `f(t) = min_{|x| < 1} c(t - μ x) / (1 - x²)`. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

section cones

variable {κ : Type} [Fintype κ] [DecidableEq κ] [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]

theorem near_scale_le (t : ℝ) (l : κ) (s : κ → ℝ) {c : ℝ} (c0 : 0 < c) : near (c * t) l (c • s) ≤ c ^ 2 * near t l s := by
  obtain ⟨m1, m2⟩ := foot_mem t l s
  have m : c • foot t l s ∈ cone (c * t) l := by
    refine ⟨?_, fun j hj => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum, m1, mul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (m2 j hj) c0.le
  refine (near_le (c • s) m).trans (le_of_eq ?_)
  rw [near_eq, ← smul_sub]
  unfold len
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- The squared distance is homogeneous. -/
theorem near_scale (t : ℝ) (l : κ) (s : κ → ℝ) {c : ℝ} (c0 : 0 < c) : near (c * t) l (c • s) = c ^ 2 * near t l s := by
  refine le_antisymm (near_scale_le t l s c0) ?_
  have := near_scale_le (c * t) l (c • s) (inv_pos.2 c0)
  rw [smul_smul, inv_mul_cancel₀ c0.ne', one_smul, inv_mul_cancel_left₀ c0.ne', inv_pow] at this
  calc c ^ 2 * near t l s ≤ c ^ 2 * ((c ^ 2)⁻¹ * near (c * t) l (c • s)) := mul_le_mul_of_nonneg_left this (sq_nonneg _)
    _ = _ := by rw [mul_inv_cancel_left₀ (by positivity)]

theorem vertex_gap (c : ℝ) {l j : κ} (hj : j ≠ l) : tip' c l l - tip' c l j = c := by
  unfold tip'
  rw [cent_gap, Pi.single_eq_same, Pi.single_eq_of_ne hj, sub_zero]

theorem near_shift_le (t c : ℝ) (l : κ) (s : κ → ℝ) : near t l (s + tip' c l) ≤ near (t - c) l s := by
  obtain ⟨m1, m2⟩ := foot_mem (t - c) l s
  have m : foot (t - c) l s + tip' c l ∈ cone t l := by
    refine ⟨?_, fun j hj => ?_⟩
    · simp only [Pi.add_apply]
      rw [Finset.sum_add_distrib, m1, zero_add]
      exact sum_cent _
    · have := m2 j hj
      have := vertex_gap c hj
      simp only [Pi.add_apply]
      linarith
  refine (near_le (s + tip' c l) m).trans (le_of_eq ?_)
  rw [near_eq, add_sub_add_right_eq_sub]

/-- A shift toward the vertex of the class lowers the margin that is asked for. -/
theorem near_shift (t c : ℝ) (l : κ) (s : κ → ℝ) : near t l (s + tip' c l) = near (t - c) l s := by
  refine le_antisymm (near_shift_le t c l s) ?_
  have := near_shift_le (t - c) (-c) l (s + tip' c l)
  have e : s + tip' c l + tip' (-c) l = s := by
    have : tip' (-c) l = -tip' c l := by unfold tip'; rw [Pi.single_neg, mulVec_neg]
    rw [this, add_neg_cancel_right]
  rwa [e, sub_neg_eq_add, sub_add_cancel] at this

/-- The sum of two independent standard normal vectors with weights `1` and `b`. -/
theorem pair_scale (b : ℝ) {G : (κ → ℝ) → ℝ} (hG : Measurable G) : ∫ z : (κ → ℝ) × (κ → ℝ), G (z.1 + b • z.2) ∂((gv κ).prod (gv κ)) = ∫ z, G (√(1 + b ^ 2) • z) ∂(gv κ) := by
  have p : ((1 + b ^ 2) • (1 : Matrix κ κ ℝ)).PosSemidef := PosSemidef.one.smul (by positivity)
  have e1 := sum_law (1 : Matrix κ κ ℝ) (b • (1 : Matrix κ κ ℝ)) p (by
    rw [transpose_smul, transpose_one, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, add_smul, one_smul, sq])
  have e2 := image_normal p (√(1 + b ^ 2) • (1 : Matrix κ κ ℝ)) (by
    rw [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sq, norm_sq])
  simp only [one_mulVec, smul_mulVec] at e1 e2
  have m1 : Measurable fun z : (κ → ℝ) × (κ → ℝ) => z.1 + b • z.2 := measurable_fst.add (measurable_snd.const_smul b)
  have m2 : Measurable fun z : κ → ℝ => √(1 + b ^ 2) • z := (continuous_const_smul _).measurable
  rw [← integral_map m1.aemeasurable hG.aestronglyMeasurable, ← integral_map m2.aemeasurable hG.aestronglyMeasurable, e1, e2]

end cones

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ] [Nonempty κ]
  {o : Option η} {B : Matrix κ η ℝ} {μ t b : ℝ}

/-- The noise, the label and the mark of a row as three independent variables. -/
theorem blend_parts (o : Option η) (B : Matrix κ η ℝ) (μ : ℝ) :
    MeasurePreserving (fun p : κ × ((κ → ℝ) × (κ → ℝ)) => (p.2.1, blendRow o B μ (p.1, p.2.2))) ((evenLabels κ).prod ((gv κ).prod (gv κ))) (base κ (blend o B μ)) := by
  have a1 := (measurePreserving_prodAssoc (evenLabels κ) (gv κ) (gv κ)).symm
  have a2 : MeasurePreserving (Prod.map Prod.swap id) (((evenLabels κ).prod (gv κ)).prod (gv κ)) (((gv κ).prod (evenLabels κ)).prod (gv κ)) := Measure.measurePreserving_swap.prod (MeasurePreserving.id _)
  have a3 := measurePreserving_prodAssoc (gv κ) (evenLabels κ) (gv κ)
  have a4 : MeasurePreserving (Prod.map id (blendRow o B μ)) ((gv κ).prod ((evenLabels κ).prod (gv κ))) ((gv κ).prod (blend o B μ)) :=
    (MeasurePreserving.id _).prod ⟨blendRow_meas o B μ, rfl⟩
  exact a4.comp (a3.comp (a2.comp a1))

theorem blend_spot (fr : Bᵀ * B = Matrix.diagonal fun i => if o = some i then 0 else 1) (sp : B * Bᵀ = cent κ) (b : ℝ) (p : κ × ((κ → ℝ) × (κ → ℝ))) :
    spot B b (p.2.1, blendRow o B μ (p.1, p.2.2)) = cent κ *ᵥ (p.2.1 + b • p.2.2) + tip' (b * μ) p.1 := by
  unfold spot tip'
  rw [blend_mark fr, sp]
  change cent κ *ᵥ p.2.1 + b • (cent κ *ᵥ (μ • Pi.single p.1 1 + p.2.2)) = _
  have : (Pi.single p.1 (b * μ) : κ → ℝ) = (b * μ) • Pi.single p.1 1 := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, smul_add, smul_smul]
  abel

/-- The mean squared distance of a mixture in terms of the null curve. -/
theorem blend_meanDist (fr : Bᵀ * B = Matrix.diagonal fun i => if o = some i then 0 else 1) (sp : B * Bᵀ = cent κ) (l : κ) (b t : ℝ) :
    meanDist (blend o B μ) B b t = (1 + b ^ 2) * nullCurve l ((t - b * μ) / √(1 + b ^ 2)) := by
  have h := blend_exchangeable fr (Or.inl sp) μ
  have n0 := norm_pos b
  have i0 := (blend_parts o B μ).integrable_comp_of_integrable (near_int h b t)
  have e0 := expect (blend_parts o B μ) (near_int h b t).aestronglyMeasurable
  have pt : ∀ p : κ × ((κ → ℝ) × (κ → ℝ)), near t (blendRow o B μ (p.1, p.2.2)).2 (spot B b (p.2.1, blendRow o B μ (p.1, p.2.2))) = near (t - b * μ) p.1 (cent κ *ᵥ (p.2.1 + b • p.2.2)) := fun p => by
    rw [blend_spot fr sp, ← near_shift]; rfl
  have i1 : Integrable (fun p : κ × ((κ → ℝ) × (κ → ℝ)) => near (t - b * μ) p.1 (cent κ *ᵥ (p.2.1 + b • p.2.2))) ((evenLabels κ).prod ((gv κ).prod (gv κ))) := i0.congr (Eventually.of_forall pt)
  have e1 : ∫ ω, near t ω.2.2 (spot B b ω) ∂(base κ (blend o B μ)) = ∫ p : κ × ((κ → ℝ) × (κ → ℝ)), near (t - b * μ) p.1 (cent κ *ᵥ (p.2.1 + b • p.2.2)) ∂((evenLabels κ).prod ((gv κ).prod (gv κ))) :=
    e0.symm.trans (integral_congr_ae (Eventually.of_forall pt))
  have e2 : ∀ l' : κ, ∫ z : (κ → ℝ) × (κ → ℝ), near (t - b * μ) l' (cent κ *ᵥ (z.1 + b • z.2)) ∂((gv κ).prod (gv κ)) =
      (1 + b ^ 2) * ∫ z, near ((t - b * μ) / √(1 + b ^ 2)) l (cent κ *ᵥ z) ∂(gv κ) := fun l' => by
    rw [pair_scale b (G := fun y => near (t - b * μ) l' (cent κ *ᵥ y)) (near_cent_cont _ _).measurable, near_null _ l l', ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change near (t - b * μ) l' (cent κ *ᵥ (√(1 + b ^ 2) • z)) = _
    have := near_scale ((t - b * μ) / √(1 + b ^ 2)) l' (cent κ *ᵥ z) n0
    rw [mul_div_cancel₀ _ n0.ne', norm_sq] at this
    rw [mulVec_smul, this]
  unfold meanDist nullCurve
  rw [e1, integral_prod _ i1]
  simp only [e2]
  rw [integral_const, probReal_univ, one_smul, mul_div_assoc]

theorem blend_value (fr : Bᵀ * B = Matrix.diagonal fun i => if o = some i then 0 else 1) (sp : B * Bᵀ = cent κ) (l : κ) (t b : ℝ) :
    value (blend o B μ) B t b = nullCurve l (t - μ * (b / √(1 + b ^ 2))) / (1 - (b / √(1 + b ^ 2)) ^ 2) := by
  have n0 := norm_pos b
  have p0 : (0 : ℝ) < 1 + b ^ 2 := by positivity
  have e1 : (t * √(1 + b ^ 2) - b * μ) / √(1 + b ^ 2) = t - μ * (b / √(1 + b ^ 2)) := by field_simp
  have e2 : 1 - (b / √(1 + b ^ 2)) ^ 2 = (1 + b ^ 2)⁻¹ := by rw [div_pow, norm_sq]; field_simp; ring
  unfold value
  rw [blend_meanDist fr sp l, e1, e2, div_inv_eq_mul, mul_comm]

/-- The numbers `b / √(1 + b²)` fill the interval `(-1, 1)`. -/
theorem slope_range {x : ℝ} : (∃ b : ℝ, b / √(1 + b ^ 2) = x) ↔ |x| < 1 := by
  constructor
  · rintro ⟨b, rfl⟩
    rw [abs_div, abs_of_pos (norm_pos b), div_lt_one (norm_pos b), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  · intro hx
    have p : 0 < 1 - x ^ 2 := by have := (sq_lt_one_iff_abs_lt_one x).2 hx; linarith
    refine ⟨x / √(1 - x ^ 2), ?_⟩
    have s := Real.sqrt_pos.2 p
    have e : 1 + (x / √(1 - x ^ 2)) ^ 2 = (√(1 - x ^ 2))⁻¹ ^ 2 := by
      rw [div_pow, inv_pow, Real.sq_sqrt p.le]; field_simp; ring
    rw [e, Real.sqrt_sq (inv_pos.2 s).le]
    field_simp

/-- **The curve of the mixture**: `f(t)` is the least value of `c(t - μ x) / (1 - x²)` for `|x| < 1`, and it is attained at `x = b / √(1 + b²)` for the best `b`. -/
theorem blend_curve (hκ : 2 ≤ Fintype.card κ) (fr : Bᵀ * B = Matrix.diagonal fun i => if o = some i then 0 else 1) (sp : B * Bᵀ = cent κ) (μ : ℝ) (l : κ) {t : ℝ} (t0 : 0 ≤ t) :
    IsLeast ((fun x => nullCurve l (t - μ * x) / (1 - x ^ 2)) '' {x | |x| < 1}) (curve (blend o B μ) B t) := by
  have h := blend_exchangeable fr (Or.inl sp) μ
  have B0 : B ≠ 0 := fun h0 => by
    have tr := trace_cent (κ := κ)
    rw [← sp, h0, Matrix.zero_mul, trace_zero] at tr
    exact (size_pos hκ).ne tr
  refine ⟨?_, ?_⟩
  · obtain ⟨b, -, hb⟩ := curve_att h hκ t0
    exact ⟨b / √(1 + b ^ 2), slope_range.1 ⟨b, rfl⟩, by rw [hb, blend_value fr sp l]⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨b, rfl⟩ := slope_range.2 hx
    change _ ≤ nullCurve l (t - μ * (b / √(1 + b ^ 2))) / (1 - (b / √(1 + b ^ 2)) ^ 2)
    rw [← blend_value fr sp l]
    exact curve_le hκ t fun h0 => (B0 h0).elim

end MNL
