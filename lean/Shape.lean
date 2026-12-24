import Scalar

/-! **The curve `f` of Corollary 10** and its inverse: the least cost at ratio `f(t)` is `r / t²`. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {o : Option η} {B : Matrix κ η ℝ} {δ : ℝ}

/-- `(1/r) E dist²(Z + b T, K_l(t √(1 + b²)))`. -/
def value (ρ : Measure (Row η κ)) (B : Matrix κ η ℝ) (t b : ℝ) : ℝ := meanDist ρ B b (t * √(1 + b ^ 2))

/-- **The curve** `f(t) = min_b (1/r) E dist²(Z + b T, K_l(t √(1 + b²)))`. With no charged marks only `b = 0` is allowed. -/
def curve (ρ : Measure (Row η κ)) (B : Matrix κ η ℝ) (t : ℝ) : ℝ := ⨅ b : {b : ℝ // B = 0 → b = 0}, value ρ B t b

theorem size_pos (hκ : 2 ≤ Fintype.card κ) : 0 < (Fintype.card κ : ℝ) - 1 := by
  have : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hκ
  linarith

theorem meanDist_nonneg (hκ : 2 ≤ Fintype.card κ) (b t : ℝ) : 0 ≤ meanDist ρ B b t :=
  div_nonneg (integral_nonneg fun _ => near_nonneg _ _ _) (size_pos hκ).le

theorem meanDist_mono (h : Exchangeable ρ o B) (hκ : 2 ≤ Fintype.card κ) (b : ℝ) {t t' : ℝ} (ht : t ≤ t') : meanDist ρ B b t ≤ meanDist ρ B b t' :=
  div_le_div_of_nonneg_right (integral_mono (near_int h b t) (near_int h b t') fun _ => near_mono ht _ _) (size_pos hκ).le

/-- The distance is not zero, because noise needs a positive ratio. -/
theorem meanDist_pos (h : Exchangeable ρ o B) (hκ : 2 ≤ Fintype.card κ) (b : ℝ) {t : ℝ} (t0 : 0 ≤ t) : 0 < meanDist ρ B b t := by
  have ne : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  refine lt_of_le_of_ne (meanDist_nonneg hκ b t) fun h0 => ?_
  have p := (scalar_passes h hκ (q := 1) zero_le_one h0.symm.le).mono (m' := even κ 0) fun i j _ => by change (0 : ℝ) ≤ 1 * t; rw [one_mul]; exact t0
  have tr : 0 < ((1 : ℝ) ^ 2 • cent κ).trace + sqn ((1 * b) • Bᵀ) := by
    rw [trace_smul, trace_cent, one_pow, one_smul]
    exact add_pos_of_pos_of_nonneg (size_pos hκ) (sqn_nonneg _)
  obtain ⟨c, -, w⟩ := Weak.of p (flat_scale _) (flat_signal h _) tr
  exact Weak.not_zero h.model w

/-- **The distance grows strictly with the margin.** -/
theorem meanDist_strict (h : Exchangeable ρ o B) (hκ : 2 ≤ Fintype.card κ) (b : ℝ) {t t' : ℝ} (t0 : 0 ≤ t') (ht : t < t') : meanDist ρ B b t < meanDist ρ B b t' := by
  refine lt_of_le_of_ne (meanDist_mono h hκ b ht.le) fun he => ?_
  have e : ∫ ω, near t ω.2.2 (spot B b ω) ∂(base κ ρ) = ∫ ω, near t' ω.2.2 (spot B b ω) ∂(base κ ρ) := by
    have := (div_left_inj' (size_pos hκ).ne').1 he
    exact this
  have ae := (integral_eq_iff_of_ae_le (near_int h b t) (near_int h b t') (Eventually.of_forall fun _ => near_mono ht.le _ _)).1 e
  have z : meanDist ρ B b t' = 0 := by
    unfold meanDist
    rw [integral_eq_zero_of_ae (ae.mono fun ω hω => near_strict ht (spot_sum h b ω) hω), zero_div]
  exact (meanDist_pos h hκ b t0).ne' z

theorem meanDist_raise (h : Exchangeable ρ o B) (hκ : 2 ≤ Fintype.card κ) (b t : ℝ) {u : ℝ} (u0 : 0 ≤ u) :
    meanDist ρ B b (t + u) ≤ (1 + u) * meanDist ρ B b t + (u + u ^ 2) / (Fintype.card κ - 1) := by
  have i1 := near_int h b t
  have m := integral_mono (near_int h b (t + u)) ((i1.const_mul (1 + u)).add (integrable_const (u + u ^ 2))) fun ω => near_raise t ω.2.2 (spot B b ω) u0
  have e : ∫ ω, ((1 + u) * near t ω.2.2 (spot B b ω) + (u + u ^ 2)) ∂(base κ ρ) = (1 + u) * ∫ ω, near t ω.2.2 (spot B b ω) ∂(base κ ρ) + (u + u ^ 2) := by
    rw [integral_add (i1.const_mul _) (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
  have m' : ∫ ω, near (t + u) ω.2.2 (spot B b ω) ∂(base κ ρ) ≤ (1 + u) * ∫ ω, near t ω.2.2 (spot B b ω) ∂(base κ ρ) + (u + u ^ 2) := by rw [← e]; exact m
  unfold meanDist
  refine (div_le_div_of_nonneg_right m' (size_pos hκ).le).trans (le_of_eq ?_)
  rw [add_div, mul_div_assoc]

theorem norm_pos (b : ℝ) : 0 < √(1 + b ^ 2) := Real.sqrt_pos.2 (by positivity)

theorem norm_sq (b : ℝ) : √(1 + b ^ 2) ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)

theorem curve_bdd (hκ : 2 ≤ Fintype.card κ) (t : ℝ) : BddBelow (range fun b : {b : ℝ // B = 0 → b = 0} => value ρ B t b) :=
  ⟨0, by rintro _ ⟨b, rfl⟩; exact meanDist_nonneg hκ _ _⟩

theorem curve_le (hκ : 2 ≤ Fintype.card κ) (t : ℝ) {b : ℝ} (hb : B = 0 → b = 0) : curve ρ B t ≤ value ρ B t b := ciInf_le (curve_bdd hκ t) ⟨b, hb⟩

/-- **The minimum over `b` is attained.** -/
theorem curve_att (h : Exchangeable ρ o B) (hκ : 2 ≤ Fintype.card κ) {t : ℝ} (t0 : 0 ≤ t) : ∃ b, (B = 0 → b = 0) ∧ curve ρ B t = value ρ B t b := by
  have ne : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  have ne' : Nonempty {b : ℝ // B = 0 → b = 0} := ⟨⟨0, fun _ => rfl⟩⟩
  have pick : ∀ n : ℕ, ∃ b, (B = 0 → b = 0) ∧ value ρ B t b < curve ρ B t + 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨b, hb⟩ := exists_lt_of_ciInf_lt (show curve ρ B t < curve ρ B t + 1 / ((n : ℝ) + 1) by linarith [show 0 < 1 / ((n : ℝ) + 1) by positivity])
    exact ⟨b.1, b.2, hb⟩
  choose b b0 hb using pick
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℝ, q = fun n => (√(1 + b n ^ 2))⁻¹ := ⟨_, rfl⟩
  have q0 : ∀ n, 0 < q n := fun n => by rw [hq]; exact inv_pos.2 (norm_pos _)
  have qe : ∀ n, q n ^ 2 + (q n * b n) ^ 2 = 1 := fun n => by
    have : q n ^ 2 * (1 + b n ^ 2) = 1 := by
      rw [hq]; simp only; rw [inv_pow, norm_sq, inv_mul_cancel₀]; positivity
    linarith [this]
  have ps : ∀ n : ℕ, Passes ρ (curve ρ B t + 1 / ((n : ℝ) + 1)) (even κ t) (q n ^ 2 • cent κ) ((q n * b n) • Bᵀ) := fun n => by
    have := scalar_passes h hκ (q0 n).le (hb n).le
    have e : q n * (t * √(1 + b n ^ 2)) = t := by rw [hq]; simp only; field_simp
    rwa [e] at this
  have bd : ∀ n, (q n, q n * b n) ∈ Metric.closedBall (0 : ℝ × ℝ) 1 := fun n => by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    have := qe n
    exact ⟨abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (q n * b n)]), abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (q n)])⟩
  obtain ⟨p, -, φ, hφ, hp⟩ := (isCompact_closedBall (0 : ℝ × ℝ) 1).tendsto_subseq bd
  have l1 : Tendsto (fun n => q (φ n)) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hp
  have l2 : Tendsto (fun n => q (φ n) * b (φ n)) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hp
  have lim := Passes.limit (m := even κ t) h.two (fun n => ps (φ n)) ((l1.pow 2).smul_const (cent κ)) (l2.smul_const Bᵀ)
    (tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)) fun i j => tendsto_const_nhds
  rw [add_zero] at lim
  have e1 : p.1 ^ 2 + p.2 ^ 2 = 1 := tendsto_nhds_unique ((l1.pow 2).add (l2.pow 2)) ((tendsto_congr fun n => qe (φ n)).2 tendsto_const_nhds)
  have p0 : 0 ≤ p.1 := ge_of_tendsto' l1 fun n => (q0 _).le
  have pB : B = 0 → p.2 = 0 := fun hB => tendsto_nhds_unique l2 ((tendsto_congr fun n => by rw [b0 _ hB, mul_zero]).2 tendsto_const_nhds)
  have p1 : 0 < p.1 := by
    refine lt_of_le_of_ne p0 fun hz => ?_
    rw [← hz] at e1 lim
    have c0 : p.2 ≠ 0 := fun hc => by rw [hc] at e1; norm_num at e1
    have hB : B ≠ 0 := fun hc => c0 (pB hc)
    rw [zero_pow two_ne_zero, zero_smul] at lim
    refine h.no_still hB c0 (lim.still.mono fun b hb => ?_)
    rw [signal] at hb
    exact hb.mono fun _ _ _ => t0
  have es : √(1 + (p.2 / p.1) ^ 2) = p.1⁻¹ := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (inv_nonneg.2 p0)]
    field_simp; linarith
  refine ⟨p.2 / p.1, fun hB => by rw [pB hB, zero_div], le_antisymm (curve_le hκ t fun hB => by rw [pB hB, zero_div]) ?_⟩
  unfold value
  rw [es]
  refine scalar_needs h hκ p1 ?_
  rw [show p.1 * (t * p.1⁻¹) = t by field_simp, mul_div_cancel₀ _ p1.ne']
  exact lim

theorem curve_pos (h : Exchangeable ρ o B) (hκ : 2 ≤ Fintype.card κ) {t : ℝ} (t0 : 0 ≤ t) : 0 < curve ρ B t := by
  obtain ⟨b, -, e⟩ := curve_att h hκ t0
  rw [e]; exact meanDist_pos h hκ b (mul_nonneg t0 (norm_pos b).le)

/-- **The curve increases strictly.** -/
theorem curve_strict (h : Exchangeable ρ o B) (hκ : 2 ≤ Fintype.card κ) : StrictMonoOn (curve ρ B) (Ici 0) := fun t t0 t' t0' ht => by
  obtain ⟨b, hb, e⟩ := curve_att h hκ t0'
  rw [e]
  exact (curve_le hκ t hb).trans_lt (meanDist_strict h hκ b (mul_nonneg t0' (norm_pos b).le) (mul_lt_mul_of_pos_right ht (norm_pos b)))

/-- Slightly larger margins cost slightly more. -/
theorem curve_room (h : Exchangeable ρ o B) (hκ : 2 ≤ Fintype.card κ) {t : ℝ} (t0 : 0 ≤ t) (hd : curve ρ B t < δ) : ∃ u, 0 < u ∧ curve ρ B (t + u) < δ := by
  obtain ⟨b, hb, e⟩ := curve_att h hκ t0
  rw [e] at hd
  obtain ⟨n, hn⟩ : ∃ n, n = √(1 + b ^ 2) := ⟨_, rfl⟩
  have n0 : 0 < n := hn ▸ norm_pos b
  have l : Tendsto (fun u : ℝ => (1 + u * n) * value ρ B t b + (u * n + (u * n) ^ 2) / (Fintype.card κ - 1)) (𝓝[>] 0) (𝓝 (value ρ B t b)) := by
    have := ((by fun_prop : Continuous fun u : ℝ => (1 + u * n) * value ρ B t b + (u * n + (u * n) ^ 2) / ((Fintype.card κ : ℝ) - 1)).tendsto 0)
    simp only [zero_mul, add_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨u, h1, h2⟩ := ((l.eventually_lt_const hd).and self_mem_nhdsWithin).exists
  have u0 : 0 < u := h2
  refine ⟨u, u0, (curve_le hκ (t + u) hb).trans_lt (lt_of_le_of_lt ?_ h1)⟩
  have := meanDist_raise h hκ b (t * n) (mul_pos u0 n0).le
  unfold value
  rw [← hn, add_mul]
  exact this

/-- A margin `t` with `f(t) ≤ δ` gives a cheap witness. -/
theorem worth_curve (h : Exchangeable ρ o B) (hκ : 2 ≤ Fintype.card κ) {t b : ℝ} (t0 : 0 < t) (hb : B = 0 → b = 0) (hv : value ρ B t b ≤ δ) :
    Passes ρ δ (even κ 1) (((√(1 + b ^ 2))⁻¹ / t) ^ 2 • cent κ) (((√(1 + b ^ 2))⁻¹ / t * b) • Bᵀ) ∧
      cost o (((√(1 + b ^ 2))⁻¹ / t) ^ 2 • cent κ) (((√(1 + b ^ 2))⁻¹ / t * b) • Bᵀ) = (Fintype.card κ - 1) / t ^ 2 := by
  have n0 := norm_pos b
  constructor
  · have := scalar_passes h hκ (q := (√(1 + b ^ 2))⁻¹ / t) (by positivity) hv
    rwa [show (√(1 + b ^ 2))⁻¹ / t * (t * √(1 + b ^ 2)) = 1 by field_simp] at this
  · rw [scalar_cost h hκ fun hB => by rw [hb hB, mul_zero]]
    have := norm_sq b
    obtain ⟨n, hn⟩ : ∃ n, n = √(1 + b ^ 2) := ⟨_, rfl⟩
    rw [← hn] at this n0 ⊢
    field_simp
    rw [this]

/-- **The optimum in terms of the curve.** Above the threshold the least cost at ratio `δ` is `r / t²` with `f(t) = δ`. -/
theorem curve_inverse (h : Exchangeable ρ o B) (hκ : 2 ≤ Fintype.card κ) (δ0 : 0 < δ) (fin : worth ρ o δ (even κ 1) < ⊤) :
    ∃ t b, 0 < t ∧ (B = 0 → b = 0) ∧ curve ρ B t = δ ∧ value ρ B t b = δ ∧ worth ρ o δ (even κ 1) = ENNReal.ofReal ((Fintype.card κ - 1) / t ^ 2) := by
  have ne : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨A, L, r, op⟩ := exists_opt h.model δ0 fin
  have ps : Passes ρ δ (even κ 1) A L := ⟨r, op.fit, op.keep⟩
  obtain ⟨a, c, cB, eA, eL⟩ := h.scalar δ0 hκ op.flatA op.flatL ps op.least
  have a0 : 0 ≤ a := by
    have := ps.psd.trace_nonneg
    rw [eA, trace_smul, trace_cent, smul_eq_mul] at this
    exact nonneg_of_mul_nonneg_left this (size_pos hκ)
  have a1 : 0 < a := by
    refine lt_of_le_of_ne a0 fun hz => ?_
    rw [eA, eL, ← hz, zero_smul] at ps
    have s := ps.still
    simp only [signal] at s
    by_cases hc : c = 0
    · obtain ⟨b, hb⟩ := s.exists
      obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card κ) b.2
      have := hb j hj
      rw [hc, zero_smul] at this
      change (1 : ℝ) ≤ 0 - 0 at this
      norm_num at this
    · exact h.no_still (fun hB => hc (cB hB)) hc (s.mono fun b hb => hb.mono fun _ _ _ => zero_le_one)
  obtain ⟨p, hp⟩ : ∃ p, p = √a := ⟨_, rfl⟩
  have p0 : 0 < p := hp ▸ Real.sqrt_pos.2 a1
  have pp : p ^ 2 = a := hp ▸ Real.sq_sqrt a0
  obtain ⟨m, hm⟩ : ∃ m, m = √(a + c ^ 2) := ⟨_, rfl⟩
  have m0 : 0 < m := hm ▸ Real.sqrt_pos.2 (by positivity)
  have mm : m ^ 2 = a + c ^ 2 := hm ▸ Real.sq_sqrt (by positivity)
  have es : √(1 + (c / p) ^ 2) = m / p := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp; rw [mm, pp]
  have hb : B = 0 → c / p = 0 := fun hB => by rw [cB hB, zero_div]
  have v1 : value ρ B m⁻¹ (c / p) ≤ δ := by
    unfold value
    rw [es]
    refine scalar_needs h hκ p0 ?_
    rw [show p * (m⁻¹ * (m / p)) = 1 by field_simp, mul_div_cancel₀ _ p0.ne', pp, ← eA, ← eL]
    exact ps
  have t0 : 0 < m⁻¹ := inv_pos.2 m0
  have w : worth ρ o δ (even κ 1) = ENNReal.ofReal ((Fintype.card κ - 1) / m⁻¹ ^ 2) := by
    rw [op.worth, eA, eL, scalar_cost h hκ cB, inv_pow, div_inv_eq_mul, mm]
  have c1 : curve ρ B m⁻¹ = δ := by
    refine le_antisymm ((curve_le hκ _ hb).trans v1) (not_lt.1 fun hlt => ?_)
    obtain ⟨u, u0, hu⟩ := curve_room h hκ t0.le hlt
    have t1 : 0 < m⁻¹ + u := by positivity
    obtain ⟨b, hb, e⟩ := curve_att h hκ t1.le
    obtain ⟨g1, g2⟩ := worth_curve h hκ t1 hb (e ▸ hu.le)
    have := worth_le (o := o) (flat_scale _) (flat_signal h _) g1
    rw [g2, w, ENNReal.ofReal_le_ofReal_iff (by have := size_pos hκ; positivity)] at this
    have := (div_le_div_iff_of_pos_left (size_pos hκ) (by positivity) (by positivity)).1 this
    have := (pow_le_pow_iff_left₀ t1.le t0.le two_ne_zero).1 this
    linarith
  exact ⟨m⁻¹, c / p, t0, hb, c1, le_antisymm v1 (by rw [← c1]; exact curve_le hκ _ hb), w⟩

/-- The least cost is finite exactly above `f(0)`. -/
theorem curve_finite (h : Exchangeable ρ o B) (hκ : 2 ≤ Fintype.card κ) (δ0 : 0 < δ) : worth ρ o δ (even κ 1) < ⊤ ↔ curve ρ B 0 < δ := by
  have ne : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  constructor
  · intro fin
    obtain ⟨t, b, t0, -, e, -⟩ := curve_inverse h hκ δ0 fin
    rw [← e]; exact curve_strict h hκ (mem_Ici.2 le_rfl) t0.le t0
  · intro hd
    obtain ⟨u, u0, hu⟩ := curve_room h hκ le_rfl hd
    rw [zero_add] at hu
    obtain ⟨b, hb, e⟩ := curve_att h hκ u0.le
    exact (worth_le (o := o) (flat_scale _) (flat_signal h _) (worth_curve h hκ u0 hb (e ▸ hu.le)).1).trans_lt ENNReal.ofReal_lt_top

/-- **The threshold for all classes is `f(0)`.** -/
theorem allThr_curve (h : Exchangeable ρ o B) (hκ : 2 ≤ Fintype.card κ) : allThr ρ = curve ρ B 0 := by
  have ne : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  have a : ∀ δ, 0 < δ → (allThr ρ < δ ↔ curve ρ B 0 < δ) := fun δ d0 => by
    rw [← curve_finite h hκ d0]
    exact (finite_above d0 ⟨4, by norm_num, cent κ, (0 : Matrix η κ ℝ), cent_flat, zero_mulVec _, large_ratio⟩).symm
  have n1 : 0 ≤ allThr ρ := Real.sInf_nonneg fun _ h => h.1.le
  have n2 : 0 ≤ curve ρ B 0 := (curve_pos h hκ le_rfl).le
  exact le_antisymm (le_of_forall_gt fun μ hμ => (a μ (n2.trans_lt hμ)).2 hμ) (le_of_forall_gt fun μ hμ => (a μ (n1.trans_lt hμ)).1 hμ)

/-- **Both thresholds agree.** The common refinement of all permutations of a partition into at least two groups
separates all classes. -/
theorem weakThr_curve (h : Exchangeable ρ o B) (hκ : 2 ≤ Fintype.card κ) : weakThr ρ = curve ρ B 0 := by
  rw [← allThr_curve h hκ]
  obtain ⟨a1, i, j, hij, e⟩ := weakThr_min h.model hκ
  obtain ⟨a2, i', j', hij', e'⟩ := allThr_max h.model hκ
  refine le_antisymm (by rw [← e]; exact a2 i j hij) (le_of_forall_gt fun μ hμ => ?_)
  have μ0 : 0 < μ := (weakThr_pos h.model hκ).trans hμ
  obtain ⟨π, p1, p2⟩ := pairThr_min h.model hij
  obtain ⟨A, L, hm⟩ := (splits_above μ0).2 (show splitThr ρ π < μ by rw [p2, e]; exact hμ)
  have all : ∀ σ : Equiv.Perm κ, Parted ρ μ (π.comap σ) := fun σ =>
    ⟨_, _, hm.turn h σ (glue_closed _ _) (glue_convex _ _) fun l y hy k => by
      have := hy (σ k)
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
      have r : (π.comap σ) k (σ.symm l) ↔ π (σ k) l := by
        rw [Setoid.comap_rel, Equiv.apply_symm_apply]
      rw [r]
      exact this⟩
  have s := splits_all μ0 (S := range fun σ : Equiv.Perm κ => π.comap σ) (by rintro _ ⟨σ, rfl⟩; exact all σ)
  have b : sInf (range fun σ : Equiv.Perm κ => π.comap σ) = (⊥ : Setoid κ) := by
    refine le_bot_iff.1 fun x y hxy => ?_
    by_contra hne
    obtain ⟨σ, s1, s2⟩ := pair_move (show x ≠ y from hne) hij
    have := (sInf_le ⟨σ, rfl⟩ : sInf (range fun σ : Equiv.Perm κ => π.comap σ) ≤ π.comap σ) hxy
    rw [Setoid.comap_rel, s1, s2] at this
    exact p1 this
  rw [b] at s
  rw [← splitThr_bot]
  exact (splits_above μ0).1 s

/-- **The curve maps `[0, ∞)` onto `[f(0), ∞)`.** -/
theorem curve_onto (h : Exchangeable ρ o B) (hκ : 2 ≤ Fintype.card κ) (hd : curve ρ B 0 < δ) : ∃ t, 0 < t ∧ curve ρ B t = δ := by
  have δ0 := (curve_pos h hκ le_rfl).trans hd
  obtain ⟨t, b, t0, -, e, -⟩ := curve_inverse h hκ δ0 ((curve_finite h hκ δ0).2 hd)
  exact ⟨t, t0, e⟩

/-- **The curve is continuous.** -/
theorem curve_cont (h : Exchangeable ρ o B) (hκ : 2 ≤ Fintype.card κ) : ContinuousOn (curve ρ B) (Ici 0) := fun t t0 => by
  have sm := curve_strict h hκ
  refine Metric.continuousWithinAt_iff.2 fun ε ε0 => ?_
  obtain ⟨u, u0, hu⟩ := curve_room h hκ t0 (show curve ρ B t < curve ρ B t + ε by linarith)
  have low : ∃ s, 0 < s ∧ ∀ t', 0 ≤ t' → t - s < t' → curve ρ B t - ε < curve ρ B t' := by
    rcases (mem_Ici.1 t0).eq_or_lt with hz | hz
    · refine ⟨1, one_pos, fun t' h' _ => ?_⟩
      have := sm.monotoneOn t0 (mem_Ici.2 h') (by rw [← hz]; exact h')
      linarith
    · have c0 := sm (mem_Ici.2 le_rfl) t0 hz
      obtain ⟨d, d1, d2⟩ := exists_between (max_lt c0 (show curve ρ B t - ε < curve ρ B t by linarith))
      obtain ⟨t₁, g1, g2⟩ := curve_onto h hκ ((le_max_left _ _).trans_lt d1)
      have lt : t₁ < t := (sm.lt_iff_lt (mem_Ici.2 g1.le) t0).1 (by rw [g2]; exact d2)
      refine ⟨t - t₁, sub_pos.2 lt, fun t' h' h2 => ?_⟩
      have := sm (mem_Ici.2 g1.le) (mem_Ici.2 h') (by linarith)
      rw [g2] at this
      exact ((le_max_right _ _).trans_lt d1).trans this
  obtain ⟨s, s0, hs⟩ := low
  refine ⟨min u s, lt_min u0 s0, fun t' h' hd => ?_⟩
  rw [Real.dist_eq, abs_lt] at hd
  have b1 := hs t' h' (by linarith [min_le_right u s])
  have b2 := sm.monotoneOn h' (mem_Ici.2 (add_nonneg t0 u0.le)) (show t' ≤ t + u by linarith [min_le_left u s])
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- The curve is unbounded. -/
theorem curve_top (h : Exchangeable ρ o B) (hκ : 2 ≤ Fintype.card κ) : Tendsto (curve ρ B) atTop atTop := tendsto_atTop.2 fun M => by
  obtain ⟨t, t0, e⟩ := curve_onto h hκ (show curve ρ B 0 < max M (curve ρ B 0) + 1 by linarith [le_max_right M (curve ρ B 0)])
  filter_upwards [eventually_ge_atTop t] with t' ht'
  have := (curve_strict h hκ).monotoneOn (mem_Ici.2 t0.le) (mem_Ici.2 (t0.le.trans ht')) ht'
  rw [e] at this
  linarith [le_max_left M (curve ρ B 0)]

/-- **At a positive margin the minimizer is unique.** -/
theorem curve_unique (h : Exchangeable ρ o B) (hκ : 2 ≤ Fintype.card κ) {t : ℝ} (t0 : 0 < t) {b b' : ℝ} (hb : B = 0 → b = 0) (hb' : B = 0 → b' = 0)
    (e : value ρ B t b = curve ρ B t) (e' : value ρ B t b' = curve ρ B t) : b = b' := by
  have ne : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  have δ0 := curve_pos h hκ t0.le
  obtain ⟨p1, c1⟩ := worth_curve h hκ t0 hb e.le
  obtain ⟨p2, c2⟩ := worth_curve h hκ t0 hb' e'.le
  have fin := (worth_le (o := o) (flat_scale _) (flat_signal h _) p1).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨s, -, s0, -, es, -, w⟩ := curve_inverse h hκ δ0 fin
  have st : s = t := (curve_strict h hκ).injOn (mem_Ici.2 s0.le) (mem_Ici.2 t0.le) es
  have opt : ∀ A L, Flat A → Flat L → Passes ρ (curve ρ B t) (even κ 1) A L → (Fintype.card κ - 1) / t ^ 2 ≤ cost o A L := fun A L f1 f2 p => by
    have := worth_le (o := o) f1 f2 p
    rw [w, st] at this
    exact (ENNReal.ofReal_le_ofReal_iff (cost_nonneg p)).1 this
  obtain ⟨g1, g2⟩ := unique_pair h.model δ0 hκ opt p1 p2 (flat_signal h _) (flat_signal h _) c1.le c2.le
  by_cases hB : B = 0
  · rw [hb hB, hb' hB]
  have q1 : ((√(1 + b ^ 2))⁻¹ / t) ^ 2 = ((√(1 + b' ^ 2))⁻¹ / t) ^ 2 := by
    have := congrArg Matrix.trace g1
    rw [trace_smul, trace_smul, trace_cent, smul_eq_mul, smul_eq_mul] at this
    exact mul_right_cancel₀ (size_pos hκ).ne' this
  have q2 : (√(1 + b ^ 2))⁻¹ / t = (√(1 + b' ^ 2))⁻¹ / t := (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 q1
  have q3 : (√(1 + b ^ 2))⁻¹ / t * b = (√(1 + b' ^ 2))⁻¹ / t * b' := by
    have hB' : Bᵀ ≠ 0 := fun hc => hB (transpose_eq_zero.1 hc)
    exact smul_left_injective ℝ hB' g2
  rw [q2] at q3
  exact mul_left_cancel₀ (by have := norm_pos b'; positivity) q3

end MNL
