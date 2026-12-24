import Typical

/-! **One good point.** If a closed set of proposed fits is met with probability bounded below, some
typical sample of rows and some auxiliary blocks give a proposed fit whose scores have the auxiliary
form up to a small error. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

/-- A mean moves along a measure preserving map. -/
theorem expect {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} {g : Ω → Ω'}
    (mp : MeasurePreserving g μ ν) {f : Ω' → ℝ} (hf : AEStronglyMeasurable f ν) : ∫ ω, f (g ω) ∂μ = ∫ x, f x ∂ν := by
  rw [← mp.map_eq] at hf ⊢
  exact (integral_map mp.measurable.aemeasurable hf).symm

/-- Most of the mass of a set lies over the points with large slices. -/
theorem fiber_large {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {W : Set (Ω × Ω')} (mW : MeasurableSet W) {c : ℝ} (c0 : 0 ≤ c) :
    (μ.prod ν).real W ≤ μ.real {x | c ≤ ν.real {y | (x, y) ∈ W}} + c := by
  have m1 : Measurable fun x => ν.real {y | (x, y) ∈ W} := (measurable_measure_prodMk_left (ν := ν) mW).ennreal_toReal
  have mA : MeasurableSet {x | c ≤ ν.real {y | (x, y) ∈ W}} := measurableSet_le measurable_const m1
  have b : ∀ x, ν.real {y | (x, y) ∈ W} ≤ 1 := fun x => measureReal_le_one
  have i1 : Integrable (fun x => ν.real {y | (x, y) ∈ W}) μ :=
    (integrable_const (1 : ℝ)).mono' m1.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact b x)
  have e : (μ.prod ν).real W = ∫ x, ν.real {y | (x, y) ∈ W} ∂μ := by
    rw [measureReal_def, Measure.prod_apply mW, ← integral_toReal (measurable_measure_prodMk_left mW).aemeasurable
      (Eventually.of_forall fun x => measure_lt_top _ _)]
    rfl
  have i2 : Integrable (fun x => {x | c ≤ ν.real {y | (x, y) ∈ W}}.indicator (fun _ => (1 : ℝ)) x) μ := (integrable_const _).indicator mA
  rw [e]
  calc ∫ x, ν.real {y | (x, y) ∈ W} ∂μ ≤ ∫ x, ({x | c ≤ ν.real {y | (x, y) ∈ W}}.indicator (fun _ => (1 : ℝ)) x + c) ∂μ := by
        refine integral_mono i1 (i2.add (integrable_const _)) fun x => ?_
        by_cases h : c ≤ ν.real {y | (x, y) ∈ W}
        · change _ ≤ {x | c ≤ ν.real {y | (x, y) ∈ W}}.indicator (fun _ => (1 : ℝ)) x + c
          rw [indicator_of_mem (show x ∈ {x | c ≤ ν.real {y | (x, y) ∈ W}} from h)]
          linarith [b x]
        · change _ ≤ {x | c ≤ ν.real {y | (x, y) ∈ W}}.indicator (fun _ => (1 : ℝ)) x + c
          rw [indicator_of_notMem (show x ∉ {x | c ≤ ν.real {y | (x, y) ∈ W}} from h)]
          linarith [not_le.1 h]
    _ = _ := by
        rw [integral_add i2 (integrable_const _), integral_indicator_const _ mA, integral_const, probReal_univ]
        simp

variable {s η κ : Type} [Fintype s] [DecidableEq s] [Fintype η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]

/-- Rows, coefficients of the features and of the marks, and scores. -/
abbrev Point (s η κ : Type) (n d : ℕ) := Rows η κ n × Matrix (Fin d) s ℝ × Matrix η s ℝ × Matrix (Fin n) s ℝ

/-- The data for which some proposed fit has the scores it claims. -/
def hits {n d : ℕ} (Bad : Set (Point s η κ n d)) : Set (Rows η κ n × Matrix (Fin n) (Fin d) ℝ) :=
  {x | ∃ (Q : Matrix (Fin d) s ℝ) (L : Matrix η s ℝ), (x.1, Q, L, x.2 * Q + marks x.1 * L) ∈ Bad}

theorem marks_cont {n : ℕ} : Continuous (marks (η := η) (κ := κ) (n := n)) :=
  continuous_matrix fun i j => (continuous_apply j).comp (continuous_fst.comp (continuous_apply i))

/-- The hitting event is closed. -/
theorem hits_closed {n d : ℕ} {Bad : Set (Point s η κ n d)} (hc : IsClosed Bad) {C : ℝ}
    (hb : ∀ p ∈ Bad, sqn p.2.1 ≤ C ^ 2 ∧ sqn p.2.2.1 ≤ C ^ 2) : IsClosed (hits Bad) := by
  have k : IsCompact ({Q : Matrix (Fin d) s ℝ | sqn Q ≤ C ^ 2} ×ˢ {L : Matrix η s ℝ | sqn L ≤ C ^ 2}) :=
    (compact_sqn (isClosed_le continuous_sqn continuous_const) fun _ h => h).prod (compact_sqn (isClosed_le continuous_sqn continuous_const) fun _ h => h)
  have c : Continuous fun z : (Rows η κ n × Matrix (Fin n) (Fin d) ℝ) × (Matrix (Fin d) s ℝ × Matrix η s ℝ) =>
      (z.1.1, z.2.1, z.2.2, z.1.2 * z.2.1 + marks z.1.1 * z.2.2) := by
    refine (continuous_fst.comp continuous_fst).prodMk ((continuous_fst.comp continuous_snd).prodMk ((continuous_snd.comp continuous_snd).prodMk ?_))
    exact ((continuous_snd.comp continuous_fst).matrix_mul (continuous_fst.comp continuous_snd)).add
      ((marks_cont.comp (continuous_fst.comp continuous_fst)).matrix_mul (continuous_snd.comp continuous_snd))
  have := isCompact_iff_compactSpace.1 k
  have e : hits Bad = Prod.fst '' {z : (Rows η κ n × Matrix (Fin n) (Fin d) ℝ) ×
      ({Q : Matrix (Fin d) s ℝ | sqn Q ≤ C ^ 2} ×ˢ {L : Matrix η s ℝ | sqn L ≤ C ^ 2} : Set (Matrix (Fin d) s ℝ × Matrix η s ℝ)) |
      (z.1.1, z.2.1.1, z.2.1.2, z.1.2 * z.2.1.1 + marks z.1.1 * z.2.1.2) ∈ Bad} := by
    ext x
    constructor
    · rintro ⟨Q, L, h⟩
      exact ⟨(x, ⟨(Q, L), hb _ h⟩), h, rfl⟩
    · rintro ⟨⟨x', ⟨⟨Q, L⟩, h1⟩⟩, h, rfl⟩
      exact ⟨Q, L, h⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ (hc.preimage (c.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))))

variable {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ]

/-- The marks have bounded average square. -/
theorem marks_prob (hρ : MemLp (fun b : Row η κ => b.1) 2 ρ) {n : ℕ} (hn : 0 < n) {M : ℝ} (M0 : 0 < M) :
    (Measure.pi fun _ : Fin n => ρ).real {τ | M * n ≤ sqn (marks τ)} ≤ (∫ b, len b.1 ∂ρ) / M := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : ∀ τ : Rows η κ n, sqn (marks τ) = ∑ i, len (τ i).1 := fun τ => by
    unfold sqn marks len dotProduct
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [of_apply, sq]
  have i1 : ∀ i, Integrable (fun τ : Rows η κ n => len (τ i).1) (Measure.pi fun _ : Fin n => ρ) := fun i =>
    (measurePreserving_eval (fun _ : Fin n => ρ) i).integrable_comp_of_integrable (len_int hρ).1
  have h := markov (μ := Measure.pi fun _ : Fin n => ρ) (f := fun τ : Rows η κ n => ∑ i, len (τ i).1) (fun τ => Finset.sum_nonneg fun i _ => len_nonneg _)
    (integrable_finsetSum _ fun i _ => i1 i) (mul_pos M0 n0)
  have e2 : ∀ i, ∫ τ : Rows η κ n, len (τ i).1 ∂(Measure.pi fun _ : Fin n => ρ) = ∫ b, len b.1 ∂ρ := fun i => by
    exact expect (measurePreserving_eval (fun _ : Fin n => ρ) i) (len_int hρ).1.1
  rw [integral_finsetSum _ fun i _ => i1 i] at h
  simp only [e2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  simp only [e]
  refine h.trans (le_of_eq ?_)
  field_simp

/-- **One good point.** -/
theorem pick (s : Type) [Fintype s] [DecidableEq s] (hρ : MemLp (fun b : Row η κ => b.1) 2 ρ) {c C Cd e : ℝ} (c0 : 0 < c) (C0 : 0 < C) (D0 : 0 < Cd) (e0 : 0 < e) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → Fintype.card s ≤ d → (d : ℝ) ≤ Cd * n → (side s ρ n d).real (odd ρ n d e) ≤ c / 16 →
      ∀ Bad : Set (Point s η κ n d), IsClosed Bad → (∀ p ∈ Bad, sqn p.2.1 ≤ C ^ 2 ∧ sqn p.2.2.1 ≤ C ^ 2 ∧ sqn p.2.2.2 ≤ C ^ 2 * n) →
        c ≤ (data ρ n d).real (hits Bad) →
        ∃ p ∈ Bad, ∃ q : Matrix (Fin n) s ℝ × Matrix (Fin d) s ℝ, ∃ U ∈ frames (Fin n) s, (p.1, q) ∉ odd ρ n d e ∧
          sqn (aux p.2.1 U q - (p.2.2.2 - marks p.1 * p.2.2.1)) ≤ e * n := by
  obtain ⟨m2, hm2⟩ : ∃ m : ℝ, m = ∫ b, len b.1 ∂ρ := ⟨_, rfl⟩
  have m20 : 0 ≤ m2 := hm2 ▸ integral_nonneg fun _ => len_nonneg _
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 8 * (m2 + 1) / c := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  have hM' : m2 / M ≤ c / 8 := by
    rw [hM, div_le_iff₀ (by positivity)]
    field_simp
    linarith
  obtain ⟨C', hC'⟩ : ∃ z : ℝ, z = C * (2 + M) := ⟨_, rfl⟩
  have C'0 : 0 < C' := by rw [hC']; positivity
  obtain ⟨k, k0, n₁, H⟩ := pair_frame s C'0 D0 (show 0 < min e (1 / 4) by positivity)
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (Real.log (2 / c) / k)
  refine ⟨max (max n₁ n₂) (max 1 (Fintype.card s)), fun n d hn hd hd' small Bad hc hb hP => ?_⟩
  have g1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have g2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have g3 : 1 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have g4 : Fintype.card s ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have n0 : (0 : ℝ) < n := by exact_mod_cast g3
  have cl := hits_closed hc fun p hp => ⟨(hb p hp).1, (hb p hp).2.1⟩
  let μ : Measure (Rows η κ n) := Measure.pi fun _ => ρ
  -- a sample of rows with three good properties
  obtain ⟨τ, h1, h2, h3⟩ : ∃ τ : Rows η κ n, c / 2 ≤ (gmat (Fin n) (Fin d)).real {X | (τ, X) ∈ hits Bad} ∧
      (two (Fin n) (Fin d) s).real {q | (τ, q) ∈ odd ρ n d e} < 1 / 2 ∧ sqn (marks τ) < M * n := by
    by_contra hcon
    push Not at hcon
    have a1 := fiber_large (μ := μ) (ν := gmat (Fin n) (Fin d)) cl.measurableSet (c := c / 2) (by positivity)
    have a2 := slices (μ := μ) (ν := two (Fin n) (Fin d) s) (odd_meas (s := s) (ρ := ρ) g3 e)
      (A := {τ | 1 / 2 ≤ (two (Fin n) (Fin d) s).real {q | (τ, q) ∈ odd ρ n d e}}) (c := 1 / 2) (by norm_num) fun x hx => hx
    have a3 := marks_prob (ρ := ρ) hρ (n := n) g3 M0
    have sub : {x | c / 2 ≤ (gmat (Fin n) (Fin d)).real {y | (x, y) ∈ hits Bad}} ⊆
        {τ | 1 / 2 ≤ (two (Fin n) (Fin d) s).real {q | (τ, q) ∈ odd ρ n d e}} ∪ {τ | M * n ≤ sqn (marks τ)} := fun x hx => by
      by_cases h : 1 / 2 ≤ (two (Fin n) (Fin d) s).real {q | (x, q) ∈ odd ρ n d e}
      · exact Or.inl h
      · exact Or.inr (hcon x hx (not_le.1 h))
    have a4 := (measureReal_mono (μ := μ) sub).trans (measureReal_union_le _ _)
    have small' : (μ.prod (two (Fin n) (Fin d) s)).real (odd ρ n d e) ≤ c / 16 := small
    have hP' : c ≤ (μ.prod (gmat (Fin n) (Fin d))).real (hits Bad) := hP
    have a3' : μ.real {τ | M * n ≤ sqn (marks τ)} ≤ c / 8 := by
      refine a3.trans ?_
      rw [← hm2]
      exact hM'
    linarith
  -- the proposed pairs over these rows
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Set (Matrix (Fin d) s ℝ × Matrix (Fin n) s ℝ),
      Ω = (fun z : Matrix (Fin d) s ℝ × Matrix η s ℝ × Matrix (Fin n) s ℝ => (z.1, z.2.2 - marks τ * z.2.1)) '' {z | (τ, z) ∈ Bad} := ⟨_, rfl⟩
  have kΩ : IsCompact Ω := by
    rw [hΩ]
    have k1 : IsCompact ({Q : Matrix (Fin d) s ℝ | sqn Q ≤ C ^ 2} ×ˢ ({L : Matrix η s ℝ | sqn L ≤ C ^ 2} ×ˢ {Y : Matrix (Fin n) s ℝ | sqn Y ≤ C ^ 2 * n})) :=
      (compact_sqn (isClosed_le continuous_sqn continuous_const) fun _ h => h).prod
        ((compact_sqn (isClosed_le continuous_sqn continuous_const) fun _ h => h).prod (compact_sqn (isClosed_le continuous_sqn continuous_const) fun _ h => h))
    refine (k1.of_isClosed_subset (hc.preimage (continuous_const.prodMk continuous_id)) fun z hz => ?_).image ?_
    · obtain ⟨b1, b2, b3⟩ := hb _ hz
      exact ⟨b1, b2, b3⟩
    · exact continuous_fst.prodMk ((continuous_snd.comp continuous_snd).sub (continuous_const.matrix_mul (continuous_fst.comp continuous_snd)))
  have bΩ : ∀ p ∈ Ω, sqn p.1 ≤ C' ^ 2 ∧ sqn p.2 ≤ C' ^ 2 * Fintype.card (Fin n) := by
    rw [hΩ]
    rintro _ ⟨⟨Q, L, Y⟩, hz, rfl⟩
    obtain ⟨b1, b2, b3⟩ := hb _ hz
    have b1 : sqn Q ≤ C ^ 2 := b1
    have b2 : sqn L ≤ C ^ 2 := b2
    have b3 : sqn Y ≤ C ^ 2 * n := b3
    have c1 : C ^ 2 ≤ C' ^ 2 := by
      rw [hC', mul_pow]
      exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
    refine ⟨b1.trans c1, ?_⟩
    rw [Fintype.card_fin]
    have t1 : sqn (marks τ * L) ≤ M * n * C ^ 2 := (sqn_mul _ _).trans (mul_le_mul h3.le b2 (sqn_nonneg _) (by positivity))
    have t2 := sqn_three Y (-(marks τ * L)) 0
    rw [add_zero, ← sub_eq_add_neg, sqn_neg, sqn_zero, add_zero] at t2
    refine t2.trans ?_
    rw [hC']
    have : 3 * (C ^ 2 * n + M * n * C ^ 2) ≤ (C * (2 + M)) ^ 2 * n := by
      have : (C * (2 + M)) ^ 2 * n = C ^ 2 * n * (4 + 4 * M + M ^ 2) := by ring
      rw [this]
      have p : 0 < C ^ 2 * n := by positivity
      nlinarith [mul_pos p M0, mul_nonneg p.le (sq_nonneg M)]
    linarith
  have ex : Real.exp (-(k * Fintype.card (Fin n))) ≤ (gmat (Fin n) (Fin d)).real {X | ∃ p ∈ Ω, sqn (X * p.1 - p.2) ≤ k ^ 2 * Fintype.card (Fin n)} := by
    rw [Fintype.card_fin]
    have l1 : Real.exp (-(k * n)) ≤ c / 2 := by
      have : Real.log (2 / c) ≤ k * n := by
        have := hn₂.trans (show (n₂ : ℝ) ≤ n by exact_mod_cast g2)
        rw [div_le_iff₀ k0] at this
        linarith
      rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_exp]
      have e1 : Real.log (c / 2) = -Real.log (2 / c) := by rw [← Real.log_inv, inv_div]
      rw [e1]
      linarith
    refine l1.trans (h1.trans (measureReal_mono ?_))
    rintro X ⟨Q, L, h⟩
    refine ⟨(Q, X * Q), ?_, ?_⟩
    · rw [hΩ]
      refine ⟨(Q, L, X * Q + marks τ * L), h, ?_⟩
      simp
    · simp only [sub_self, sqn_zero]
      positivity
  have g := H (Fin n) (Fin d) (by simpa using g1) (by simpa using g4) (by simpa using hd) (by simpa using hd') Ω kΩ bΩ ex
  obtain ⟨q, q1, q2⟩ : ∃ q, (∃ p ∈ Ω, ∃ U ∈ frames (Fin n) s, sqn (aux p.1 U q - p.2) ≤ min e (1 / 4) * Fintype.card (Fin n)) ∧ (τ, q) ∉ odd ρ n d e := by
    by_contra hcon
    push Not at hcon
    have cover : (univ : Set (Matrix (Fin n) s ℝ × Matrix (Fin d) s ℝ)) ⊆
        {q | ¬∃ p ∈ Ω, ∃ U ∈ frames (Fin n) s, sqn (aux p.1 U q - p.2) ≤ min e (1 / 4) * Fintype.card (Fin n)} ∪ {q | (τ, q) ∈ odd ρ n d e} := fun q _ => by
      by_cases h : ∃ p ∈ Ω, ∃ U ∈ frames (Fin n) s, sqn (aux p.1 U q - p.2) ≤ min e (1 / 4) * Fintype.card (Fin n)
      · obtain ⟨p, hp, U, hU, h⟩ := h
        exact Or.inr (hcon q ⟨p, hp, U, hU, h⟩)
      · exact Or.inl h
    have t := (measureReal_mono (μ := two (Fin n) (Fin d) s) cover).trans (measureReal_union_le _ _)
    rw [probReal_univ] at t
    have : min e (1 / 4) ≤ 1 / 4 := min_le_right _ _
    linarith
  obtain ⟨p, hp, U, hU, h⟩ := q1
  rw [hΩ] at hp
  obtain ⟨⟨Q, L, Y⟩, hz, rfl⟩ := hp
  refine ⟨(τ, Q, L, Y), hz, q, U, hU, q2, h.trans ?_⟩
  rw [Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (min_le_left _ _) n0.le

end MNL
