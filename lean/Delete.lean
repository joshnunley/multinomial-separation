import Least

/-! **One deleted row.** The probability that a minimizer near the population witness leaves a given row
without tight comparisons is at most the probability that a fresh score keeps its margins, up to a small error. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

/-- Rearranging a product of four probability spaces. -/
theorem shuffle {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure X) (ν : Measure Y) (σ : Measure Z) (τ : Measure W) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ] [IsProbabilityMeasure τ] :
    MeasurePreserving (fun x : (X × Y) × (Z × W) => ((x.1.2, x.2.2), (x.2.1, x.1.1))) ((μ.prod ν).prod (σ.prod τ)) ((ν.prod τ).prod (σ.prod μ)) := by
  have a1 : MeasurePreserving (fun x : (X × Y) × (Z × W) => ((x.1.2, x.1.1), (x.2.2, x.2.1))) ((μ.prod ν).prod (σ.prod τ)) ((ν.prod μ).prod (τ.prod σ)) :=
    Measure.measurePreserving_swap.prod Measure.measurePreserving_swap
  have a2 : MeasurePreserving (fun x : (Y × X) × (W × Z) => (x.1.1, (x.1.2, x.2))) ((ν.prod μ).prod (τ.prod σ)) (ν.prod (μ.prod (τ.prod σ))) :=
    measurePreserving_prodAssoc ν μ (τ.prod σ)
  have b1 : MeasurePreserving (fun x : X × (W × Z) => ((x.1, x.2.1), x.2.2)) (μ.prod (τ.prod σ)) ((μ.prod τ).prod σ) :=
    (measurePreserving_prodAssoc μ τ σ).symm
  have b2 : MeasurePreserving (fun x : X × (W × Z) => (x.2, x.1)) (μ.prod (τ.prod σ)) ((τ.prod σ).prod μ) := Measure.measurePreserving_swap
  have b3 : MeasurePreserving (fun x : (W × Z) × X => (x.1.1, (x.1.2, x.2))) ((τ.prod σ).prod μ) (τ.prod (σ.prod μ)) := measurePreserving_prodAssoc τ σ μ
  have a3 : MeasurePreserving (fun x : Y × (X × (W × Z)) => (x.1, (x.2.2.1, (x.2.2.2, x.2.1)))) (ν.prod (μ.prod (τ.prod σ))) (ν.prod (τ.prod (σ.prod μ))) :=
    (MeasurePreserving.id ν).prod (b3.comp b2)
  have a4 : MeasurePreserving (fun x : Y × (W × (Z × X)) => ((x.1, x.2.1), x.2.2)) (ν.prod (τ.prod (σ.prod μ))) ((ν.prod τ).prod (σ.prod μ)) :=
    (measurePreserving_prodAssoc ν τ (σ.prod μ)).symm
  exact a4.comp (a3.comp (a2.comp a1))

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ} {r : (κ → ℝ) × Row η κ → κ → ℝ} {n d : ℕ}

/-- The remaining sample and the deleted row are independent. -/
theorem peel (i : Fin (n + 1)) : MeasurePreserving (fun x : Sample η κ (n + 1) d => (erase i x, (x.2 i, x.1 i))) (data ρ (n + 1) d) ((data ρ n d).prod ((gv (Fin d)).prod ρ)) := by
  have p1 := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ρ) i
  have p2 := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gv (Fin d)) i
  exact (shuffle ρ (Measure.pi fun _ : Fin n => ρ) (gv (Fin d)) (Measure.pi fun _ : Fin n => gv (Fin d))).comp (p1.prod p2)

/-- Projection along a compact set. -/
theorem proj_closed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K) {F : Set (X × Y)} (hF : IsClosed F) :
    IsClosed {x | ∃ y ∈ K, (x, y) ∈ F} := by
  have := isCompact_iff_compactSpace.1 hK
  have e : {x | ∃ y ∈ K, (x, y) ∈ F} = Prod.fst '' {z : X × K | (z.1, (z.2 : Y)) ∈ F} := by
    ext x
    constructor
    · rintro ⟨y, h1, h2⟩; exact ⟨(x, ⟨y, h1⟩), h2, rfl⟩
    · rintro ⟨⟨x', ⟨y, h1⟩⟩, h2, rfl⟩; exact ⟨y, h1, h2⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ (hF.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

/-- Scores that keep unit margins after a small change of the mark coefficients. -/
def almost (θ : ℝ) : Set ((κ → ℝ) × Row η κ) := {p | ∃ M ∈ {M : Matrix η κ ℝ | sqn M ≤ θ}, Keeps (even κ 1) p.2.2 (p.1 + Mᵀ *ᵥ p.2.1)}

theorem box_compact {ι τ : Type} [Fintype ι] [Fintype τ] (θ : ℝ) : IsCompact {M : Matrix ι τ ℝ | sqn M ≤ θ} :=
  compact_sqn (isClosed_le continuous_sqn continuous_const) (b := θ) fun _ h => h

theorem almost_closed (θ : ℝ) : IsClosed (almost (η := η) (κ := κ) θ) := by
  refine proj_closed (F := {z : ((κ → ℝ) × Row η κ) × Matrix η κ ℝ | Keeps (even κ 1) z.1.2.2 (z.1.1 + z.2ᵀ *ᵥ z.1.2.1)}) (box_compact θ) ?_
  have c : Continuous fun z : ((κ → ℝ) × Row η κ) × Matrix η κ ℝ => (z.1.2, z.1.1 + z.2ᵀ *ᵥ z.1.2.1) :=
    (continuous_snd.comp continuous_fst).prodMk ((continuous_fst.comp continuous_fst).add
      (continuous_snd.matrix_transpose.matrix_mulVec (continuous_fst.comp (continuous_snd.comp continuous_fst))))
  exact (keeps_joint (even κ 1)).preimage c

theorem almost_limit : ⋂ n : ℕ, almost (η := η) (κ := κ) (1 / ((n : ℝ) + 1)) = {p | Keeps (even κ 1) p.2.2 p.1} := by
  ext p
  constructor
  · intro h
    choose M h1 h2 using mem_iInter.1 h
    have z : Tendsto M atTop (𝓝 0) := by
      refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
      have l0 : Tendsto (fun n : ℕ => √(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have := (Real.continuous_sqrt.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
        rwa [Real.sqrt_zero] at this
      refine squeeze_zero_norm (fun n => ?_) l0
      rw [Real.norm_eq_abs]
      refine Real.abs_le_sqrt (le_trans ?_ (h1 n))
      unfold sqn
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, M n i j ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      exact Finset.single_le_sum (f := fun j => M n i j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have c : Continuous fun M : Matrix η κ ℝ => p.1 + Mᵀ *ᵥ p.2.1 := continuous_const.add (continuous_id.matrix_transpose.matrix_mulVec continuous_const)
    have l := (c.tendsto 0).comp z
    rw [transpose_zero, zero_mulVec, add_zero] at l
    exact (keeps_closed (even κ 1) p.2.2).mem_of_tendsto l (Eventually.of_forall h2)
  · intro h
    refine mem_iInter.2 fun n => ⟨0, ?_, ?_⟩
    · have : sqn (0 : Matrix η κ ℝ) = 0 := by simp [sqn]
      change sqn (0 : Matrix η κ ℝ) ≤ _
      rw [this]; positivity
    · rw [transpose_zero, zero_mulVec, add_zero]; exact h

theorem fresh_prob : IsProbabilityMeasure (freshLimit ρ A L) :=
  Measure.isProbabilityMeasure_map (coded_meas.comp ((plain_meas A L).prodMk measurable_snd)).aemeasurable

theorem fresh_two (h2 : MemLp (fun b : Row η κ => b.1) 2 ρ) : MemLp (fun x => x) 2 (freshLimit ρ A L) := by
  have m := coded_meas.comp ((plain_meas A L).prodMk measurable_snd)
  refine (memLp_map_measure_iff (g := fun x : Fin (dims κ η κ) → ℝ => x) measurable_id.aestronglyMeasurable m.aemeasurable).2 ?_
  exact code_two (f := fun ω : (κ → ℝ) × Row η κ => (plain A L ω, ω.2)) ((plain_meas A L).prodMk measurable_snd) (plain_two h2 A L) (base_two (s := κ) h2).2

/-- **A fresh row** passes a classifier with nearly the right parameters with at most the limiting probability. -/
theorem slice_bound (h2 : MemLp (fun b : Row η κ => b.1) 2 ρ) (psd : A.PosSemidef) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ ∀ (d : ℕ) (Q : Matrix (Fin d) κ ℝ), sqn (Qᵀ * Q - A) ≤ e →
      ((gv (Fin d)).prod ρ).real {w | ∃ L' : Matrix η κ ℝ, sqn (L' - L) ≤ e ∧ Keeps (even κ 1) w.2.2 (Qᵀ *ᵥ w.1 + L'ᵀ *ᵥ w.2.1)} ≤
        (base κ ρ).real {ω | Keeps (even κ 1) ω.2.2 (plain A L ω)} + ε := by
  have mp : Measurable fun ω : (κ → ℝ) × Row η κ => (plain A L ω, ω.2) := (plain_meas A L).prodMk measurable_snd
  have an : Antitone fun n : ℕ => almost (η := η) (κ := κ) (1 / ((n : ℝ) + 1)) := fun i j hij p hp => by
    obtain ⟨M, h1, h2⟩ := hp
    exact ⟨M, le_trans (show sqn M ≤ _ from h1) (one_div_le_one_div_of_le (by positivity) (by gcongr)), h2⟩
  have lim : Tendsto (fun n : ℕ => (base κ ρ).real {ω | (plain A L ω, ω.2) ∈ almost (η := η) (κ := κ) (1 / ((n : ℝ) + 1))}) atTop (𝓝 ((base κ ρ).real {ω | Keeps (even κ 1) ω.2.2 (plain A L ω)})) := by
    have t := tendsto_measure_iInter_atTop (μ := base κ ρ) (s := fun n : ℕ => (fun ω : (κ → ℝ) × Row η κ => (plain A L ω, ω.2)) ⁻¹' almost (1 / ((n : ℝ) + 1)))
      (fun n => (mp (almost_closed _).measurableSet).nullMeasurableSet) (fun i j hij => preimage_mono (an hij)) ⟨0, measure_ne_top _ _⟩
    rw [← preimage_iInter, almost_limit] at t
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp t
  obtain ⟨p, hp0⟩ : ∃ p, p = (base κ ρ).real {ω : (κ → ℝ) × Row η κ | Keeps (even κ 1) ω.2.2 (plain A L ω)} := ⟨_, rfl⟩
  rw [← hp0] at lim ⊢
  obtain ⟨k, hk⟩ := (lim.eventually_lt_const (show p < p + ε / 2 by linarith)).exists
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / ((k : ℝ) + 1) := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; positivity
  rw [← hθ] at hk
  have cW : IsClosed (code '' almost (η := η) (κ := κ) θ) := code_closed.isClosedMap _ (almost_closed θ)
  have hp := fresh_prob (ρ := ρ) (A := A) (L := L)
  obtain ⟨e₁, e₁0, h₁⟩ := closed_near (fresh_two (A := A) (L := L) h2) cW (half_pos ε0)
  obtain ⟨e₂, e₂0, h₂⟩ := fresh_near (L := L) h2 psd (half_pos e₁0)
  refine ⟨min (e₂ / 2) θ, lt_min (half_pos e₂0) θ0, fun d Q hQ => ?_⟩
  have pQ : (Qᵀ * Q).PosSemidef := by simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self Q
  have s0 : sqn (L - L) < e₂ := by rw [sub_self]; simpa [sqn] using e₂0
  have w := h₂ (Qᵀ * Q) L pQ (hQ.trans_lt ((min_le_left _ _).trans_lt (half_lt_self e₂0))) s0
  have pr := fresh_prob (ρ := ρ) (A := Qᵀ * Q) (L := L)
  have b := h₁ (freshLimit ρ (Qᵀ * Q) L) pr (fresh_two h2) (w.trans_lt ((ENNReal.ofReal_lt_ofReal_iff e₁0).2 (half_lt_self e₁0)))
  have mQ : Measurable fun w : (Fin d → ℝ) × Row η κ => code (Qᵀ *ᵥ w.1 + Lᵀ *ᵥ w.2.1, w.2) :=
    coded_meas.comp ((((mulVec_cont _).measurable.comp measurable_fst).add ((mulVec_cont _).measurable.comp (measurable_fst.comp measurable_snd))).prodMk measurable_snd)
  have e1 : (freshLimit ρ A L).real (code '' almost (η := η) (κ := κ) θ) = (base κ ρ).real {ω | (plain A L ω, ω.2) ∈ almost (η := η) (κ := κ) θ} := by
    have mm : Measurable fun ω : (κ → ℝ) × Row η κ => code (plain A L ω, ω.2) := coded_meas.comp mp
    change ((base κ ρ).map fun ω => code (plain A L ω, ω.2)).real _ = _
    rw [map_measureReal_apply mm cW.measurableSet]
    congr 1
    ext ω
    exact code_inj.mem_set_image
  rw [e1, ← fresh_eq] at b
  unfold fresh at b
  rw [map_measureReal_apply mQ cW.measurableSet] at b
  refine (measureReal_mono ?_).trans (b.trans (by linarith))
  rintro w ⟨L', g1, g2⟩
  refine ⟨(Qᵀ *ᵥ w.1 + Lᵀ *ᵥ w.2.1, w.2), ⟨L' - L, g1.trans (min_le_right _ _), ?_⟩, rfl⟩
  have e : Qᵀ *ᵥ w.1 + Lᵀ *ᵥ w.2.1 + (L' - L)ᵀ *ᵥ w.2.1 = Qᵀ *ᵥ w.1 + L'ᵀ *ᵥ w.2.1 := by
    rw [transpose_sub, sub_mulVec]; abel
  change Keeps (even κ 1) w.2.2 (Qᵀ *ᵥ w.1 + Lᵀ *ᵥ w.2.1 + (L' - L)ᵀ *ᵥ w.2.1)
  rwa [e]

theorem least_meas : Measurable fun x : Sample η κ n d => leastCost o x := by
  refine measurable_of_Iio fun a => ?_
  have e : (fun x : Sample η κ n d => leastCost o x) ⁻¹' Iio a = ⋃ R : ℕ, ⋃ c : ℚ, ⋃ (_ : ENNReal.ofReal c < a),
      {x | ∃ y ∈ {Q : Matrix (Fin d) κ ℝ | sqn Q ≤ R} ×ˢ {L : Matrix η κ ℝ | sqn L ≤ R}, (x, y) ∈
        {z : Sample η κ n d × (Matrix (Fin d) κ ℝ × Matrix η κ ℝ) | Holds (even κ 1) z.1 z.2.1 z.2.2 ∧ charge o z.2.1 z.2.2 ≤ c}} := by
    ext x
    simp only [mem_preimage, mem_Iio, mem_iUnion, exists_prop]
    rw [leastCost_lt]
    constructor
    · rintro ⟨Q, L, h1, h2⟩
      obtain ⟨R, hR⟩ := exists_nat_ge (max (sqn Q) (sqn L))
      obtain ⟨c, hc1, hc2⟩ : ∃ c : ℚ, charge o Q L < c ∧ ENNReal.ofReal c < a := by
        obtain ⟨b, b1, b2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h2
        have b0 : charge o Q L < b := (ENNReal.ofReal_lt_coe_iff (add_nonneg (sqn_nonneg _) (pen_nonneg o L))).1 b1
        obtain ⟨c, c1, c2⟩ := exists_rat_btwn b0
        refine ⟨c, c1, lt_of_le_of_lt ?_ b2⟩
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal c2.le
      exact ⟨R, c, hc2, (Q, L), ⟨(le_max_left _ _).trans hR, (le_max_right _ _).trans hR⟩, h1, hc1.le⟩
    · rintro ⟨R, c, h1, ⟨Q, L⟩, -, h2, h3⟩
      exact ⟨Q, L, h2, (ENNReal.ofReal_le_ofReal h3).trans_lt h1⟩
  rw [e]
  refine MeasurableSet.iUnion fun R => MeasurableSet.iUnion fun c => MeasurableSet.iUnion fun _ => (proj_closed ((box_compact _).prod (box_compact _)) ?_).measurableSet
  have c0 : Continuous fun z : Sample η κ n d × (Matrix (Fin d) κ ℝ × Matrix η κ ℝ) => (z.1.1, z.2.1, z.2.2, scores z.1 z.2.1 z.2.2) :=
    (continuous_fst.comp continuous_fst).prodMk ((continuous_fst.comp continuous_snd).prodMk ((continuous_snd.comp continuous_snd).prodMk
      (((continuous_snd.comp continuous_fst).matrix_mul (continuous_fst.comp continuous_snd)).add
        ((marks_cont.comp (continuous_fst.comp continuous_fst)).matrix_mul (continuous_snd.comp continuous_snd)))))
  have := (offers_closed o (even κ 1) c n d).preimage c0
  convert this using 1
  ext z
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.flatQ, h1.flatL, h1.keep, h2⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩

/-- Coefficients with parameters near those of the witness. -/
def around (d : ℕ) (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) (e : ℝ) : Set (Matrix (Fin d) κ ℝ × Matrix η κ ℝ) := {y | sqn (y.1ᵀ * y.1 - A) ≤ e ∧ sqn (y.2 - L) ≤ e}

theorem around_compact (d : ℕ) (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) (e : ℝ) : IsCompact (around d A L e) := by
  have c1 : Continuous fun y : Matrix (Fin d) κ ℝ × Matrix η κ ℝ => y.1ᵀ * y.1 := continuous_fst.matrix_transpose.matrix_mul continuous_fst
  have cl : IsClosed (around d A L e) :=
    (isClosed_le (continuous_sqn.comp (c1.sub continuous_const)) continuous_const).inter (isClosed_le (continuous_sqn.comp (continuous_snd.sub continuous_const)) continuous_const)
  have k1 : IsCompact {M : Matrix κ κ ℝ | sqn (M - A) ≤ e} := by
    have : IsCompact ((fun M => M + A) '' {M : Matrix κ κ ℝ | sqn M ≤ e}) := (box_compact e).image (continuous_id.add continuous_const)
    refine this.of_isClosed_subset (isClosed_le (continuous_sqn.comp (continuous_id.sub continuous_const)) continuous_const) fun M hM => ⟨M - A, hM, sub_add_cancel _ _⟩
  have k2 : IsCompact {M : Matrix η κ ℝ | sqn (M - L) ≤ e} := by
    have : IsCompact ((fun M => M + L) '' {M : Matrix η κ ℝ | sqn M ≤ e}) := (box_compact e).image (continuous_id.add continuous_const)
    refine this.of_isClosed_subset (isClosed_le (continuous_sqn.comp (continuous_id.sub continuous_const)) continuous_const) fun M hM => ⟨M - L, hM, sub_add_cancel _ _⟩
  obtain ⟨C, hC⟩ := (k1.image (f := Matrix.trace) (continuous_id.matrix_trace)).bddAbove
  refine ((box_compact C).prod k2).of_isClosed_subset cl fun y hy => ⟨?_, hy.2⟩
  change sqn y.1 ≤ C
  rw [sqn_trace]
  exact hC ⟨_, hy.1, rfl⟩

/-- Pairs of a sample and a row that some near minimizer of the sample passes. -/
def passers (o : Option η) (n d : ℕ) (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) (e : ℝ) : Set (Sample η κ n d × ((Fin d → ℝ) × Row η κ)) :=
  {z | leastCost o z.1 < ⊤ ∧ ∀ c : ℚ, leastCost o z.1 < ENNReal.ofReal c → ∃ y ∈ around d A L e, (z, y) ∈
    {q : (Sample η κ n d × ((Fin d → ℝ) × Row η κ)) × (Matrix (Fin d) κ ℝ × Matrix η κ ℝ) |
      (q.1.1.1, q.2.1, q.2.2, scores q.1.1 q.2.1 q.2.2) ∈ offers o (even κ 1) c n d ∧ Keeps (even κ 1) q.1.2.2.2 (q.2.1ᵀ *ᵥ q.1.2.1 + q.2.2ᵀ *ᵥ q.1.2.2.1)}}

theorem passers_meas (e : ℝ) : MeasurableSet (passers o n d A L e) := by
  have m1 : Measurable fun z : Sample η κ n d × ((Fin d → ℝ) × Row η κ) => leastCost o z.1 := least_meas.comp measurable_fst
  have e0 : passers o n d A L e = {z | leastCost o z.1 < ⊤} ∩ ⋂ c : ℚ, ({z | ¬leastCost o z.1 < ENNReal.ofReal c} ∪ {z | ∃ y ∈ around d A L e, (z, y) ∈
    {q : (Sample η κ n d × ((Fin d → ℝ) × Row η κ)) × (Matrix (Fin d) κ ℝ × Matrix η κ ℝ) |
      (q.1.1.1, q.2.1, q.2.2, scores q.1.1 q.2.1 q.2.2) ∈ offers o (even κ 1) c n d ∧ Keeps (even κ 1) q.1.2.2.2 (q.2.1ᵀ *ᵥ q.1.2.1 + q.2.2ᵀ *ᵥ q.1.2.2.1)}}) := by
    ext z
    simp only [passers, mem_inter_iff, mem_iInter, mem_union, mem_ofPred_eq, imp_iff_not_or]
  rw [e0]
  refine (measurableSet_lt m1 measurable_const).inter (MeasurableSet.iInter fun c => ((measurableSet_lt m1 measurable_const).compl).union (proj_closed (around_compact d A L e) ?_).measurableSet)
  have c0 : Continuous fun q : (Sample η κ n d × ((Fin d → ℝ) × Row η κ)) × (Matrix (Fin d) κ ℝ × Matrix η κ ℝ) => (q.1.1.1, q.2.1, q.2.2, scores q.1.1 q.2.1 q.2.2) := by
    have x1 : Continuous fun q : (Sample η κ n d × ((Fin d → ℝ) × Row η κ)) × (Matrix (Fin d) κ ℝ × Matrix η κ ℝ) => q.1.1 := continuous_fst.comp continuous_fst
    have y1 : Continuous fun q : (Sample η κ n d × ((Fin d → ℝ) × Row η κ)) × (Matrix (Fin d) κ ℝ × Matrix η κ ℝ) => q.2.1 := continuous_fst.comp continuous_snd
    have y2 : Continuous fun q : (Sample η κ n d × ((Fin d → ℝ) × Row η κ)) × (Matrix (Fin d) κ ℝ × Matrix η κ ℝ) => q.2.2 := continuous_snd.comp continuous_snd
    exact (continuous_fst.comp x1).prodMk (y1.prodMk (y2.prodMk (((continuous_snd.comp x1).matrix_mul y1).add ((marks_cont.comp (continuous_fst.comp x1)).matrix_mul y2))))
  have c1 : Continuous fun q : (Sample η κ n d × ((Fin d → ℝ) × Row η κ)) × (Matrix (Fin d) κ ℝ × Matrix η κ ℝ) =>
      (q.1.2.2, q.2.1ᵀ *ᵥ q.1.2.1 + q.2.2ᵀ *ᵥ q.1.2.2.1) := by
    have w1 : Continuous fun q : (Sample η κ n d × ((Fin d → ℝ) × Row η κ)) × (Matrix (Fin d) κ ℝ × Matrix η κ ℝ) => q.1.2 := continuous_snd.comp continuous_fst
    exact (continuous_snd.comp w1).prodMk (((continuous_fst.comp continuous_snd).matrix_transpose.matrix_mulVec (continuous_fst.comp w1)).add
      ((continuous_snd.comp continuous_snd).matrix_transpose.matrix_mulVec (continuous_fst.comp (continuous_snd.comp w1))))
  exact ((offers_closed o (even κ 1) c n d).preimage c0).inter ((keeps_joint (even κ 1)).preimage c1)

theorem passers_mem {e : ℝ} {x : Sample η κ n d} {w : (Fin d → ℝ) × Row η κ} {Q : Matrix (Fin d) κ ℝ} {L' : Matrix η κ ℝ} (h : Exact o x Q L') (hy : (Q, L') ∈ around d A L e)
    (hw : Keeps (even κ 1) w.2.2 (Qᵀ *ᵥ w.1 + L'ᵀ *ᵥ w.2.1)) : (x, w) ∈ passers o n d A L e := by
  have hl := h.least
  refine ⟨by change leastCost o x < ⊤; rw [hl]; exact ENNReal.ofReal_lt_top, fun c hc => ⟨(Q, L'), hy, ⟨h.1.flatQ, h.1.flatL, h.1.keep, ?_⟩, hw⟩⟩
  have hc : leastCost o x < ENNReal.ofReal c := hc
  rw [hl] at hc
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (add_nonneg (sqn_nonneg _) (pen_nonneg o L'))).1 hc).le

/-- The converse, by compactness. -/
theorem passers_exact {e : ℝ} {x : Sample η κ n d} {w : (Fin d → ℝ) × Row η κ} (h : (x, w) ∈ passers o n d A L e) :
    ∃ Q L', Exact o x Q L' ∧ (Q, L') ∈ around d A L e ∧ Keeps (even κ 1) w.2.2 (Qᵀ *ᵥ w.1 + L'ᵀ *ᵥ w.2.1) := by
  obtain ⟨h1, h2⟩ := h
  have h1 : leastCost o x < ⊤ := h1
  obtain ⟨v, hv⟩ : ∃ v, v = (leastCost o x).toReal := ⟨_, rfl⟩
  have v0 : 0 ≤ v := hv ▸ ENNReal.toReal_nonneg
  have ev : leastCost o x = ENNReal.ofReal v := by rw [hv, ENNReal.ofReal_toReal h1.ne]
  choose c c1 c2 using fun k : ℕ => exists_rat_btwn (show v < v + 1 / ((k : ℝ) + 1) by linarith [show 0 < 1 / ((k : ℝ) + 1) by positivity])
  choose y y1 y2 using fun k : ℕ => h2 (c k) (by
    change leastCost o x < _
    rw [ev]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg v0).2 (c1 k))
  obtain ⟨y0, m0, φ, hφ, lim⟩ := (around_compact d A L e).tendsto_subseq y1
  have p1 : Continuous fun q : Matrix (Fin d) κ ℝ × Matrix η κ ℝ => q.1 := continuous_fst
  have p2 : Continuous fun q : Matrix (Fin d) κ ℝ × Matrix η κ ℝ => q.2 := continuous_snd
  have cc : Continuous fun q : Matrix (Fin d) κ ℝ × Matrix η κ ℝ => charge o q.1 q.2 := (continuous_sqn.comp p1).add (continuous_sqn.comp ((paid_cont o).comp p2))
  have ch : charge o y0.1 y0.2 ≤ v := by
    have l1 := (cc.tendsto y0).comp lim
    have l2 : Tendsto (fun k => v + 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 (v + 0)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_add v
    rw [add_zero] at l2
    exact le_of_tendsto_of_tendsto' l1 l2 fun k => ((y2 (φ k)).1.2.2.2).trans (c2 (φ k)).le
  have f1 : IsClosed {q : Matrix (Fin d) κ ℝ × Matrix η κ ℝ | Flat q.1} := isClosed_eq (p1.matrix_mulVec continuous_const) continuous_const
  have f2 : IsClosed {q : Matrix (Fin d) κ ℝ × Matrix η κ ℝ | Flat q.2} := isClosed_eq (p2.matrix_mulVec continuous_const) continuous_const
  have f3 : ∀ i, IsClosed {q : Matrix (Fin d) κ ℝ × Matrix η κ ℝ | Keeps (even κ 1) (x.1 i).2 (scores x q.1 q.2 i)} := fun i =>
    (keeps_closed (even κ 1) (x.1 i).2).preimage ((continuous_apply i).comp ((continuous_const.matrix_mul p1).add (continuous_const.matrix_mul p2)))
  have f4 : IsClosed {q : Matrix (Fin d) κ ℝ × Matrix η κ ℝ | Keeps (even κ 1) w.2.2 (q.1ᵀ *ᵥ w.1 + q.2ᵀ *ᵥ w.2.1)} :=
    (keeps_closed (even κ 1) w.2.2).preimage ((p1.matrix_transpose.matrix_mulVec continuous_const).add (p2.matrix_transpose.matrix_mulVec continuous_const))
  refine ⟨y0.1, y0.2, ⟨⟨?_, ?_, fun i => ?_⟩, fun Q' L' h' => ch.trans ?_⟩, m0, ?_⟩
  · exact f1.mem_of_tendsto lim (Eventually.of_forall fun k => (y2 (φ k)).1.1)
  · exact f2.mem_of_tendsto lim (Eventually.of_forall fun k => (y2 (φ k)).1.2.1)
  · exact (f3 i).mem_of_tendsto lim (Eventually.of_forall fun k => (y2 (φ k)).1.2.2.1 i)
  · have : leastCost o x ≤ ENNReal.ofReal (charge o Q' L') := iInf_le_of_le Q' (iInf_le_of_le L' (iInf_le _ h'))
    rw [ev] at this
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (sqn_nonneg _) (pen_nonneg o L'))).1 this
  · exact f4.mem_of_tendsto lim (Eventually.of_forall fun k => (y2 (φ k)).2)

/-- **A deleted row.** The event that some near minimizer of the other rows passes it. -/
theorem deleted_bound (h2 : MemLp (fun b : Row η κ => b.1) 2 ρ) (psd : A.PosSemidef) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ ∀ (o : Option η) (n d : ℕ), ((data ρ n d).prod ((gv (Fin d)).prod ρ)).real (passers o n d A L e) ≤
        (base κ ρ).real {ω | Keeps (even κ 1) ω.2.2 (plain A L ω)} + ε := by
  obtain ⟨e, e0, he⟩ := slice_bound (L := L) h2 psd ε0
  refine ⟨e, e0, fun o n d => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (base κ ρ).real {ω : (κ → ℝ) × Row η κ | Keeps (even κ 1) ω.2.2 (plain A L ω)} + ε := ⟨_, rfl⟩
  have b0 : 0 ≤ b := hb ▸ add_nonneg measureReal_nonneg ε0.le
  have pd : IsProbabilityMeasure (data ρ n d) := by unfold data; infer_instance
  rw [← hb]
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal b0 ?_
  rw [Measure.prod_apply (passers_meas e)]
  have sl : ∀ x : Sample η κ n d, ((gv (Fin d)).prod ρ) (Prod.mk x ⁻¹' passers o n d A L e) ≤ ENNReal.ofReal b := fun x => by
    rcases (Prod.mk x ⁻¹' passers o n d A L e).eq_empty_or_nonempty with h0 | ⟨w, hw⟩
    · rw [h0, measure_empty]; exact zero_le
    · obtain ⟨Q, L', h1, h3, -⟩ := passers_exact hw
      refine (measure_mono (t := {w | ∃ L' : Matrix η κ ℝ, sqn (L' - L) ≤ e ∧ Keeps (even κ 1) w.2.2 (Qᵀ *ᵥ w.1 + L'ᵀ *ᵥ w.2.1)}) fun w' hw' => ?_).trans ?_
      · obtain ⟨Q₂, L₂, g1, g2, g3⟩ := passers_exact hw'
        rw [← (h1.unique g1).1] at g3
        exact ⟨L₂, g2.2, g3⟩
      · rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal ((he d Q h3.1).trans hb.ge)
  refine (lintegral_mono sl).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

end MNL
