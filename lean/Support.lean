import Delete

/-! **The fraction of rows with a tight comparison** at an exact minimizer. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

/-- A diagonal choice of a vanishing tolerance. -/
theorem diagonal {f : ℝ → ℕ → ℝ} (f0 : ∀ θ j, 0 ≤ f θ j) (h : ∀ θ, 0 < θ → Tendsto (f θ) atTop (𝓝 0)) :
    ∃ θ : ℕ → ℝ, (∀ j, 0 < θ j) ∧ Tendsto θ atTop (𝓝 0) ∧ Tendsto (fun j => f (θ j) j) atTop (𝓝 0) := by
  classical
  have st : ∀ k : ℕ, ∃ M : ℕ, ∀ j, M ≤ j → f (1 / ((k : ℝ) + 1)) j ≤ 1 / ((k : ℝ) + 1) := fun k => by
    have p : 0 < 1 / ((k : ℝ) + 1) := by positivity
    exact eventually_atTop.1 ((h _ p).eventually_le_const p)
  choose M hM using st
  let k : ℕ → ℕ := fun j => Nat.findGreatest (fun k => ∀ i, i ≤ k → M i ≤ j) j
  have kt : Tendsto k atTop atTop := tendsto_atTop.2 fun K => by
    have e : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (K + 1), M i ≤ j := (Finset.eventually_all _).2 fun i _ => eventually_ge_atTop (M i)
    filter_upwards [e, eventually_ge_atTop K] with j h1 h2
    exact Nat.le_findGreatest h2 fun i hi => h1 i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  have t0 : Tendsto (fun j => 1 / ((k j : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp kt
  refine ⟨fun j => 1 / ((k j : ℝ) + 1), fun j => by positivity, t0, squeeze_zero' (Eventually.of_forall fun j => f0 _ _) ?_ t0⟩
  filter_upwards [eventually_ge_atTop (M 0)] with j hj
  have sp : ∀ i, i ≤ k j → M i ≤ j := Nat.findGreatest_spec (P := fun k => ∀ i, i ≤ k → M i ≤ j) (Nat.zero_le j) fun i hi => by
    rw [Nat.le_zero.1 hi]; exact hj
  exact hM (k j) j (sp _ le_rfl)

/-- A bound from above in the mean and a bound from below with high probability. -/
theorem squeeze_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → ℝ} (mF : Measurable F) (F0 : ∀ ω, 0 ≤ F ω) (F1 : ∀ ω, F ω ≤ 1)
    {p ε ε₁ : ℝ} (p1 : p ≤ 1) (ε0 : 0 ≤ ε) (ε₁0 : 0 < ε₁) (h : ∫ ω, F ω ∂P ≤ p + ε) :
    P.real {ω | p + ε₁ ≤ F ω} ≤ (2 * ε + P.real {ω | F ω < p - ε}) / ε₁ := by
  have m1 : MeasurableSet {ω | p + ε₁ ≤ F ω} := measurableSet_le measurable_const mF
  have m2 : MeasurableSet {ω | F ω < p - ε} := measurableSet_lt mF measurable_const
  have iF : Integrable F P := (memLp_top_of_bound mF.aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (F0 ω)]; exact F1 ω)).integrable le_top
  have i1 : Integrable (indicator {ω | p + ε₁ ≤ F ω} fun _ => ε₁) P := (integrable_const _).indicator m1
  have i2 : Integrable (indicator {ω | F ω < p - ε} fun _ => (1 : ℝ)) P := (integrable_const _).indicator m2
  have pt : ∀ ω, p - ε + indicator {ω | p + ε₁ ≤ F ω} (fun _ => ε₁) ω - indicator {ω | F ω < p - ε} (fun _ => (1 : ℝ)) ω ≤ F ω := fun ω => by
    simp only [indicator, mem_ofPred_eq]
    have := F0 ω
    split_ifs with a b b <;> linarith
  have i3 : Integrable (fun ω => p - ε + indicator {ω | p + ε₁ ≤ F ω} (fun _ => ε₁) ω) P := (integrable_const _).add i1
  have := integral_mono (i3.sub i2) iF pt
  have e : ∫ ω, (p - ε + indicator {ω | p + ε₁ ≤ F ω} (fun _ => ε₁) ω - indicator {ω | F ω < p - ε} (fun _ => (1 : ℝ)) ω) ∂P =
      p - ε + ε₁ * P.real {ω | p + ε₁ ≤ F ω} - P.real {ω | F ω < p - ε} := by
    rw [integral_sub i3 i2, integral_add (integrable_const _) i1, integral_indicator_const _ m1, integral_indicator_const _ m2]
    simp [mul_comm]
  have g : p - ε + ε₁ * P.real {ω | p + ε₁ ≤ F ω} - P.real {ω | F ω < p - ε} ≤ p + ε := by
    rw [← e]; exact this.trans h
  rw [le_div_iff₀ ε₁0]
  linarith

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ} {r : (κ → ℝ) × Row η κ → κ → ℝ} {n d : ℕ}

/-- The fraction of rows with at least one tight comparison. -/
def tightFrac (x : Sample η κ n d) (Q : Matrix (Fin d) κ ℝ) (L : Matrix η κ ℝ) : ℝ := (unif n).real {i | Tight (x.1 i).2 (scores x Q L i)}

theorem Opt.worth {v : ℝ} (h : Opt ρ o δ v A L r) : worth ρ o δ (even κ 1) = ENNReal.ofReal v := by
  refine le_antisymm ((worth_le h.flatA h.flatL ⟨r, h.fit, h.keep⟩).trans (ENNReal.ofReal_le_ofReal h.cost)) ?_
  by_contra hc
  obtain ⟨A', L', h1, h2, h3, h4⟩ := worth_lt (not_le.1 hc)
  exact absurd (h.least A' L' h1 h2 h3) (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (cost_nonneg h3)).1 h4))

theorem exists_opt (hρ : Model ρ o) (δ0 : 0 < δ) (h : MNL.worth ρ o δ (even κ 1) < ⊤) : ∃ A L r, Opt ρ o δ (cost o A L) A L r := by
  obtain ⟨A, L, h1, h2, ⟨r, h3, h4⟩, h5⟩ := worth_attained hρ δ0.le h
  refine ⟨A, L, r, h3, h4, h1, h2, le_rfl, fun A' L' g1 g2 g3 => ?_⟩
  have := worth_le (o := o) g1 g2 g3
  rw [h5] at this
  exact (ENNReal.ofReal_le_ofReal_iff (cost_nonneg g3)).1 this

theorem data_prob (n d : ℕ) : IsProbabilityMeasure (data ρ n d) := by unfold data; infer_instance

/-- **Minimizers exist** with probability tending to one. -/
theorem min_exists (hρ : Model ρ o) (δ0 : 0 < δ) (h : MNL.worth ρ o δ (even κ 1) < ⊤) {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ)) :
    Tendsto (fun j => (data ρ (N j) (D j)).real {x | ¬∃ Q L', Exact o x Q L'}) atTop (𝓝 0) := by
  obtain ⟨p, p0, hp⟩ := hρ.label_low
  have l1 := least_cost (o := o) hρ δ0 hN hD (Iio_mem_nhds h)
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun j => ha.trans_le measureReal_nonneg, fun ε ε0 => ?_⟩
  obtain ⟨M, hM⟩ := fine_prob hρ p0 hp hN (show 0 < ε / 4 by linarith)
  filter_upwards [hM M le_rfl, l1.eventually_lt_const (show 0 < ε / 2 by linarith), hN.eventually_gt_atTop 0] with j h1 h2 h3
  have pd := data_prob (ρ := ρ) (N j) (D j)
  have e : (data ρ (N j) (D j)).real ({τ | ¬Fine o (p / 2) M τ} ×ˢ univ) = (Measure.pi fun _ : Fin (N j) => ρ).real {τ | ¬Fine o (p / 2) M τ} := by
    unfold data
    rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, measureReal_def]
  have b : (data ρ (N j) (D j)).real {x | ¬∃ Q L', Exact o x Q L'} ≤
      (data ρ (N j) (D j)).real ({τ | ¬Fine o (p / 2) M τ} ×ˢ univ) + (data ρ (N j) (D j)).real {x | leastCost o x ∉ Iio ⊤} := by
    refine (measureReal_mono fun x hx => ?_).trans (measureReal_union_le _ _)
    by_contra hc
    simp only [mem_union, mem_prod, mem_univ, and_true, mem_ofPred_eq, not_or, not_not, mem_Iio] at hc
    obtain ⟨Q, L', g1, -⟩ := leastCost_lt.1 hc.2
    exact hx (exact_exists (half_pos p0) h3 hc.1 ⟨Q, L', g1⟩)
  linarith

/-- Proposals with cost at most `v + θ` for vanishing `θ` contain all minimizers. -/
theorem costs_near {v : ℝ} (h : Opt ρ o δ v A L r) (hρ : Model ρ o) (δ0 : 0 < δ) {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ)) :
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 v) ∧ Tendsto (fun j => (data ρ (N j) (D j)).real {x | ∃ Q L', Exact o x Q L' ∧ c j < charge o Q L'}) atTop (𝓝 0) := by
  have v0 : 0 ≤ v := (cost_nonneg (⟨r, h.fit, h.keep⟩ : Passes ρ δ (even κ 1) A L)).trans h.cost
  obtain ⟨θ, h1, h2, h3⟩ := diagonal (f := fun θ j => (data ρ (N j) (D j)).real {x | leastCost o x ∉ Iio (ENNReal.ofReal (v + θ))}) (fun _ _ => measureReal_nonneg) fun θ θ0 => by
    refine least_cost (o := o) hρ δ0 hN hD (Iio_mem_nhds ?_)
    rw [h.worth]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg v0).2 (by linarith)
  refine ⟨fun j => v + θ j, by simpa using h2.const_add v, squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_) h3⟩
  have pd := data_prob (ρ := ρ) (N j) (D j)
  refine measureReal_mono fun x hx => ?_
  obtain ⟨Q, L', g1, g2⟩ := hx
  intro hc
  rw [g1.least] at hc
  have hc : ENNReal.ofReal (charge o Q L') < ENNReal.ofReal (v + θ j) := hc
  exact absurd ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (add_nonneg (sqn_nonneg _) (pen_nonneg o L'))).1 hc) (not_lt.2 g2.le)

/-- A training law near the limit has nearly the limiting fraction of tight rows, or less. -/
theorem tight_near {v : ℝ} (h : Opt ρ o δ v A L r) (hρ : Model ρ o) (δ0 : 0 < δ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ ∀ (n d : ℕ), 0 < n → ∀ (x : Sample η κ n d) (Q : Matrix (Fin d) κ ℝ) (L' : Matrix η κ ℝ),
      W2 (trained x.1 (scores x Q L')) (witLaw ρ A L r) < ENNReal.ofReal e → tightFrac x Q L' ≤ 1 - (base κ ρ).real {ω | Keeps (even κ 1) ω.2.2 (plain A L ω)} + ε := by
  have mout : Measurable (out A L r) := (plain_meas A L).add h.fit.2.mR
  have mo : Measurable fun ω => (out A L r ω, ω.2) := mout.prodMk measurable_snd
  have mc : Measurable fun ω => code (out A L r ω, ω.2) := coded_meas.comp mo
  have pw : IsProbabilityMeasure (witLaw ρ A L r) := Measure.isProbabilityMeasure_map mc.aemeasurable
  have b2 := base_two (s := κ) hρ.two
  have o2 : MemLp (out A L r) 2 (base κ ρ) := (plain_two hρ.two A L).add h.fit.2.sq
  have w2 : MemLp (fun x => x) 2 (witLaw ρ A L r) :=
    (memLp_map_measure_iff (g := fun x : Fin (dims κ η κ) → ℝ => x) measurable_id.aestronglyMeasurable mc.aemeasurable).2 (code_two (f := fun ω => (out A L r ω, ω.2)) mo o2 b2.2)
  have cW : IsClosed (code '' {p : (κ → ℝ) × Row η κ | Tight p.2.2 p.1}) := code_closed.isClosedMap _ tight_closed
  obtain ⟨e, e0, he⟩ := closed_near w2 cW ε0
  refine ⟨e, e0, fun n d hn x Q L' hw => ?_⟩
  have pu := unif_prob hn
  have mf : Measurable fun i => code (scores x Q L' i, x.1 i) := measurable_of_countable _
  have pt : IsProbabilityMeasure (trained x.1 (scores x Q L')) := Measure.isProbabilityMeasure_map mf.aemeasurable
  have t2 : MemLp (fun x => x) 2 (trained x.1 (scores x Q L')) :=
    (memLp_map_measure_iff (g := fun x : Fin (dims κ η κ) → ℝ => x) measurable_id.aestronglyMeasurable mf.aemeasurable).2 (MemLp.of_discrete)
  have b := he _ pt t2 hw
  have e1 : (trained x.1 (scores x Q L')).real (code '' {p : (κ → ℝ) × Row η κ | Tight p.2.2 p.1}) = tightFrac x Q L' := by
    change ((unif n).map fun i => code (scores x Q L' i, x.1 i)).real _ = _
    rw [map_measureReal_apply mf cW.measurableSet]
    unfold tightFrac
    congr 1
    ext i
    exact code_inj.mem_set_image
  have mk : MeasurableSet {ω : (κ → ℝ) × Row η κ | Keeps (even κ 1) ω.2.2 (plain A L ω)} := keeps_both (even κ 1) (plain_meas A L)
  have e2 : (witLaw ρ A L r).real (code '' {p : (κ → ℝ) × Row η κ | Tight p.2.2 p.1}) = 1 - (base κ ρ).real {ω | Keeps (even κ 1) ω.2.2 (plain A L ω)} := by
    unfold witLaw
    rw [map_measureReal_apply mc cW.measurableSet, ← probReal_compl_eq_one_sub mk]
    refine measureReal_congr ?_
    filter_upwards [h.tight hρ δ0] with ω hω
    apply propext
    refine Iff.trans ?_ hω
    exact code_inj.mem_set_image (a := (out A L r ω, ω.2))
  rwa [e1, e2] at b

end MNL
