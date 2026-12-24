import Support

/-! **Support vectors and the joint hard margin theorem.** -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ} {r : (κ → ℝ) × Row η κ → κ → ℝ} {n d : ℕ}

/-- A minimizer whose parameters are not near those of the witness, or with too many tight rows. -/
def spoiled (o : Option η) (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) (e b : ℝ) (n d : ℕ) : Set (Sample η κ n d) :=
  {x | ∃ Q L', Exact o x Q L' ∧ ¬((Q, L') ∈ around d A L e ∧ tightFrac x Q L' ≤ b)}

/-- The fraction of rows that pass a near minimizer of the other rows. -/
def passing (o : Option η) (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) (e : ℝ) (x : Sample η κ (n + 1) d) : ℝ :=
  ∑ i, ((n + 1 : ℕ) : ℝ)⁻¹ * indicator (passers o n d A L e) (fun _ => (1 : ℝ)) (erase i x, (x.2 i, x.1 i))

theorem passing_meas (ρ : Measure (Row η κ)) [IsProbabilityMeasure ρ] (e : ℝ) : Measurable (passing (n := n) (d := d) o A L e) := by
  refine Finset.measurable_sum _ fun i _ => Measurable.const_mul ?_ _
  have pe := peel (ρ := ρ) (d := d) i
  exact (measurable_const.indicator (passers_meas e)).comp pe.measurable

/-- **One sample size.** -/
theorem support_step {e ε ε₁ : ℝ} (ε0 : 0 ≤ ε) (ε₁0 : 0 < ε₁) {p : ℝ} (p1 : p ≤ 1)
    (hp : ∀ n, ((data ρ n d).prod ((gv (Fin d)).prod ρ)).real (passers o n d A L e) ≤ p + ε) (hn : 0 < n) :
    (data ρ n d).real {x | ∃ Q L', Exact o x Q L' ∧ (Q, L') ∈ around d A L e ∧ tightFrac x Q L' ≤ 1 - p - ε₁} ≤
      (2 * ε + ((data ρ n d).real {x | ¬∃ Q L', Exact o x Q L'} + (data ρ n d).real (spoiled o A L e (1 - p + ε) n d))) / ε₁ := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have pd := data_prob (ρ := ρ) (n + 1) d
  have pu := unif_prob hn
  have n0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  -- slack rows pass the near minimizer of the other rows
  have key : ∀ (x : Sample η κ (n + 1) d) Q L', Exact o x Q L' → (Q, L') ∈ around d A L e → 1 - tightFrac x Q L' ≤ passing o A L e x := fun x Q L' h1 h2 => by
    have mT : MeasurableSet {i | Tight (x.1 i).2 (scores x Q L' i)} := (Set.toFinite _).measurableSet
    unfold tightFrac passing
    rw [← probReal_compl_eq_one_sub mT, ← integral_indicator_one mT.compl, integral_unif (F := fun i => indicator {i | Tight (x.1 i).2 (scores x Q L' i)}ᶜ 1 i), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 n0.le)
    by_cases ht : Tight (x.1 i).2 (scores x Q L' i)
    · rw [indicator_of_notMem (by simpa using ht)]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
    · have m : (erase i x, (x.2 i, x.1 i)) ∈ passers o n d A L e := by
        refine passers_mem (h1.erase ht) h2 ?_
        have := h1.1.keep i
        rwa [scores_row] at this
      rw [indicator_of_mem m, indicator_of_mem (by simpa using ht)]
      rfl
  have F0 : ∀ x : Sample η κ (n + 1) d, 0 ≤ passing o A L e x := fun x =>
    Finset.sum_nonneg fun i _ => mul_nonneg (inv_nonneg.2 n0.le) (indicator_nonneg (fun _ _ => zero_le_one) _)
  have F1 : ∀ x : Sample η κ (n + 1) d, passing o A L e x ≤ 1 := fun x => by
    have : passing o A L e x ≤ ∑ _i : Fin (n + 1), ((n + 1 : ℕ) : ℝ)⁻¹ * 1 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (indicator_le_self' (fun _ _ => zero_le_one) _) (inv_nonneg.2 n0.le)
    refine this.trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_inv_cancel₀ n0.ne']
  have mean : ∫ x, passing o A L e x ∂(data ρ (n + 1) d) ≤ p + ε := by
    have mi : ∀ i, Integrable (fun x : Sample η κ (n + 1) d => indicator (passers o n d A L e) (fun _ => (1 : ℝ)) (erase i x, (x.2 i, x.1 i))) (data ρ (n + 1) d) := fun i =>
      ((peel (ρ := ρ) (d := d) i).integrable_comp (g := indicator (passers o n d A L e) fun _ => (1 : ℝ)) (measurable_const.indicator (passers_meas e)).aestronglyMeasurable).2
        ((integrable_const (1 : ℝ)).indicator (passers_meas e))
    have ei : ∀ i, ∫ x : Sample η κ (n + 1) d, indicator (passers o n d A L e) (fun _ => (1 : ℝ)) (erase i x, (x.2 i, x.1 i)) ∂(data ρ (n + 1) d) ≤ p + ε := fun i => by
      have pe := peel (ρ := ρ) (d := d) i
      have := integral_map (μ := data ρ (n + 1) d) pe.measurable.aemeasurable (f := indicator (passers o n d A L e) fun _ => (1 : ℝ)) (measurable_const.indicator (passers_meas e)).aestronglyMeasurable
      rw [← this, pe.map_eq, integral_indicator_const _ (passers_meas e), smul_eq_mul, mul_one]
      exact hp n
    unfold passing
    rw [integral_finsetSum _ fun i _ => (mi i).const_mul _]
    simp only [integral_const_mul]
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ei i) (inv_nonneg.2 n0.le)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ n0.ne', one_mul]
  have main := squeeze_mean (passing_meas (o := o) (A := A) (L := L) ρ e) F0 F1 p1 ε0 ε₁0 mean
  refine le_trans (measureReal_mono fun x hx => ?_) (main.trans ?_)
  · obtain ⟨Q, L', h1, h2, h3⟩ := hx
    have := key x Q L' h1 h2
    change p + ε₁ ≤ passing o A L e x
    linarith
  · refine div_le_div_of_nonneg_right (add_le_add le_rfl ?_) ε₁0.le
    refine (measureReal_mono fun x hx => ?_).trans (measureReal_union_le _ _)
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hc
    obtain ⟨⟨Q, L', h1⟩, h4⟩ := hc
    have h5 : (Q, L') ∈ around d A L e ∧ tightFrac x Q L' ≤ 1 - p + ε := by
      by_contra h6
      exact h4 ⟨Q, L', h1, h6⟩
    have := key x Q L' h1 h5.1
    have hx : passing o A L e x < p - ε := hx
    linarith [h5.2]

/-- Minimizers with parameters or a training law away from the limit have vanishing probability. -/
theorem spoiled_prob {v : ℝ} (h : Opt ρ o δ v A L r) (hρ : Model ρ o) (δ0 : 0 < δ) (hκ : 2 ≤ Fintype.card κ) {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ)) {e ε : ℝ} (e0 : 0 < e) (ε0 : 0 < ε) :
    Tendsto (fun j => (data ρ (N j) (D j)).real (spoiled o A L e (1 - (base κ ρ).real {ω | Keeps (even κ 1) ω.2.2 (plain A L ω)} + ε) (N j) (D j))) atTop (𝓝 0) := by
  obtain ⟨c, c1, c2⟩ := costs_near h hρ δ0 hN hD
  obtain ⟨e', e'0, he'⟩ := tight_near h hρ δ0 ε0
  have a := nearly_optimal hρ δ0 hκ h.least h.fit h.keep h.flatL h.cost hN hD c1 (lt_min e0 e'0)
  have s := c2.add a
  rw [add_zero] at s
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ((hN.eventually_gt_atTop 0).mono fun j hj => ?_) s
  have pd := data_prob (ρ := ρ) (N j) (D j)
  refine (measureReal_mono fun x hx => ?_).trans (measureReal_union_le _ _)
  obtain ⟨Q, L', h1, h2⟩ := hx
  by_cases hc : c j < charge o Q L'
  · exact Or.inl ⟨Q, L', h1, hc⟩
  · refine Or.inr ⟨Q, L', h1.1, not_lt.1 hc, ?_⟩
    by_contra hz
    simp only [astray, mem_union, mem_ofPred_eq, not_or, not_le] at hz
    refine h2 ⟨⟨(hz.1.trans_le (min_le_left _ _)).le, (hz.2.1.trans_le (min_le_left _ _)).le⟩, ?_⟩
    exact he' _ _ hj x Q L' (hz.2.2.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))

/-- **Support vectors.** At exact minimizers the fraction of rows with a tight comparison converges in
probability to the probability that a fresh score fails its margins. -/
theorem support_fraction {v : ℝ} (h : Opt ρ o δ v A L r) (hρ : Model ρ o) (δ0 : 0 < δ) (hκ : 2 ≤ Fintype.card κ) {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ)) {ε : ℝ} (ε0 : 0 < ε) :
    Tendsto (fun j => (data ρ (N j) (D j)).real {x | ∃ Q L', Exact o x Q L' ∧
      ε < |tightFrac x Q L' - (base κ ρ).real {ω | ¬Keeps (even κ 1) ω.2.2 (plain A L ω)}|}) atTop (𝓝 0) := by
  have mk : MeasurableSet {ω : (κ → ℝ) × Row η κ | Keeps (even κ 1) ω.2.2 (plain A L ω)} := keeps_both (even κ 1) (plain_meas A L)
  obtain ⟨p, hp⟩ : ∃ p, p = (base κ ρ).real {ω : (κ → ℝ) × Row η κ | Keeps (even κ 1) ω.2.2 (plain A L ω)} := ⟨_, rfl⟩
  have e1 : (base κ ρ).real {ω | ¬Keeps (even κ 1) ω.2.2 (plain A L ω)} = 1 - p := by rw [hp]; exact probReal_compl_eq_one_sub mk
  rw [e1]
  have p1 : p ≤ 1 := hp ▸ measureReal_le_one
  have fin : MNL.worth ρ o δ (even κ 1) < ⊤ := by rw [h.worth]; exact ENNReal.ofReal_lt_top
  have a1 := min_exists hρ δ0 fin hN hD
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun j => ha.trans_le measureReal_nonneg, fun a a0 => ?_⟩
  obtain ⟨ε', h1, h2, h3⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε ∧ 2 * ε' / ε ≤ a / 4 :=
    ⟨min ε (a * ε / 8), lt_min ε0 (by positivity), min_le_left _ _, by
      rw [div_le_iff₀ ε0]
      have := min_le_right ε (a * ε / 8)
      linarith⟩
  obtain ⟨e, e0, he⟩ := deleted_bound (L := L) hρ.two h.fit.2.psd h1
  have a2 := spoiled_prob h hρ δ0 hκ hN hD e0 h1
  rw [← hp] at a2
  simp only [← hp] at he
  have a3 : Tendsto (fun j => ((data ρ (N j) (D j)).real {x | ¬∃ Q L', Exact o x Q L'} + (data ρ (N j) (D j)).real (spoiled o A L e (1 - p + ε') (N j) (D j))) / ε) atTop (𝓝 0) := by
    simpa using (a1.add a2).div_const ε
  filter_upwards [a2.eventually_lt_const (show 0 < a / 4 by linarith), a3.eventually_lt_const (show 0 < a / 4 by linarith), hN.eventually_gt_atTop 0] with j b2 b3 hj
  have pd := data_prob (ρ := ρ) (N j) (D j)
  have st := support_step (ρ := ρ) (o := o) (A := A) (L := L) (e := e) h1.le ε0 p1 (fun n => he o n (D j)) hj
  rw [add_div] at st
  have cover : (data ρ (N j) (D j)).real {x | ∃ Q L', Exact o x Q L' ∧ ε < |tightFrac x Q L' - (1 - p)|} ≤
      (data ρ (N j) (D j)).real (spoiled o A L e (1 - p + ε') (N j) (D j)) +
        (data ρ (N j) (D j)).real {x | ∃ Q L', Exact o x Q L' ∧ (Q, L') ∈ around (D j) A L e ∧ tightFrac x Q L' ≤ 1 - p - ε} := by
    refine (measureReal_mono fun x hx => ?_).trans (measureReal_union_le _ _)
    obtain ⟨Q, L', g1, g2⟩ := hx
    by_cases g3 : (Q, L') ∈ around (D j) A L e ∧ tightFrac x Q L' ≤ 1 - p + ε'
    · refine Or.inr ⟨Q, L', g1, g3.1, ?_⟩
      rcases lt_abs.1 g2 with g4 | g4 <;> linarith [g3.2]
    · exact Or.inl ⟨Q, L', g1, g3⟩
  linarith

end MNL
