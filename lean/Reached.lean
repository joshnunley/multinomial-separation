import Cost

/-! **Limits of fits of the data.** Proposed fits whose noise coefficients are bounded and that bound
their intercepts on typical rows have limits in the population. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {s η κ : Type} [Fintype s] [DecidableEq s] [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]

/-- Along the subsequence `ψ` the proposed fits `p` tend to the population fit `π` with parameters
`A`, `L`. -/
structure Reached (ρ : Measure (Row η κ)) (δ : ℝ) {N D : ℕ → ℕ} (ψ : ℕ → ℕ) (p : ∀ k, Point s η κ (N (ψ k)) (D (ψ k)))
    (A : Matrix s s ℝ) (L : Matrix η s ℝ) (π : ProbabilityMeasure (Tri s η κ)) : Prop where
  mono : StrictMono ψ
  pos : ∀ k, 0 < N (ψ k)
  gram : Tendsto (fun k => (p k).2.1ᵀ * (p k).2.1) atTop (𝓝 A)
  coef : Tendsto (fun k => (p k).2.2.1) atTop (𝓝 L)
  fit : Fits ρ δ A (π : Measure (Tri s η κ)) (fun x => root A *ᵥ x.1.1) (fun x => x.1.2) (fun x => x.2)
  weak : ∀ F : BoundedContinuousFunction (Row η κ × (s → ℝ)) ℝ, Tendsto (fun k => ∫ x, F x ∂(empLaw (p k).1 (p k).2.2.2)) atTop
    (𝓝 (∫ x, F (x.1.2, full A L x) ∂(π : Measure (Tri s η κ))))
  marks : ∀ j, Tendsto (fun k => ∫ i, ((p k).1 i).1 j ^ 2 ∂(unif (N (ψ k)))) atTop (𝓝 (∫ b, b.1 j ^ 2 ∂ρ))
  sat : (∀ v : s → ℝ, δ * (v ⬝ᵥ A *ᵥ v) ≤ ∫ x, (v ⬝ᵥ x.2) ^ 2 ∂(π : Measure (Tri s η κ))) →
    ∀ i, Tendsto (fun k => ∫ r, (p k).2.2.2 r i ^ 2 ∂(unif (N (ψ k)))) atTop (𝓝 (∫ x, full A L x i ^ 2 ∂(π : Measure (Tri s η κ))))

/-- Rows with a unit free mark, bounded marks and no rare class. -/
structure Fine (o : Option η) (p₀ M : ℝ) {n : ℕ} (τ : Rows η κ n) : Prop where
  one : ∀ i, o = some i → ∀ r, (τ r).1 i = 1
  size : sqn (MNL.marks τ) ≤ M * n
  many : ∀ l, p₀ ≤ (unif n).real {r | (τ r).2 = l}

variable {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η}

theorem count_eq {n : ℕ} (τ : Rows η κ n) (l : κ) : (unif n).real {r | (τ r).2 = l} = (n : ℝ)⁻¹ * ∑ r, if (τ r).2 = l then 1 else 0 := by
  have mE : MeasurableSet {r | (τ r).2 = l} := measurable_of_countable (fun r => (τ r).2) (measurableSet_singleton l)
  have h := integral_unif (n := n) (F := {r | (τ r).2 = l}.indicator fun _ => (1 : ℝ))
  rw [integral_indicator_const (1 : ℝ) mE, smul_eq_mul, mul_one] at h
  rw [h]
  simp [indicator_apply]

/-- Rows are fine with probability near one. -/
theorem fine_prob (hρ : Model ρ o) {p₁ : ℝ} (p0 : 0 < p₁) (hp : ∀ j, p₁ ≤ ρ.real {b | b.2 = j}) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ M₀ : ℝ, ∀ M, M₀ ≤ M → ∀ᶠ j in atTop, (Measure.pi fun _ : Fin (N j) => ρ).real {τ | ¬Fine o (p₁ / 2) M τ} ≤ ε := by
  obtain ⟨m2, hm2⟩ : ∃ m, m = ∫ b, len b.1 ∂ρ := ⟨_, rfl⟩
  have m20 : 0 ≤ m2 := hm2 ▸ integral_nonneg fun _ => len_nonneg _
  refine ⟨2 * (m2 + 1) / ε, fun M hM => ?_⟩
  have M0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hM' : m2 / M ≤ ε / 2 := by
    rw [div_le_iff₀ M0]
    have := mul_le_mul_of_nonneg_left hM (show 0 ≤ ε / 2 by positivity)
    have e : ε / 2 * (2 * (m2 + 1) / ε) = m2 + 1 := by field_simp
    linarith
  have a1 : ∀ l : κ, Tendsto (fun j => (Measure.pi fun _ : Fin (N j) => ρ).real {τ | p₁ / 2 ≤ |(N j : ℝ)⁻¹ * ∑ r, (if (τ r).2 = l then (1 : ℝ) else 0) - ρ.real {b | b.2 = l}|})
      atTop (𝓝 0) := fun l => by
    have mE : MeasurableSet {b : Row η κ | b.2 = l} := measurable_snd (measurableSet_singleton l)
    have e : ∀ b : Row η κ, (if b.2 = l then (1 : ℝ) else 0) = {b : Row η κ | b.2 = l}.indicator (fun _ => (1 : ℝ)) b := fun b => by simp [indicator_apply]
    have mf : Measurable fun b : Row η κ => if b.2 = l then (1 : ℝ) else 0 := by
      simp only [e]; exact measurable_const.indicator mE
    have i1 : Integrable (fun b : Row η κ => if b.2 = l then (1 : ℝ) else 0) ρ := by
      simp only [e]; exact (integrable_const _).indicator mE
    have := (average_prob ρ mf i1 (show 0 < p₁ / 2 by positivity)).comp hN
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
    have e2 : ∫ b, (if b.2 = l then (1 : ℝ) else 0) ∂ρ = ρ.real {b | b.2 = l} := by
      simp only [e]
      rw [integral_indicator_const _ mE, smul_eq_mul, mul_one]
    rw [e2] at this
    exact this
  have a2 := tendsto_finsetSum Finset.univ fun l _ => a1 l
  simp only [Finset.sum_const_zero] at a2
  filter_upwards [a2.eventually_lt_const (show 0 < ε / 2 by positivity), hN.eventually_gt_atTop 0] with j h1 h2
  have null : ∀ᵐ τ ∂(Measure.pi fun _ : Fin (N j) => ρ), ∀ i, o = some i → ∀ r, (τ r).1 i = 1 := by
    refine ae_all_iff.2 fun i => ?_
    by_cases hi : o = some i
    · have : ∀ r, ∀ᵐ τ ∂(Measure.pi fun _ : Fin (N j) => ρ), (τ r).1 i = 1 := fun r =>
        (measurePreserving_eval (fun _ : Fin (N j) => ρ) r).quasiMeasurePreserving.ae (hρ.free i hi)
      exact (ae_all_iff.2 this).mono fun τ h _ => h
    · exact Eventually.of_forall fun τ h => absurd h hi
  have cover : {τ : Rows η κ (N j) | ¬Fine o (p₁ / 2) M τ} ⊆ {τ | ¬∀ i, o = some i → ∀ r, (τ r).1 i = 1} ∪ ({τ | M * N j ≤ sqn (MNL.marks τ)} ∪
      ⋃ l : κ, {τ | p₁ / 2 ≤ |(N j : ℝ)⁻¹ * ∑ r, (if (τ r).2 = l then (1 : ℝ) else 0) - ρ.real {b | b.2 = l}|}) := fun τ hτ => by
    by_contra hcon
    simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_not, not_le] at hcon
    obtain ⟨b1, b2, b3⟩ := hcon
    refine hτ ⟨b1, b2.le, fun l => ?_⟩
    rw [count_eq]
    have := (abs_lt.1 (b3 l)).1
    have := hp l
    linarith
  have z : (Measure.pi fun _ : Fin (N j) => ρ).real {τ | ¬∀ i, o = some i → ∀ r, (τ r).1 i = 1} = 0 := by
    rw [measureReal_def, ae_iff.1 null, ENNReal.toReal_zero]
  refine (measureReal_mono cover).trans ((measureReal_union_le _ _).trans ?_)
  rw [z, zero_add]
  refine (measureReal_union_le _ _).trans ?_
  have b1 := (marks_prob hρ.two (n := N j) h2 M0).trans (hm2 ▸ hM')
  have b2 := (measureReal_iUnion_fintype_le (μ := Measure.pi fun _ : Fin (N j) => ρ) fun l : κ =>
    {τ | p₁ / 2 ≤ |(N j : ℝ)⁻¹ * ∑ r, (if (τ r).2 = l then (1 : ℝ) else 0) - ρ.real {b | b.2 = l}|}).trans h1.le
  linarith

theorem sqn_two_le {m d : Type} [Fintype m] [Fintype d] (A B : Matrix m d ℝ) : sqn (A + B) ≤ 2 * (sqn A + sqn B) := by
  unfold sqn
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Matrix.add_apply]
  nlinarith [sq_nonneg (A i k - B i k)]

/-- Bounds on the scores of a proposed fit on typical data. -/
theorem capped_scores {n d : ℕ} {τ : Rows η κ n} {X : Matrix (Fin n) (Fin d) ℝ} {Q : Matrix (Fin d) s ℝ} {L : Matrix η s ℝ} {M c C f : ℝ}
    (M0 : 0 ≤ M) (f0 : f ≤ M * n) (hF : sqn (X * Q) ≤ f * sqn Q) (hQ : sqn Q ≤ c) (ht : sqn (MNL.marks τ) ≤ M * n) :
    sqn (X * Q) ≤ M * (1 + c) * n ∧ sqn (MNL.marks τ) ≤ M * (1 + c) * n ∧ (sqn L ≤ C → sqn (X * Q + MNL.marks τ * L) ≤ 2 * (M * c + M * C) * n) := by
  have c0 : 0 ≤ c := (sqn_nonneg _).trans hQ
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have q0 : 0 ≤ M * n := by positivity
  have q1 : sqn (X * Q) ≤ M * n * c := hF.trans ((mul_le_mul_of_nonneg_right f0 (sqn_nonneg _)).trans (mul_le_mul_of_nonneg_left hQ q0))
  have q2 : 0 ≤ M * n * c := by positivity
  refine ⟨by linarith, by linarith, fun hL => ?_⟩
  have q4 : sqn (MNL.marks τ * L) ≤ M * n * C := (sqn_mul _ _).trans (mul_le_mul ht hL (sqn_nonneg _) q0)
  have q5 := sqn_two_le (X * Q) (MNL.marks τ * L)
  linarith

/-- Proposals with bounded coefficients of the marks and bounded scores. -/
def tamely (s η κ : Type) [Fintype s] [Fintype η] (C : ℝ) (n d : ℕ) : Set (Point s η κ n d) := {p | sqn p.2.2.1 ≤ C ^ 2 ∧ sqn p.2.2.2 ≤ C ^ 2 * n}

theorem capped_closed (C : ℝ) (n d : ℕ) : IsClosed (tamely s η κ C n d) :=
  (isClosed_le (continuous_sqn.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))) continuous_const).inter
    (isClosed_le (continuous_sqn.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))) continuous_const)

/-- On typical data every proposal is bounded. -/
theorem hits_capped {n d : ℕ} {W : Set (Point s η κ n d)} {p₀ M c C C' : ℝ} (M0 : 0 ≤ M) (hQ : ∀ p ∈ W, sqn p.2.1 ≤ c)
    (hC : ∀ p ∈ W, Fine o p₀ (M * (1 + c)) p.1 → sqn (p.2.2.2 - MNL.marks p.1 * p.2.2.1) ≤ M * (1 + c) * n → sqn p.2.2.1 ≤ C)
    (h1 : C ≤ C' ^ 2) (h2 : 2 * (M * c + M * C) ≤ C' ^ 2) {F : Matrix (Fin n) (Fin d) ℝ → ℝ}
    (hF : ∀ (t : Type) [Fintype t] (X : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin d) t ℝ), sqn (X * Q) ≤ F X * sqn Q) :
    hits W ⊆ hits (W ∩ tamely s η κ C' n d) ∪ ({x | ¬Fine o p₀ M x.1} ∪ {x | M * n ≤ F x.2}) := by
  intro x hx
  obtain ⟨Q, L, hW⟩ := hx
  obtain ⟨Y, hY⟩ : ∃ Y, Y = x.2 * Q + MNL.marks x.1 * L := ⟨_, rfl⟩
  rw [← hY] at hW
  by_cases g1 : Fine o p₀ M x.1
  swap
  · exact Or.inr (Or.inl g1)
  by_cases g2 : M * n ≤ F x.2
  · exact Or.inr (Or.inr g2)
  have hf : sqn (x.2 * Q) ≤ F x.2 * sqn Q := hF s x.2 Q
  have hq : sqn Q ≤ c := hQ (x.1, Q, L, Y) hW
  have b := capped_scores (τ := x.1) (L := L) (C := C) M0 (not_le.1 g2).le hf hq g1.size
  have e : Y - MNL.marks x.1 * L = x.2 * Q := by rw [hY, add_sub_cancel_right]
  have q4 : sqn L ≤ C := hC (x.1, Q, L, Y) hW ⟨g1.one, b.2.1, g1.many⟩ (by
    change sqn (Y - MNL.marks x.1 * L) ≤ _
    rw [e]
    exact b.1)
  have q5 : sqn Y ≤ C' ^ 2 * n := by
    rw [hY]
    exact (b.2.2 q4).trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg n))
  have mem : (x.1, Q, L, Y) ∈ W ∩ tamely s η κ C' n d := ⟨hW, q4.trans h1, q5⟩
  refine Or.inl ⟨Q, L, ?_⟩
  rw [← hY]
  exact mem

/-- **Necessity for fits of the data.** -/
theorem reach (hρ : Model ρ o) (δ0 : 0 < δ) {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ))
    {W : ∀ j, Set (Point s η κ (N j) (D j))} (hc : ∀ j, IsClosed (W j)) {c : ℝ} (hQ : ∀ j, ∀ p ∈ W j, sqn p.2.1 ≤ c) {p₁ : ℝ} (p0 : 0 < p₁)
    (hp : ∀ j, p₁ ≤ ρ.real {b | b.2 = j})
    (hL : ∀ M : ℝ, ∃ C : ℝ, ∀ j, 0 < N j → ∀ p ∈ W j, Fine o (p₁ / 2) M p.1 → sqn (p.2.2.2 - MNL.marks p.1 * p.2.2.1) ≤ M * N j → sqn p.2.2.1 ≤ C)
    (hP : ¬Tendsto (fun j => (data ρ (N j) (D j)).real (hits (W j))) atTop (𝓝 0)) :
    ∃ (ψ : ℕ → ℕ) (p : ∀ k, Point s η κ (N (ψ k)) (D (ψ k))) (A : Matrix s s ℝ) (L : Matrix η s ℝ) (π : ProbabilityMeasure (Tri s η κ)),
      (∀ k, p k ∈ W (ψ k)) ∧ Reached ρ δ ψ p A L π := by
  obtain ⟨a, a0, hfr⟩ : ∃ a : ℝ, 0 < a ∧ ∃ᶠ j in atTop, a ≤ (data ρ (N j) (D j)).real (hits (W j)) := by
    by_contra hcon
    push Not at hcon
    refine hP (Metric.tendsto_nhds.2 fun ε ε0 => ?_)
    filter_upwards [hcon ε ε0] with j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact hj
  obtain ⟨M₀, hM₀⟩ := fine_prob hρ p0 hp hN (show 0 < a / 4 by positivity)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 256 * (1 + (δ + 1)) := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max M₀ (max 1 (4 * K / a)) := ⟨_, rfl⟩
  have M1 : 1 ≤ M := hM ▸ (le_max_left _ _).trans (le_max_right _ _)
  have M0 : 0 < M := lt_of_lt_of_le one_pos M1
  have M2 : K / M ≤ a / 4 := by
    rw [div_le_iff₀ M0]
    have : 4 * K / a ≤ M := hM ▸ (le_max_right _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ a0] at this
    linarith
  obtain ⟨C, hC⟩ := hL (M * (1 + |c|))
  obtain ⟨C', hC'⟩ : ∃ C', C' = 1 + |c| + |C| + 2 * (M * |c| + M * |C|) := ⟨_, rfl⟩
  have C'a : 1 ≤ C' ∧ |c| ≤ C' ∧ |C| ≤ C' ∧ 2 * (M * |c| + M * |C|) ≤ C' := by
    have p1 : 0 ≤ M * |c| := by positivity
    have p2 : 0 ≤ M * |C| := by positivity
    have := abs_nonneg c
    have := abs_nonneg C
    rw [hC']
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have C'0 : 0 < C' := lt_of_lt_of_le one_pos C'a.1
  have sqC : C' ≤ C' ^ 2 := by nlinarith [C'a.1]
  -- restrict the proposals to bounded ones
  let Bad : ∀ j, Set (Point s η κ (N j) (D j)) := fun j => W j ∩ tamely s η κ C' (N j) (D j)
  have cBad : ∀ j, IsClosed (Bad j) := fun j => (hc j).inter (capped_closed C' _ _)
  have hb : ∀ j, ∀ p ∈ Bad j, sqn p.2.1 ≤ C' ^ 2 ∧ sqn p.2.2.1 ≤ C' ^ 2 ∧ sqn p.2.2.2 ≤ C' ^ 2 * N j := fun j p hp =>
    ⟨((hQ j p hp.1).trans (le_abs_self c)).trans (C'a.2.1.trans sqC), hp.2.1, hp.2.2⟩
  have fr : ∃ᶠ j in atTop, a / 2 ≤ (data ρ (N j) (D j)).real (hits (Bad j)) := by
    refine (hfr.and_eventually ((hM₀ M (hM ▸ le_max_left _ _)).and ((hD.eventually_lt_const (show δ < δ + 1 by linarith)).and (hN.eventually_gt_atTop 0)))).mono ?_
    rintro j ⟨h1, h2, h3, h4⟩
    have n0 : (0 : ℝ) < N j := by exact_mod_cast h4
    rw [div_lt_iff₀ n0] at h3
    obtain ⟨F, F0, iF, mF, hF⟩ := operator_bound (Fin (N j)) (Fin (D j))
    have e1 : (gmat (Fin (N j)) (Fin (D j))).real {X | M * N j ≤ F X} ≤ a / 4 := by
      refine (markov F0 iF (by positivity)).trans (le_trans ?_ M2)
      rw [div_le_div_iff₀ (by positivity) M0]
      have : ∫ X, F X ∂(gmat (Fin (N j)) (Fin (D j))) ≤ K * N j := by
        refine mF.trans ?_
        rw [hK]
        simp only [Fintype.card_fin]
        nlinarith
      calc _ ≤ K * N j * M := mul_le_mul_of_nonneg_right this M0.le
        _ = _ := by ring
    have cover := hits_capped (o := o) (W := W j) (p₀ := p₁ / 2) (c := |c|) (C := |C|) (C' := C') M0.le (fun p hp => (hQ j p hp).trans (le_abs_self c))
      (fun p hp g1 g2 => (hC j h4 p hp g1 g2).trans (le_abs_self C)) (C'a.2.2.1.trans sqC) (C'a.2.2.2.trans sqC) hF
    have e2 : (data ρ (N j) (D j)).real {x | ¬Fine o (p₁ / 2) M x.1} ≤ a / 4 := by
      refine le_trans ?_ h2
      have mp : MeasurePreserving Prod.fst (data ρ (N j) (D j)) (Measure.pi fun _ : Fin (N j) => ρ) := measurePreserving_fst
      exact ENNReal.toReal_mono (measure_ne_top _ _) (mp.measure_preimage_le _)
    have e3 : (data ρ (N j) (D j)).real {x | M * N j ≤ F x.2} ≤ a / 4 := by
      refine le_trans ?_ e1
      have mp : MeasurePreserving Prod.snd (data ρ (N j) (D j)) (gmat (Fin (N j)) (Fin (D j))) := measurePreserving_snd
      exact ENNReal.toReal_mono (measure_ne_top _ _) (mp.measure_preimage_le _)
    have e4 := (measureReal_mono (μ := data ρ (N j) (D j)) cover).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
    linarith
  have hP' : ¬Tendsto (fun j => (data ρ (N j) (D j)).real (hits (Bad j))) atTop (𝓝 0) := fun ht => by
    have := ht.eventually_lt_const (show 0 < a / 2 by positivity)
    obtain ⟨j, h1, h2⟩ := (fr.and_eventually this).exists
    linarith
  obtain ⟨ψ, h1, h2, p, h3, A, L, π, h4, h5, h6, h7, h8, h9⟩ := necessity hρ.two δ0 hN hD C'0 cBad hb hP'
  exact ⟨ψ, p, A, L, π, fun k => (h3 k).1, ⟨h1, h2, h4, h5, h6, h7, h8, h9⟩⟩

/-- Margins kept by all proposed scores are kept in the limit. -/
theorem Reached.keeps {N D : ℕ → ℕ} {ψ : ℕ → ℕ} {p : ∀ k, Point κ η κ (N (ψ k)) (D (ψ k))} {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ}
    {π : ProbabilityMeasure (Tri κ η κ)} (h : Reached ρ δ ψ p A L π) {m : κ → κ → ℝ} (hk : ∀ k r, Keeps m ((p k).1 r).2 ((p k).2.2.2 r)) :
    ∀ᵐ x ∂(π : Measure (Tri κ η κ)), Keeps m x.1.2.2 (full A L x) := by
  have pu : ∀ k, IsProbabilityMeasure (unif (N (ψ k))) := fun k => unif_prob (h.pos k)
  have mf : ∀ k, Measurable fun i => ((p k).1 i, (p k).2.2.2 i) := fun k => measurable_of_countable _
  have mlim : Measurable fun x : Tri κ η κ => (x.1.2, full A L x) := (measurable_snd.comp measurable_fst).prodMk (full_cont A L).measurable
  have w : Tendsto (fun k => lawOf (unif (N (ψ k))) (mf k)) atTop (𝓝 (lawOf (π : Measure (Tri κ η κ)) mlim)) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => ?_
    have e : ∫ x, F x ∂(lawOf (π : Measure (Tri κ η κ)) mlim : Measure (Row η κ × (κ → ℝ))) = ∫ x, F (x.1.2, full A L x) ∂(π : Measure (Tri κ η κ)) :=
      integral_map mlim.aemeasurable F.continuous.measurable.aestronglyMeasurable
    rw [e]
    exact h.weak F
  have k := keeps_limit w (mn := fun _ => m) (fun i j => tendsto_const_nhds) fun n => by
    refine (ae_map_iff (mf n).aemeasurable (keeps_joint m).measurableSet).2 ?_
    exact Eventually.of_forall fun r => hk n r
  exact (ae_map_iff mlim.aemeasurable (keeps_joint m).measurableSet).1 k

end MNL
