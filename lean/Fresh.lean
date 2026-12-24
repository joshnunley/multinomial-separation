import Fitlaw

/-! **Fresh rows.** The scores of a nearly optimal fit on a new row have the law of the noise and the
marks of the witness, without its displacement. The least cost is finite exactly above a threshold. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ} {r : (κ → ℝ) × Row η κ → κ → ℝ}

/-- The coded law of the scores, marks and label on a new row, given the fitted coefficients. -/
def fresh (ρ : Measure (Row η κ)) {d : ℕ} (Q : Matrix (Fin d) κ ℝ) (L : Matrix η κ ℝ) : Measure (Fin (dims κ η κ) → ℝ) :=
  ((gv (Fin d)).prod ρ).map fun ω => code (Qᵀ *ᵥ ω.1 + Lᵀ *ᵥ ω.2.1, ω.2)

/-- The coded law of `N + Lᵀ T`, the marks and the label. -/
def freshLimit (ρ : Measure (Row η κ)) (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) : Measure (Fin (dims κ η κ) → ℝ) :=
  (base κ ρ).map fun ω => code (root A *ᵥ ω.1 + Lᵀ *ᵥ ω.2.1, ω.2)

theorem fresh_eq {d : ℕ} (Q : Matrix (Fin d) κ ℝ) (L : Matrix η κ ℝ) : fresh ρ Q L = freshLimit ρ (Qᵀ * Q) L := by
  have psd : (Qᵀ * Q).PosSemidef := by simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self Q
  let g : (κ → ℝ) × Row η κ → Fin (dims κ η κ) → ℝ := fun a => code (a.1 + Lᵀ *ᵥ a.2.1, a.2)
  have mg : Measurable g := coded_meas.comp ((measurable_fst.add ((mulVec_cont _).measurable.comp (measurable_fst.comp measurable_snd))).prodMk measurable_snd)
  have m1 : MeasurePreserving (fun z : Fin d → ℝ => Qᵀ *ᵥ z) (gv (Fin d)) (gauss (Qᵀ * Q)) :=
    ⟨(mulVec_cont _).measurable, image_normal psd Qᵀ (by rw [transpose_transpose])⟩
  have h1 := m1.prod (MeasurePreserving.id ρ)
  have h2 := MNL.seen_law ρ (Qᵀ * Q)
  have e1 : fresh ρ Q L = ((gauss (Qᵀ * Q)).prod ρ).map g := by
    rw [← h1.map_eq, Measure.map_map mg h1.measurable]; rfl
  have e2 : freshLimit ρ (Qᵀ * Q) L = ((gauss (Qᵀ * Q)).prod ρ).map g := by
    rw [← h2.map_eq, Measure.map_map mg h2.measurable]; rfl
  rw [e1, e2]

/-- Entrywise convergence from the sum of squares. -/
theorem entries_tendsto {B : ℕ → Matrix κ κ ℝ} {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (h : ∀ n, sqn (B n - A) ≤ e n) : Tendsto B atTop (𝓝 A) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have l0 : Tendsto (fun n : ℕ => √(e n)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp he
    rwa [Real.sqrt_zero] at this
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) l0)
  rw [Real.dist_eq]
  refine Real.abs_le_sqrt (le_trans ?_ (h n))
  unfold sqn
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, (B n - A) i j ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun j => (B n - A) i j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

/-- Continuity of the square root. -/
theorem root_near (psd : A.PosSemidef) {t : ℝ} (t0 : 0 < t) : ∃ e : ℝ, 0 < e ∧ ∀ A' : Matrix κ κ ℝ, A'.PosSemidef → sqn (A' - A) < e → sqn (root A' - root A) < t := by
  by_contra hcon
  push Not at hcon
  choose B b1 b2 b3 using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have lB : Tendsto B atTop (𝓝 A) := entries_tendsto tendsto_one_div_add_atTop_nhds_zero_nat fun n => (b2 n).le
  have rl : Tendsto (fun n => root (B n)) atTop (𝓝 (root A)) :=
    (root_cont A psd).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨lB, Eventually.of_forall b1⟩)
  have z := (continuous_sqn.tendsto _).comp (rl.sub_const (root A))
  rw [sub_self, show sqn (0 : Matrix κ κ ℝ) = 0 by simp [sqn]] at z
  obtain ⟨n, hn⟩ := (z.eventually_lt_const t0).exists
  exact absurd (b3 n) (not_le.2 hn)

/-- The score of a new row in standard form. -/
def plain (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) (ω : (κ → ℝ) × Row η κ) : κ → ℝ := root A *ᵥ ω.1 + Lᵀ *ᵥ ω.2.1

theorem plain_meas (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) : Measurable (plain A L) :=
  ((mulVec_cont _).measurable.comp measurable_fst).add ((mulVec_cont _).measurable.comp (measurable_fst.comp measurable_snd))

theorem plain_two (h2 : MemLp (fun b : Row η κ => b.1) 2 ρ) (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) : MemLp (plain A L) 2 (base κ ρ) := by
  have b2 := base_two (s := κ) h2
  have m1 : MemLp (fun ω : (κ → ℝ) × Row η κ => root A *ᵥ ω.1) 2 (base κ ρ) := memLp_mulVec _ b2.1
  have m2 : MemLp (fun ω : (κ → ℝ) × Row η κ => Lᵀ *ᵥ ω.2.1) 2 (base κ ρ) := memLp_mulVec _ b2.2
  exact m1.add m2

theorem code_same (v w : κ → ℝ) (b : Row η κ) : (code (v, b) - code (w, b)) ⬝ᵥ (code (v, b) - code (w, b)) = ∑ i, (v i - w i) ^ 2 := by
  have := code_len (v, b) (w, b)
  simp only [sub_self, if_true, add_zero] at this
  have z : len (0 : η → ℝ) = 0 := by simp [len]
  rw [z, add_zero] at this
  change len _ = _
  rw [this]
  exact Finset.sum_congr rfl fun i _ => (sq _).symm

/-- The distance of the laws on a new row from the parameters. -/
theorem fresh_dist (h2 : MemLp (fun b : Row η κ => b.1) 2 ρ) {ε t : ℝ} (ε0 : 0 ≤ ε) {A' : Matrix κ κ ℝ} {L' : Matrix η κ ℝ}
    (a1 : sqn (root A' - root A) ≤ t) (a2 : sqn (L'ᵀ - Lᵀ) ≤ t)
    (ht : Fintype.card κ * (2 * t * (∫ ω, len ω.1 ∂(base κ ρ) + ∫ ω, len ω.2.1 ∂(base κ ρ))) ≤ ε ^ 2) :
    W2 (freshLimit ρ A' L') (freshLimit ρ A L) ≤ ENNReal.ofReal ε := by
  have mm : ∀ (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ), Measurable fun ω : (κ → ℝ) × Row η κ => code (plain A L ω, ω.2) := fun A L =>
    coded_meas.comp ((plain_meas A L).prodMk measurable_snd)
  refine W2_map_le (mm A' L') (mm A L) ε0 ?_
  simp only [code_same]
  have i1 : ∀ i, Integrable (fun ω : (κ → ℝ) × Row η κ => (plain A' L' ω i - plain A L ω i) ^ 2) (base κ ρ) := fun i =>
    ((memLp_pi_iff.1 (plain_two h2 A' L') i).sub (memLp_pi_iff.1 (plain_two h2 A L) i)).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun i _ => i1 i) (Eventually.of_forall fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _), integral_finsetSum _ fun i _ => i1 i]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ ht)
  have c10 : 0 ≤ ∫ ω, len ω.1 ∂(base κ ρ) := integral_nonneg fun _ => len_nonneg _
  have c20 : 0 ≤ ∫ ω, len ω.2.1 ∂(base κ ρ) := integral_nonneg fun _ => len_nonneg _
  have bd : ∀ i, ∫ ω : (κ → ℝ) × Row η κ, (plain A' L' ω i - plain A L ω i) ^ 2 ∂(base κ ρ) ≤ 2 * t * (∫ ω, len ω.1 ∂(base κ ρ) + ∫ ω, len ω.2.1 ∂(base κ ρ)) := fun i => by
    refine (near_params h2 (root A') (root A) L'ᵀ Lᵀ i).trans ?_
    have := mul_le_mul_of_nonneg_right a1 c10
    have := mul_le_mul_of_nonneg_right a2 c20
    linarith
  refine (Finset.sum_le_sum fun i _ => bd i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The law on a new row is continuous in the parameters. -/
theorem fresh_near (h2 : MemLp (fun b : Row η κ => b.1) 2 ρ) (psd : A.PosSemidef) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ ∀ (A' : Matrix κ κ ℝ) (L' : Matrix η κ ℝ), A'.PosSemidef → sqn (A' - A) < e → sqn (L' - L) < e →
      W2 (freshLimit ρ A' L') (freshLimit ρ A L) ≤ ENNReal.ofReal ε := by
  obtain ⟨C, hC⟩ : ∃ C, C = ∫ ω, len ω.1 ∂(base κ ρ) + ∫ ω, len ω.2.1 ∂(base κ ρ) := ⟨_, rfl⟩
  have C0 : 0 ≤ C := hC ▸ add_nonneg (integral_nonneg fun _ => len_nonneg _) (integral_nonneg fun _ => len_nonneg _)
  have ck : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  obtain ⟨t, ht⟩ : ∃ t, t = ε ^ 2 / (2 * (C + 1) * (Fintype.card κ + 1)) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  obtain ⟨e₁, e₁0, h₁⟩ := root_near psd t0
  refine ⟨min e₁ t, lt_min e₁0 t0, fun A' L' p' a1 a2 => fresh_dist h2 ε0.le (h₁ A' p' (a1.trans_le (min_le_left _ _))).le ?_ ?_⟩
  · rw [← transpose_sub, sqn_transpose]
    exact (a2.trans_le (min_le_right _ _)).le
  · rw [← hC]
    have e : 2 * t * ((C + 1) * (Fintype.card κ + 1)) = ε ^ 2 := by rw [ht]; field_simp
    rw [← e]
    have : (Fintype.card κ : ℝ) * C ≤ (C + 1) * (Fintype.card κ + 1) := by nlinarith
    nlinarith

/-- **New rows.** The conditional law of the scores on a new row, given any nearly optimal fit,
converges in probability in quadratic distance. -/
theorem fresh_scores (hρ : Model ρ o) (δ0 : 0 < δ) (hκ : 2 ≤ Fintype.card κ) {v : ℝ} (opt : ∀ A L, Flat A → Flat L → Passes ρ δ (even κ 1) A L → v ≤ cost o A L)
    (h : Fit ρ δ A r) (k : ∀ᵐ ω ∂(base κ ρ), Keeps (even κ 1) ω.2.2 (out A L r ω)) (fL : Flat L) (hv : cost o A L ≤ v)
    {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ)) {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 v)) {ε : ℝ} (ε0 : 0 < ε) :
    Tendsto (fun j => (data ρ (N j) (D j)).real {x | ∃ Q L', Holds (even κ 1) x Q L' ∧ charge o Q L' ≤ c j ∧ ENNReal.ofReal ε < W2 (fresh ρ Q L') (freshLimit ρ A L)}) atTop (𝓝 0) := by
  obtain ⟨e, e0, he⟩ := fresh_near (L := L) hρ.two h.2.psd ε0
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => measureReal_mono ?_) (nearly_optimal hρ δ0 hκ opt h k fL hv hN hD hc e0)
  rintro x ⟨Q, L', h1, h2, h3⟩
  refine ⟨Q, L', h1, h2, ?_⟩
  by_contra hcon
  simp only [astray, mem_union, mem_ofPred_eq, not_or, not_le] at hcon
  have psd : (Qᵀ * Q).PosSemidef := by simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self Q
  have := he (Qᵀ * Q) L' psd hcon.1 hcon.2.1
  rw [← fresh_eq] at this
  exact absurd this (not_le.2 h3)

/-- The threshold for separating all classes. -/
def allThr (ρ : Measure (Row η κ)) : ℝ := sInf {δ | 0 < δ ∧ ∃ A L, Flat A ∧ Flat L ∧ Passes ρ δ (even κ 1) A L}

theorem worth_finite {m : κ → κ → ℝ} : worth ρ o δ m < ⊤ ↔ ∃ A L, Flat A ∧ Flat L ∧ Passes ρ δ m A L := by
  constructor
  · intro h
    obtain ⟨A, L, h1, h2, h3, -⟩ := worth_lt h
    exact ⟨A, L, h1, h2, h3⟩
  · rintro ⟨A, L, h1, h2, h3⟩
    exact (worth_le (o := o) h1 h2 h3).trans_lt ENNReal.ofReal_lt_top

/-- Witnesses exist at slightly smaller ratios. -/
theorem lower_ratio (δ0 : 0 < δ) (h : ∃ A L, Flat A ∧ Flat L ∧ Passes ρ δ (even κ 1) A L) :
    ∃ δ', 0 < δ' ∧ δ' < δ ∧ ∃ A L, Flat A ∧ Flat L ∧ Passes ρ δ' (even κ 1) A L := by
  obtain ⟨A, L, h1, h2, h3⟩ := h
  obtain ⟨δ', d0, dd, h'⟩ := h3.tighten δ0 one_pos
  exact ⟨δ', d0, dd, _, _, h1.smul _, h2.smul _, h'.mono fun i j _ => by norm_num [even]⟩

/-- **The least cost is finite exactly above the threshold.** -/
theorem finite_above (δ0 : 0 < δ) (ne : ∃ δ', 0 < δ' ∧ ∃ A L, Flat A ∧ Flat L ∧ Passes ρ δ' (even κ 1) A L) :
    worth ρ o δ (even κ 1) < ⊤ ↔ allThr ρ < δ := by
  have bd : BddBelow {δ | 0 < δ ∧ ∃ A L, Flat A ∧ Flat L ∧ Passes ρ δ (even κ 1) A L} := ⟨0, fun _ h => h.1.le⟩
  rw [worth_finite]
  constructor
  · intro h
    obtain ⟨δ', d0, dd, h'⟩ := lower_ratio δ0 h
    exact (csInf_le bd ⟨d0, h'⟩).trans_lt dd
  · intro h
    obtain ⟨δ', ⟨-, A, L, h1, h2, h3⟩, dd⟩ := exists_lt_of_csInf_lt ne h
    exact ⟨A, L, h1, h2, h3.ratio dd.le⟩

end MNL
