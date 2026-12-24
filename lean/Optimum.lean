import Exact

/-! **The least cost and the best margin.** Both converge in probability to the values of the
population problem, also at infinity. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

/-- Convergence in probability in an order topology from bounds on both sides. -/
theorem in_prob {α : Type} [TopologicalSpace α] [LinearOrder α] [OrderTopology α] {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)] {P : ∀ j, Measure (Ω j)}
    [∀ j, IsProbabilityMeasure (P j)] {f : ∀ j, Ω j → α} {a : α} (h1 : ∀ b < a, Tendsto (fun j => (P j).real {x | f j x ≤ b}) atTop (𝓝 0))
    (h2 : ∀ b > a, Tendsto (fun j => (P j).real {x | b ≤ f j x}) atTop (𝓝 0)) {U : Set α} (hU : U ∈ 𝓝 a) :
    Tendsto (fun j => (P j).real {x | f j x ∉ U}) atTop (𝓝 0) := by
  let G : Filter α :=
    { sets := {U | Tendsto (fun j => (P j).real {x | f j x ∉ U}) atTop (𝓝 0)}
      univ_sets := by simp
      sets_of_superset := fun {U V} hU hUV => squeeze_zero (fun _ => measureReal_nonneg) (fun j => measureReal_mono fun x hx hx' => hx (hUV hx')) hU
      inter_sets := fun {U V} hU hV => by
        have hU : Tendsto (fun j => (P j).real {x | f j x ∉ U}) atTop (𝓝 0) := hU
        have hV : Tendsto (fun j => (P j).real {x | f j x ∉ V}) atTop (𝓝 0) := hV
        have h := hU.add hV
        rw [add_zero] at h
        refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_) h
        refine (measureReal_mono fun x hx => ?_).trans (measureReal_union_le _ _)
        by_contra hcon
        simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hcon
        exact hx hcon }
  have hG : Tendsto id G (𝓝 a) := by
    refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
    · change Tendsto (fun j => (P j).real {x | ¬b < f j x}) atTop (𝓝 0)
      simpa only [not_lt] using h1 b hb
    · change Tendsto (fun j => (P j).real {x | ¬f j x < b}) atTop (𝓝 0)
      simpa only [not_lt] using h2 b hb
  exact hG hU

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {m : κ → κ → ℝ} {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ}

/-- The same margin for every pair of labels. -/
def even (κ : Type) (t : ℝ) : κ → κ → ℝ := fun _ _ => t

theorem pen_smul (c : ℝ) (L : Matrix η κ ℝ) : pen o (c • L) = c ^ 2 * pen o L := by
  unfold pen sqn
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [paid, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem cost_smul (c : ℝ) : cost o (c ^ 2 • A) (c • L) = c ^ 2 * cost o A L := by
  unfold cost
  rw [trace_smul, pen_smul, smul_eq_mul, mul_add]

theorem Flat.smul {ι : Type} {M : Matrix ι κ ℝ} (h : Flat M) (c : ℝ) : Flat (c • M) := by
  unfold Flat at h ⊢
  rw [smul_mulVec, h, smul_zero]

theorem charge_smul {d : ℕ} (c : ℝ) (Q : Matrix (Fin d) κ ℝ) : charge o (c • Q) (c • L) = c ^ 2 * charge o Q L := by
  unfold charge
  rw [pen_smul, mul_add]
  congr 1
  unfold sqn
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Matrix.smul_apply, smul_eq_mul, mul_pow]

theorem Holds.scale {n d : ℕ} {x : Sample η κ n d} {Q : Matrix (Fin d) κ ℝ} {t : ℝ} (h : Holds (even κ t) x Q L) {c : ℝ} (c0 : 0 ≤ c) :
    Holds (even κ (c * t)) x (c • Q) (c • L) := by
  refine ⟨h.flatQ.smul c, h.flatL.smul c, fun i => ?_⟩
  have e : scores x (c • Q) (c • L) i = c • scores x Q L i := by
    have : scores x (c • Q) (c • L) = c • scores x Q L := by
      unfold scores
      rw [Matrix.mul_smul, Matrix.mul_smul, smul_add]
    rw [this]
    rfl
  rw [e]
  exact (h.keep i).smul c0

/-- Without noise the scores of the marks alone keep the margins. -/
theorem Passes.still (h : Passes ρ δ m 0 L) : ∀ᵐ b ∂ρ, Keeps m b.2 (Lᵀ *ᵥ b.1) := by
  obtain ⟨r, h1, h2⟩ := h
  have z : ∀ j, ∀ᵐ ω ∂(base κ ρ), r (seen 0 ω) j = 0 := fun j => by
    have b := h1.2.budget (Pi.single j 1)
    rw [zero_mulVec, dotProduct_zero, mul_zero] at b
    simp only [single_one_dotProduct] at b
    have i1 : Integrable (fun ω => r (seen 0 ω) j ^ 2) (base κ ρ) := (memLp_pi_iff.1 h1.2.sq j).integrable_sq
    have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) i1).1 (le_antisymm b (integral_nonneg fun _ => sq_nonneg _))
    exact this.mono fun ω hω => pow_eq_zero_iff two_ne_zero |>.1 hω
  have k : ∀ᵐ ω ∂(base κ ρ), Keeps m ω.2.2 (Lᵀ *ᵥ ω.2.1) := by
    filter_upwards [h2, ae_all_iff.2 z] with ω g1 g2
    have e1 : r (seen 0 ω) = 0 := funext g2
    have e2 : root (0 : Matrix κ κ ℝ) *ᵥ ω.1 = 0 := by
      have := root_len (A := (0 : Matrix κ κ ℝ)) PosSemidef.zero ω.1
      rw [zero_mulVec, dotProduct_zero] at this
      exact dotProduct_self_eq_zero.1 this
    rwa [e1, e2, zero_add, add_zero] at g1
  have mp : MeasurePreserving (Prod.snd : (κ → ℝ) × Row η κ → Row η κ) (base κ ρ) ρ := measurePreserving_snd
  have ms : MeasurableSet {b : Row η κ | Keeps m b.2 (Lᵀ *ᵥ b.1)} :=
    keeps_meas m measurable_id (((continuous_const.matrix_mulVec continuous_id).measurable).comp measurable_fst)
  rw [← mp.map_eq]
  exact (ae_map_iff mp.measurable.aemeasurable ms).2 k

/-- **The least cost is positive** when there are two classes. -/
theorem worth_pos (hρ : Model ρ o) (d0 : 0 ≤ δ) (hκ : 2 ≤ Fintype.card κ) {t : ℝ} (t0 : 0 < t) : 0 < worth ρ o δ (even κ t) := by
  refine pos_iff_ne_zero.2 fun h0 => ?_
  obtain ⟨A, L, fA, fL, h, e⟩ := worth_attained hρ d0 (h0 ▸ ENNReal.zero_lt_top)
  rw [h0] at e
  have c0 : cost o A L ≤ 0 := ENNReal.ofReal_eq_zero.1 e.symm
  have t1 := h.psd.trace_nonneg
  have t2 := pen_nonneg o L
  unfold cost at c0
  have eA : A = 0 := h.psd.trace_eq_zero_iff.1 (by linarith)
  have eP : paid o L = 0 := by
    have : sqn (paid o L) = 0 := le_antisymm (by change pen o L ≤ 0; linarith) (sqn_nonneg _)
    ext i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (paid o L i j)).1 this i (Finset.mem_univ i)
    exact pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (paid o L i j)).1 h1 j (Finset.mem_univ j))
  rw [eA] at h
  have k : ∀ᵐ b ∂ρ, Keeps (even κ t) b.2 (shift o L) := by
    have fr : ∀ᵐ b ∂ρ, ∀ i, o = some i → b.1 i = 1 := ae_all_iff.2 fun i => by
      by_cases hi : o = some i
      · exact (hρ.free i hi).mono fun b hb _ => hb
      · exact Eventually.of_forall fun b h => absurd h hi
    filter_upwards [h.still, fr] with b h1 h2
    rwa [split_marks o L h2, eP, transpose_zero, zero_mulVec, zero_add] at h1
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card κ by omega)
  have occurs : ∀ i, Keeps (even κ t) i (shift o L) := fun i => by
    by_contra hcon
    have : ρ {b | b.2 = i} = 0 := measure_mono_null (fun b hb => by
      have hb : b.2 = i := hb
      simpa [hb] using hcon) (ae_iff.1 k)
    exact (hρ.label_pos i).ne' (by rw [measureReal_def, this, ENNReal.toReal_zero])
  have h1 : t ≤ shift o L i - shift o L j := occurs i j hij.symm
  have h2 : t ≤ shift o L j - shift o L i := occurs j i hij
  linarith

/-- **Fits of the data reach the least cost of the population.** -/
theorem upper_cost (hρ : Model ρ o) (δ0 : 0 < δ) {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ))
    (hW : worth ρ o δ (even κ 1) < ⊤) {c : ℝ} (hc : (worth ρ o δ (even κ 1)).toReal < c) :
    Tendsto (fun j => (data ρ (N j) (D j)).real {x | ¬∃ Q L, Holds (even κ 1) x Q L ∧ charge o Q L ≤ c}) atTop (𝓝 0) := by
  obtain ⟨A, L, fA, fL, h, e⟩ := worth_attained hρ δ0.le hW
  obtain ⟨v, hv⟩ : ∃ v, v = cost o A L := ⟨_, rfl⟩
  have v0 : 0 ≤ v := hv ▸ cost_nonneg h
  rw [e, ← hv, ENNReal.toReal_ofReal v0] at hc
  obtain ⟨u, u0, hu⟩ : ∃ u : ℝ, 0 < u ∧ (1 + u) ^ 2 * v < c := by
    have t1 : Tendsto (fun u : ℝ => (1 + u) ^ 2 * v) (𝓝[>] 0) (𝓝 ((1 + 0) ^ 2 * v)) := ((by fun_prop : Continuous fun u : ℝ => (1 + u) ^ 2 * v).tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨u, h1, h2⟩ := ((t1.eventually_lt_const (show (1 + 0) ^ 2 * v < c by simpa using hc)).and self_mem_nhdsWithin).exists
    exact ⟨u, h2, h1⟩
  obtain ⟨δ', d0, dd, h'⟩ := h.tighten δ0 u0
  have t := exact_fit (o := o) (m := even κ 1) d0 dd h' (fA.smul _) (fL.smul _) (half_pos u0) (fun i j => by simp only [even]; linarith) hN hD (sub_pos.2 hu)
  rw [cost_smul, ← hv, add_sub_cancel] at t
  exact t

/-- The least cost of a unit margin on the data, infinite if no coefficients keep it. -/
def leastCost (o : Option η) {n d : ℕ} (x : Sample η κ n d) : ℝ≥0∞ :=
  ⨅ (Q : Matrix (Fin d) κ ℝ) (L : Matrix η κ ℝ) (_ : Holds (even κ 1) x Q L), ENNReal.ofReal (charge o Q L)

theorem leastCost_lt {n d : ℕ} {x : Sample η κ n d} {c : ℝ≥0∞} : leastCost o x < c ↔ ∃ Q L, Holds (even κ 1) x Q L ∧ ENNReal.ofReal (charge o Q L) < c := by
  unfold leastCost
  simp only [iInf_lt_iff, exists_prop]

/-- **The least cost converges in probability**, in the extended half-line. -/
theorem least_cost (hρ : Model ρ o) (δ0 : 0 < δ) {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ))
    {U : Set ℝ≥0∞} (hU : U ∈ 𝓝 (worth ρ o δ (even κ 1))) :
    Tendsto (fun j => (data ρ (N j) (D j)).real {x | leastCost o x ∉ U}) atTop (𝓝 0) := by
  refine in_prob (P := fun j => data ρ (N j) (D j)) (f := fun j x => leastCost o x) (fun b hb => ?_) (fun b hb => ?_) hU
  · obtain ⟨c, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hb
    have h2 : ENNReal.ofReal c < worth ρ o δ (even κ 1) := by rwa [ENNReal.ofReal_coe_nnreal]
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => measureReal_mono fun x hx => ?_) (lower_cost hρ δ0 hN hD h2)
    have hx : leastCost o x ≤ b := hx
    obtain ⟨Q, L, h3, h4⟩ := leastCost_lt.1 (hx.trans_lt h1)
    refine ⟨Q, L, h3, ?_⟩
    rw [← ENNReal.ofReal_coe_nnreal] at h4
    exact (ENNReal.ofReal_le_ofReal_iff c.coe_nonneg).1 h4.le
  · obtain ⟨c, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hb
    have hW : worth ρ o δ (even κ 1) < ⊤ := h1.trans ENNReal.coe_lt_top
    have h3 : (worth ρ o δ (even κ 1)).toReal < c := (ENNReal.toReal_lt_toReal hW.ne ENNReal.coe_ne_top).2 h1
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => measureReal_mono fun x hx => ?_) (upper_cost hρ δ0 hN hD hW h3)
    rintro ⟨Q, L, h4, h5⟩
    have hx : b ≤ leastCost o x := hx
    refine absurd (leastCost_lt.2 ⟨Q, L, h4, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h5) ?_⟩) (not_lt.2 hx)
    rwa [ENNReal.ofReal_coe_nnreal]

/-- The best nonnegative margin at cost at most `r`. -/
def best (o : Option η) (r : ℝ) {n d : ℕ} (x : Sample η κ n d) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 ≤ t ∧ ∃ Q L, Holds (even κ t) x Q L ∧ charge o Q L ≤ r), ENNReal.ofReal t

/-- **The best margin converges in probability** to the square root of `r / V`, zero if `V` is infinite. -/
theorem best_margin (hρ : Model ρ o) (δ0 : 0 < δ) (hκ : 2 ≤ Fintype.card κ) {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ))
    {r : ℝ} (r0 : 0 < r) {U : Set ℝ≥0∞} (hU : U ∈ 𝓝 ((ENNReal.ofReal r / worth ρ o δ (even κ 1)) ^ (1 / 2 : ℝ))) :
    Tendsto (fun j => (data ρ (N j) (D j)).real {x | best o r x ∉ U}) atTop (𝓝 0) := by
  have V0 := worth_pos hρ δ0.le hκ one_pos
  obtain ⟨V, hV⟩ : ∃ V, V = worth ρ o δ (even κ 1) := ⟨_, rfl⟩
  rw [← hV] at hU V0
  -- the condition on a real margin
  have sq : ∀ t : ℝ, 0 < t → ((ENNReal.ofReal r / V) ^ (1 / 2 : ℝ) < ENNReal.ofReal t ↔ ENNReal.ofReal (r / t ^ 2) < V) := fun t t0 => by
    have t2 : 0 < t ^ 2 := by positivity
    rw [show ENNReal.ofReal t = (ENNReal.ofReal (t ^ 2)) ^ (1 / 2 : ℝ) by
      rw [ENNReal.ofReal_rpow_of_pos t2, ← Real.sqrt_eq_rpow, Real.sqrt_sq t0.le], ENNReal.rpow_lt_rpow_iff (by norm_num),
      ENNReal.div_lt_iff (Or.inl V0.ne') (Or.inr ENNReal.ofReal_ne_top), ENNReal.ofReal_div_of_pos t2,
      ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 t2).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  refine in_prob (P := fun j => data ρ (N j) (D j)) (f := fun j x => best o r x) (fun b hb => ?_) (fun b hb => ?_) hU
  · obtain ⟨t, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hb
    have t0 : (0 : ℝ) < t := by
      have : (0 : ℝ≥0∞) < t := lt_of_le_of_lt bot_le h1
      exact_mod_cast this
    have h3 : V < ENNReal.ofReal (r / (t : ℝ) ^ 2) := by
      refine lt_of_le_of_ne (not_lt.1 fun h => ?_) fun h => ?_
      · have := (sq t t0).2 h
        rw [ENNReal.ofReal_coe_nnreal] at this
        exact lt_asymm this h2
      · have e : (ENNReal.ofReal r / V) ^ (1 / 2 : ℝ) = t := by
          have p : 0 < r / (t : ℝ) ^ 2 := by positivity
          rw [h, ← ENNReal.ofReal_div_of_pos p, show r / (r / (t : ℝ) ^ 2) = (t : ℝ) ^ 2 by field_simp,
            ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq t0.le, ENNReal.ofReal_coe_nnreal]
        exact h2.ne e.symm
    have hW : worth ρ o δ (even κ 1) < ⊤ := hV ▸ h3.trans ENNReal.ofReal_lt_top
    have h4 : (worth ρ o δ (even κ 1)).toReal < r / (t : ℝ) ^ 2 := by
      rw [← hV] at hW ⊢
      have := (ENNReal.toReal_lt_toReal hW.ne ENNReal.ofReal_ne_top).2 h3
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => measureReal_mono fun x hx => ?_) (upper_cost hρ δ0 hN hD hW h4)
    rintro ⟨Q, L, h5, h6⟩
    have hx : best o r x ≤ b := hx
    have h7 := h5.scale t0.le
    rw [mul_one] at h7
    have h8 : charge o ((t : ℝ) • Q) ((t : ℝ) • L) ≤ r := by
      rw [charge_smul]
      calc _ ≤ (t : ℝ) ^ 2 * (r / (t : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = r := by field_simp
    have h9 : ENNReal.ofReal t ≤ best o r x := le_iSup₂_of_le (t : ℝ) ⟨t0.le, _, _, h7, h8⟩ le_rfl
    rw [ENNReal.ofReal_coe_nnreal] at h9
    exact absurd (h9.trans hx) (not_le.2 h1)
  · obtain ⟨t, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hb
    have t0 : (0 : ℝ) < t := by
      have : (0 : ℝ≥0∞) < t := lt_of_le_of_lt bot_le h1
      exact_mod_cast this
    have h3 : ENNReal.ofReal (r / (t : ℝ) ^ 2) < worth ρ o δ (even κ 1) := hV ▸ (sq t t0).1 (by rwa [ENNReal.ofReal_coe_nnreal])
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => measureReal_mono fun x hx => ?_) (lower_cost hρ δ0 hN hD h3)
    have hx : b ≤ best o r x := hx
    obtain ⟨u, h4⟩ := lt_iSup_iff.1 (h2.trans_le hx)
    obtain ⟨⟨u0, Q, L, h5, h6⟩, h7⟩ := lt_iSup_iff.1 h4
    rw [← ENNReal.ofReal_coe_nnreal] at h7
    have h8 : (t : ℝ) < u := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg t.coe_nonneg).1 h7
    have u1 : 0 < u := t0.trans h8
    have h9 := h5.scale (inv_pos.2 u1).le
    rw [inv_mul_cancel₀ u1.ne'] at h9
    refine ⟨_, _, h9, ?_⟩
    rw [charge_smul]
    calc _ ≤ u⁻¹ ^ 2 * r := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = r / u ^ 2 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left r0.le (by positivity) (pow_le_pow_left₀ t0.le h8.le 2)

end MNL
