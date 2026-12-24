import Test

/-! **Theorem 2, the joint hard margin**, with the price test in its statement. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ}

/-- **Every score law becomes admissible at a large ratio**: noise of full rank whose scores are moved to a fixed point for each label. -/
theorem large_ratio [Nonempty κ] : Passes ρ 4 (even κ 1) (cent κ) (0 : Matrix η κ ℝ) := by
  have cs : (cent κ)ᵀ = cent κ := cent_symm
  have rc : root (cent κ) = cent κ := by
    have h1 : cent κ * cent κ = cent κ := cent_sq
    have h2 : (0 : Matrix κ κ ℝ) ≤ cent κ := nonneg_iff_posSemidef.mpr psd_cent
    exact (CFC.sqrt_eq_iff _ _ h2 h2).2 h1
  let r : (κ → ℝ) × Row η κ → κ → ℝ := fun a => cent κ *ᵥ (peak 1 a.2.2 - a.1)
  have m1 : Measurable fun ω : (κ → ℝ) × Row η κ => peak 1 ω.2.2 := (measurable_of_finite fun l => peak 1 l).comp (measurable_snd.comp measurable_snd)
  have mr : Measurable r := (mulVec_cont _).measurable.comp (m1.sub measurable_fst)
  have ms := (MNL.seen_law ρ (cent κ)).measurable
  have p2 : MemLp (fun ω : (κ → ℝ) × Row η κ => peak 1 ω.2.2) 2 (base κ ρ) := by
    refine MemLp.of_bound m1.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    unfold peak
    by_cases hi : i = ω.2.2
    · rw [hi, Pi.single_eq_same, norm_one]
    · rw [Pi.single_eq_of_ne hi, norm_zero]; exact zero_le_one
  have z2 : MemLp (fun ω : (κ → ℝ) × Row η κ => ω.1) 2 (base κ ρ) := gv_two.comp_measurePreserving measurePreserving_fst
  have re : ∀ ω : (κ → ℝ) × Row η κ, r (seen (cent κ) ω) = cent κ *ᵥ (peak 1 ω.2.2 - ω.1) := fun ω => by
    change cent κ *ᵥ (peak 1 ω.2.2 - root (cent κ) *ᵥ ω.1) = _
    rw [rc, mulVec_sub, mulVec_mulVec, cent_sq, mulVec_sub]
  refine ⟨r, ⟨mr, psd_cent, (mulVec_cont _).measurable.comp measurable_fst, measurable_snd, mr.comp ms, (MNL.seen_law ρ (cent κ)).map_eq, ?_, fun v => ?_⟩, Eventually.of_forall fun ω j hj => ?_⟩
  · simp only [re]
    exact memLp_mulVec (R := fun ω : (κ → ℝ) × Row η κ => peak 1 ω.2.2 - ω.1) (cent κ) (p2.sub z2)
  · simp only [re]
    obtain ⟨w, hw⟩ : ∃ w, w = cent κ *ᵥ v := ⟨_, rfl⟩
    have e : ∀ y : κ → ℝ, v ⬝ᵥ cent κ *ᵥ y = w ⬝ᵥ y := fun y => by rw [dotProduct_mulVec, ← mulVec_transpose, cs, hw]
    have ew : w ⬝ᵥ v = len w := by rw [← e v, ← root_len psd_cent, rc, hw]
    simp only [e]
    rw [ew]
    have i1 := (dot_memLp p2 w).integrable_sq
    have i2 := (dot_memLp z2 w).integrable_sq
    have pt : ∀ ω : (κ → ℝ) × Row η κ, (w ⬝ᵥ (peak 1 ω.2.2 - ω.1)) ^ 2 ≤ 2 * (w ⬝ᵥ peak 1 ω.2.2) ^ 2 + 2 * (w ⬝ᵥ ω.1) ^ 2 := fun ω => by
      rw [dotProduct_sub]
      nlinarith [sq_nonneg (w ⬝ᵥ peak 1 ω.2.2 + w ⬝ᵥ ω.1)]
    have b1 : ∫ ω : (κ → ℝ) × Row η κ, (w ⬝ᵥ peak 1 ω.2.2) ^ 2 ∂(base κ ρ) ≤ len w := by
      have := integral_mono i1 (integrable_const (len w)) fun ω => by
        change (w ⬝ᵥ peak 1 ω.2.2) ^ 2 ≤ len w
        unfold peak
        rw [dotProduct_single, mul_one, sq]
        exact Finset.single_le_sum (f := fun i => w i * w i) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ _)
      simpa using this
    have b2 : ∫ ω : (κ → ℝ) × Row η κ, (w ⬝ᵥ ω.1) ^ 2 ∂(base κ ρ) = len w := by
      have mp : MeasurePreserving (Prod.fst : (κ → ℝ) × Row η κ → κ → ℝ) (base κ ρ) (gv κ) := measurePreserving_fst
      rw [moved mp (dot_memLp gv_two w)]
      simp only [dotProduct_comm w]
      exact (gv_dot_sq w).2
    have := integral_mono (((dot_memLp (p2.sub z2) w).integrable_sq)) ((i1.const_mul 2).add (i2.const_mul 2)) pt
    refine this.trans ?_
    have ea : ∫ ω : (κ → ℝ) × Row η κ, (2 * (w ⬝ᵥ peak 1 ω.2.2) ^ 2 + 2 * (w ⬝ᵥ ω.1) ^ 2) ∂(base κ ρ) =
        2 * ∫ ω : (κ → ℝ) × Row η κ, (w ⬝ᵥ peak 1 ω.2.2) ^ 2 ∂(base κ ρ) + 2 * ∫ ω : (κ → ℝ) × Row η κ, (w ⬝ᵥ ω.1) ^ 2 ∂(base κ ρ) := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_add (i1.const_mul 2) (i2.const_mul 2)
    refine (le_of_eq ea).trans ?_
    rw [b2]
    linarith
  · have k := peak_keeps 1 ω.2.2 j hj
    have g := cent_gap (peak 1 ω.2.2) ω.2.2 j
    have e : root (cent κ) *ᵥ ω.1 + (0 : Matrix η κ ℝ)ᵀ *ᵥ ω.2.1 + r (seen (cent κ) ω) = cent κ *ᵥ peak 1 ω.2.2 := by
      rw [re, rc, transpose_zero, zero_mulVec, add_zero, mulVec_sub]; abel
    rw [e, g]
    exact k

/-- **Theorem 2.** Here `testValue ρ o δ 1` is the least cost of the matrix test at margin one, `leastCost` and `best` are the least
cost and the best margin of the sample, and `δall` is the infimum of the ratios with a finite least cost.

The coordinates of a score are the classes, and all coefficients are centered. An optional free row of the marks is `o`. -/
theorem joint_margin (hρ : Model ρ o) (δ0 : 0 < δ) (hκ : 2 ≤ Fintype.card κ) {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ)) :
    -- the least cost, in the extended half-line
    (∀ U ∈ 𝓝 (testValue ρ o δ 1), Tendsto (fun j => (data ρ (N j) (D j)).real {x | leastCost o x ∉ U}) atTop (𝓝 0)) ∧
    -- it is finite exactly above the threshold
    (testValue ρ o δ 1 < ⊤ ↔ sInf {δ' | 0 < δ' ∧ testValue ρ o δ' 1 < ⊤} < δ) ∧
    -- the best margin at cost at most `c`
    (∀ c : ℝ, 0 < c → ∀ U ∈ 𝓝 ((ENNReal.ofReal c / testValue ρ o δ 1) ^ (1 / 2 : ℝ)), Tendsto (fun j => (data ρ (N j) (D j)).real {x | best o c x ∉ U}) atTop (𝓝 0)) ∧
    -- the unique optimal parameters and displacement
    (testValue ρ o δ 1 < ⊤ → ∃ (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) (r : (κ → ℝ) × Row η κ → κ → ℝ),
      (A.PosSemidef ∧ Flat A ∧ Flat L ∧ Affordable ρ δ 1 A L ∧ testValue ρ o δ 1 = ENNReal.ofReal (cost o A L)) ∧
      (∀ A' L', A'.PosSemidef → Flat A' → Flat L' → Affordable ρ δ 1 A' L' → testValue ρ o δ 1 = ENNReal.ofReal (cost o A' L') → A' = A ∧ L' = L) ∧
      (Fit ρ δ A r ∧ ∀ᵐ ω ∂(base κ ρ), Keeps (even κ 1) ω.2.2 (out A L r ω)) ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z R : Ω → κ → ℝ) (b : Ω → Row η κ), Fits ρ δ A P Z b R →
        (∀ᵐ ω ∂P, Keeps (even κ 1) (b ω).2 (Z ω + Lᵀ *ᵥ (b ω).1 + R ω)) → (∀ᵐ ω ∂P, R ω = r (Z ω, b ω)) ∧ ∀ v : κ → ℝ, ∫ ω, (v ⬝ᵥ R ω) ^ 2 ∂P = δ * (v ⬝ᵥ A *ᵥ v)) ∧
      -- nearly optimal fits: parameters, training law and fresh scores
      (∀ c : ℕ → ℝ, Tendsto (fun j => ENNReal.ofReal (c j)) atTop (𝓝 (testValue ρ o δ 1)) → ∀ ε, 0 < ε →
        Tendsto (fun j => (data ρ (N j) (D j)).real {x | ∃ Q L', Holds (even κ 1) x Q L' ∧ charge o Q L' ≤ c j ∧
          (ε ≤ sqn (Qᵀ * Q - A) ∨ ε ≤ sqn (L' - L) ∨ ENNReal.ofReal ε ≤ W2 (trained x.1 (scores x Q L')) (witLaw ρ A L r) ∨
            ENNReal.ofReal ε < W2 (fresh ρ Q L') (freshLimit ρ A L))}) atTop (𝓝 0)) ∧
      -- exact minimizers exist, and the fraction of rows with a tight comparison converges
      Tendsto (fun j => (data ρ (N j) (D j)).real {x | ¬∃ Q L', Exact o x Q L'}) atTop (𝓝 0) ∧
      ∀ ε, 0 < ε → Tendsto (fun j => (data ρ (N j) (D j)).real {x | ∃ Q L', Exact o x Q L' ∧
        ε < |tightFrac x Q L' - (base κ ρ).real {ω | ¬Keeps (even κ 1) ω.2.2 (plain A L ω)}|}) atTop (𝓝 0)) := by
  have ne : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  have e : ∀ δ, testValue ρ o δ 1 = worth ρ o δ (even κ 1) := fun δ => testValue_eq hκ hρ.two 1
  simp only [e]
  refine ⟨fun U hU => least_cost hρ δ0 hN hD hU, ?_, fun c c0 U hU => best_margin hρ δ0 hκ hN hD c0 hU, fun fin => ?_⟩
  · have g := finite_above (o := o) δ0 ⟨4, by norm_num, cent κ, (0 : Matrix η κ ℝ), cent_flat, zero_mulVec _, large_ratio (ρ := ρ)⟩
    rw [g]
    unfold allThr
    simp only [worth_finite]
  · obtain ⟨A, L, r, h⟩ := exists_opt hρ δ0 fin
    have ps : Passes ρ δ (even κ 1) A L := ⟨r, h.fit, h.keep⟩
    have v0 : 0 ≤ cost o A L := cost_nonneg ps
    refine ⟨A, L, r, ⟨h.fit.2.psd, h.flatA, h.flatL, ps.affordable, h.worth⟩, fun A' L' a1 a2 a3 a4 a5 => ?_, ⟨h.fit, h.keep⟩, fun Ω _ P _ Z R b f k => ?_, fun c hc ε ε0 => ?_, min_exists hρ δ0 fin hN hD, fun ε ε0 => support_fraction h hρ δ0 hκ hN hD ε0⟩
    · have p' := a4.passes hκ hρ.two a1 a2
      refine unique_pair hρ δ0 hκ h.least p' ps a3 h.flatL ?_ le_rfl
      rw [h.worth] at a5
      exact (ENNReal.ofReal_le_ofReal_iff v0).1 a5.ge
    · obtain ⟨-, -, s1, s2⟩ := same_fits (o := o) δ0 (wedge_closed _) (wedge_convex _) h.all h.fit h.keep le_rfl f k le_rfl
      exact ⟨s1, s2⟩
    · rw [h.worth] at hc
      have hc' : Tendsto (fun j => max (c j) 0) atTop (𝓝 (cost o A L)) := by
        have := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hc
        rw [ENNReal.toReal_ofReal v0] at this
        refine this.congr fun j => ?_
        exact ENNReal.toReal_ofReal'
      have t1 := nearly_optimal hρ δ0 hκ h.least h.fit h.keep h.flatL le_rfl hN hD hc' ε0
      have t2 := fresh_scores hρ δ0 hκ h.least h.fit h.keep h.flatL le_rfl hN hD hc' ε0
      have t3 := t1.add t2
      rw [add_zero] at t3
      refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_) t3
      have pd := data_prob (ρ := ρ) (N j) (D j)
      refine (measureReal_mono fun x hx => ?_).trans (measureReal_union_le _ _)
      obtain ⟨Q, L', h1, h2, h3⟩ := hx
      have h2' := h2.trans (le_max_left (c j) 0)
      rcases h3 with h3 | h3 | h3 | h3
      · exact Or.inl ⟨Q, L', h1, h2', Or.inl h3⟩
      · exact Or.inl ⟨Q, L', h1, h2', Or.inr (Or.inl h3)⟩
      · exact Or.inl ⟨Q, L', h1, h2', Or.inr (Or.inr h3)⟩
      · exact Or.inr ⟨Q, L', h1, h2', h3⟩

end MNL
