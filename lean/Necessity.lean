import Transfer

/-! **From samples to the population.** If proposed fits on a bounded set of coefficients are met with
probability bounded below along a sequence, a subsequence of them tends to a population fit. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {s η κ : Type} [Fintype s] [DecidableEq s] [Fintype η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]

theorem rowsOf_meas {n : ℕ} {X : Type*} [MeasurableSpace X] (f : Fin n → X) : Measurable f := measurable_of_countable f

theorem rows_sq {n : ℕ} (M : Matrix (Fin n) s ℝ) : ∑ j, ∫ i, M i j ^ 2 ∂(unif n) = (n : ℝ)⁻¹ * sqn M := by
  simp only [integral_unif]
  rw [← Finset.mul_sum]
  unfold sqn
  rw [Finset.sum_comm]

theorem entry_int_le {n : ℕ} (M : Matrix (Fin n) s ℝ) (j : s) : ∫ i, M i j ^ 2 ∂(unif n) ≤ (n : ℝ)⁻¹ * sqn M := by
  rw [integral_unif]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold sqn
  exact Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun j => M i j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

/-- The empirical joint law of rows and scores. -/
def empLaw {n : ℕ} (τ : Rows η κ n) (Y : Matrix (Fin n) s ℝ) : Measure (Row η κ × (s → ℝ)) := (unif n).map fun i => (τ i, Y i)

/-- **Necessity.** -/
theorem necessity {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] (hρ : MemLp (fun b : Row η κ => b.1) 2 ρ) {δ : ℝ} (δ0 : 0 < δ)
    {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ)) {C : ℝ} (C0 : 0 < C)
    {Bad : ∀ j, Set (Point s η κ (N j) (D j))} (hc : ∀ j, IsClosed (Bad j))
    (hb : ∀ j, ∀ p ∈ Bad j, sqn p.2.1 ≤ C ^ 2 ∧ sqn p.2.2.1 ≤ C ^ 2 ∧ sqn p.2.2.2 ≤ C ^ 2 * N j)
    (hP : ¬Tendsto (fun j => (data ρ (N j) (D j)).real (hits (Bad j))) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (∀ k, 0 < N (ψ k)) ∧ ∃ p : ∀ k, Point s η κ (N (ψ k)) (D (ψ k)), (∀ k, p k ∈ Bad (ψ k)) ∧
      ∃ (A : Matrix s s ℝ) (L : Matrix η s ℝ) (π : ProbabilityMeasure (Tri s η κ)),
        Tendsto (fun k => (p k).2.1ᵀ * (p k).2.1) atTop (𝓝 A) ∧ Tendsto (fun k => (p k).2.2.1) atTop (𝓝 L) ∧
        Fits ρ δ A (π : Measure (Tri s η κ)) (fun x => root A *ᵥ x.1.1) (fun x => x.1.2) (fun x => x.2) ∧
        (∀ F : BoundedContinuousFunction (Row η κ × (s → ℝ)) ℝ, Tendsto (fun k => ∫ x, F x ∂(empLaw (p k).1 (p k).2.2.2)) atTop
          (𝓝 (∫ x, F (x.1.2, full A L x) ∂(π : Measure (Tri s η κ))))) ∧
        (∀ j, Tendsto (fun k => ∫ i, ((p k).1 i).1 j ^ 2 ∂(unif (N (ψ k)))) atTop (𝓝 (∫ b, b.1 j ^ 2 ∂ρ))) ∧
        ((∀ v : s → ℝ, δ * (v ⬝ᵥ A *ᵥ v) ≤ ∫ x, (v ⬝ᵥ x.2) ^ 2 ∂(π : Measure (Tri s η κ))) →
          ∀ i, Tendsto (fun k => ∫ r, (p k).2.2.2 r i ^ 2 ∂(unif (N (ψ k)))) atTop (𝓝 (∫ x, full A L x i ^ 2 ∂(π : Measure (Tri s η κ))))) := by
  classical
  -- the event is frequent
  obtain ⟨c, c0, hfr⟩ : ∃ c : ℝ, 0 < c ∧ ∃ᶠ j in atTop, c ≤ (data ρ (N j) (D j)).real (hits (Bad j)) := by
    by_contra hcon
    push Not at hcon
    refine hP (Metric.tendsto_nhds.2 fun ε ε0 => ?_)
    filter_upwards [hcon ε ε0] with j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact hj
  have hN' : Tendsto (fun j => (N j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hD1 : ∀ᶠ j in atTop, (D j : ℝ) ≤ (δ + 1) * N j := by
    filter_upwards [hD.eventually_lt_const (show δ < δ + 1 by linarith), hN.eventually_gt_atTop 0] with j h1 h2
    rw [div_lt_iff₀ (by exact_mod_cast h2)] at h1
    exact h1.le
  have hD2 : Tendsto D atTop atTop := by
    refine (tendsto_natCast_atTop_iff (R := ℝ)).1 ?_
    refine tendsto_atTop_mono' atTop ?_ (hN'.const_mul_atTop (show 0 < δ / 2 by positivity))
    filter_upwards [hD.eventually_const_lt (show δ / 2 < δ by linarith), hN.eventually_gt_atTop 0] with j h1 h2
    rw [lt_div_iff₀ (by exact_mod_cast h2)] at h1
    exact h1.le
  let ek : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have ek0 : ∀ k, 0 < ek k := fun k => by positivity
  have ekl : Tendsto ek atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- good points far out in the sequence
  have step : ∀ k, ∃ᶠ j in atTop, 0 < N j ∧ 0 < D j ∧ ∃ p ∈ Bad j, ∃ q : Matrix (Fin (N j)) s ℝ × Matrix (Fin (D j)) s ℝ,
      ∃ U ∈ frames (Fin (N j)) s, (p.1, q) ∉ odd ρ (N j) (D j) (ek k) ∧
        sqn (aux p.2.1 U q - (p.2.2.2 - marks p.1 * p.2.2.1)) ≤ ek k * N j := fun k => by
    obtain ⟨n₀, H⟩ := pick (ρ := ρ) s hρ c0 C0 (show 0 < δ + 1 by positivity) (ek0 k)
    have small := (odd_small (s := s) hρ hN hD2 (ek0 k)).eventually_lt_const (show 0 < c / 16 by positivity)
    refine (hfr.and_eventually ((hN.eventually_ge_atTop n₀).and ((hD2.eventually_ge_atTop (Fintype.card s)).and
      ((hN.eventually_gt_atTop 0).and ((hD2.eventually_gt_atTop 0).and (hD1.and small)))))).mono ?_
    rintro j ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h4, h5, H (N j) (D j) h2 h3 h6 h7.le (Bad j) (hc j) (hb j) h1⟩
  obtain ⟨φ₀, hφ₀, hstep⟩ := extraction_forall_of_frequently step
  choose n0 d0 p hp q U hU hodd herr using hstep
  -- a subsequence with convergent parameters
  have kM : ∀ {ι τ : Type} [Fintype ι] [Fintype τ] (b : ℝ), IsCompact {M : Matrix ι τ ℝ | sqn M ≤ b} := fun b =>
    compact_sqn (isClosed_le continuous_sqn continuous_const) fun _ h => h
  have bA : ∀ k, sqn ((p k).2.1ᵀ * (p k).2.1) ≤ C ^ 2 * C ^ 2 := fun k => by
    refine (sqn_mul _ _).trans ?_
    rw [sqn_transpose]
    exact mul_le_mul (hb _ _ (hp k)).1 (hb _ _ (hp k)).1 (sqn_nonneg _) (sq_nonneg _)
  obtain ⟨⟨A, L⟩, -, φ₁, hφ₁, hAL⟩ := ((kM (ι := s) (τ := s) (C ^ 2 * C ^ 2)).prod (kM (ι := η) (τ := s) (C ^ 2))).tendsto_subseq
    (x := fun k => ((p k).2.1ᵀ * (p k).2.1, (p k).2.2.1)) fun k => ⟨bA k, (hb _ _ (hp k)).2.1⟩
  have lA : Tendsto (fun k => (p (φ₁ k)).2.1ᵀ * (p (φ₁ k)).2.1) atTop (𝓝 A) := (continuous_fst.tendsto _).comp hAL
  have lL : Tendsto (fun k => (p (φ₁ k)).2.2.1) atTop (𝓝 L) := (continuous_snd.tendsto _).comp hAL
  have hφ₁' := hφ₁.tendsto_atTop
  have psdA : A.PosSemidef := isClosed_psd.mem_of_tendsto lA (Eventually.of_forall fun k => gram_psd _)
  -- the approximating rows
  let n : ℕ → ℕ := fun k => N (φ₀ (φ₁ k))
  have nn : ∀ k, 0 < n k := fun k => n0 (φ₁ k)
  have nr : ∀ k, (0 : ℝ) < n k := fun k => by exact_mod_cast nn k
  have pu : ∀ k, IsProbabilityMeasure (unif (n k)) := fun k => unif_prob (nn k)
  let Dk : ∀ k, Matrix (Fin (n k)) s ℝ := fun k => -(U (φ₁ k) * (q (φ₁ k)).2ᵀ * (p (φ₁ k)).2.1)
  let xk : ∀ k, Fin (n k) → Tri s η κ := fun k i => (((q (φ₁ k)).1 i, (p (φ₁ k)).1 i), Dk k i)
  let Yk : ∀ k, Fin (n k) → s → ℝ := fun k i => (p (φ₁ k)).2.2.2 i
  have disc : ∀ k {E : Type} [NormedAddCommGroup E] (f : Fin (n k) → E), MemLp f 2 (unif (n k)) := fun k E _ f => MemLp.of_discrete
  have ekl' : Tendsto (fun k => ek (φ₁ k)) atTop (𝓝 0) := ekl.comp hφ₁'
  -- the noise and the rows
  have b2 := base_two (s := s) hρ
  let wk : ∀ k, Fin (n k) → (s → ℝ) × Row η κ := fun k i => ((q (φ₁ k)).1 i, (p (φ₁ k)).1 i)
  have far : ∀ k, W2 ((unif (n k)).map fun i => code (wk k i)) ((base s ρ).map code) < ENNReal.ofReal (ek (φ₁ k)) := fun k => by
    have := hodd (φ₁ k)
    unfold odd at this
    rw [mem_union, not_or] at this
    exact not_le.1 this.1
  have codes := of_W2 (μ := fun k => lawOf (unif (n k)) (rowsOf_meas fun i => code (wk k i)))
    (ν := lawOf (base s ρ) code_cont.measurable) (e := fun k => ek (φ₁ k))
    (fun k => (memLp_map_measure_iff aestronglyMeasurable_id (rowsOf_meas _).aemeasurable).2 (disc k _))
    ((memLp_map_measure_iff aestronglyMeasurable_id code_cont.measurable.aemeasurable).2 (code_two measurable_id b2.1 b2.2))
    (fun k => (ek0 _).le) ekl' far
  have lawlim : Tendsto (fun k => lawOf (unif (n k)) (rowsOf_meas (wk k))) atTop (𝓝 (⟨base s ρ, inferInstance⟩ : ProbabilityMeasure ((s → ℝ) × Row η κ))) := by
    refine weak_of_code code_closed (codes.1.congr fun k => Subtype.ext ?_)
    exact (Measure.map_map code_cont.measurable (rowsOf_meas (wk k))).symm
  have coord : ∀ j : s ⊕ η ⊕ κ, Tendsto (fun k => ∫ i, raw (wk k i) j ^ 2 ∂(unif (n k))) atTop (𝓝 (∫ x, raw x j ^ 2 ∂(base s ρ))) := fun j => by
    have h := codes.2 (Fintype.equivFin _ j)
    have m : Measurable fun x : Fin (dims s η κ) → ℝ => x (Fintype.equivFin _ j) ^ 2 := (measurable_pi_apply _).pow_const 2
    have e1 : ∫ x, x (Fintype.equivFin _ j) ^ 2 ∂(lawOf (base s ρ) (code_cont (s := s) (η := η) (κ := κ)).measurable : Measure (Fin (dims s η κ) → ℝ)) =
        ∫ x, raw x j ^ 2 ∂(base s ρ) := by
      refine (integral_map code_cont.measurable.aemeasurable m.aestronglyMeasurable).trans ?_
      simp [code]
    have e2 : ∀ k, ∫ x, x (Fintype.equivFin _ j) ^ 2 ∂(lawOf (unif (n k)) (rowsOf_meas fun i => code (wk k i)) : Measure (Fin (dims s η κ) → ℝ)) =
        ∫ i, raw (wk k i) j ^ 2 ∂(unif (n k)) := fun k => by
      refine (integral_map (rowsOf_meas _).aemeasurable m.aestronglyMeasurable).trans ?_
      simp [code]
    rw [e1] at h
    exact h.congr e2
  have zl : ∀ i, Tendsto (fun k => ∫ r, (q (φ₁ k)).1 r i ^ 2 ∂(unif (n k))) atTop (𝓝 (∫ z, z i ^ 2 ∂(gv s))) := fun i => by
    have h := coord (.inl i)
    have e : ∫ x : (s → ℝ) × Row η κ, raw x (.inl i) ^ 2 ∂(base s ρ) = ∫ z, z i ^ 2 ∂(gv s) :=
      moved (f := fun z : s → ℝ => z i) (measurePreserving_fst (μ := gv s) (ν := ρ)) (memLp_pi_iff.1 gv_two i)
    rw [e] at h
    exact h
  have tl : ∀ j, Tendsto (fun k => ∫ r, ((p (φ₁ k)).1 r).1 j ^ 2 ∂(unif (n k))) atTop (𝓝 (∫ b, b.1 j ^ 2 ∂ρ)) := fun j => by
    have h := coord (.inr (.inl j))
    have e : ∫ x : (s → ℝ) × Row η κ, raw x (.inr (.inl j)) ^ 2 ∂(base s ρ) = ∫ b, b.1 j ^ 2 ∂ρ :=
      moved (f := fun b : Row η κ => b.1 j) (measurePreserving_snd (μ := gv s) (ν := ρ)) (memLp_pi_iff.1 hρ j)
    rw [e] at h
    exact h
  -- the displacement budget
  have rate : Tendsto (fun k => (D (φ₀ (φ₁ k)) : ℝ) / n k * (1 + ek (φ₁ k) * Fintype.card s)) atTop (𝓝 δ) := by
    have h1 := (hD.comp hφ₀.tendsto_atTop).comp hφ₁'
    have h2 := h1.mul ((ekl'.mul_const (Fintype.card s : ℝ)).const_add 1)
    simpa using h2
  have bud : ∀ v : s → ℝ, ∃ β : ℕ → ℝ, (∀ k, ∫ i, (v ⬝ᵥ (xk k i).2) ^ 2 ∂(unif (n k)) ≤ β k) ∧ Tendsto β atTop (𝓝 (δ * (v ⬝ᵥ A *ᵥ v))) := fun v => by
    refine ⟨fun k => (D (φ₀ (φ₁ k)) : ℝ) / n k * (1 + ek (φ₁ k) * Fintype.card s) * (v ⬝ᵥ ((p (φ₁ k)).2.1ᵀ * (p (φ₁ k)).2.1) *ᵥ v), fun k => ?_, ?_⟩
    · have slk : ∀ j l, |spare (q (φ₁ k)).2 j l| ≤ ek (φ₁ k) := fun j l => by
        have := hodd (φ₁ k)
        unfold odd at this
        rw [mem_union, not_or] at this
        by_contra hcon
        exact this.2 (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨l, (not_le.1 hcon).le⟩⟩)
      have g := gram_bound (d0 (φ₁ k)) (ek0 _).le slk ((p (φ₁ k)).2.1 *ᵥ v)
      rw [integral_unif]
      have e1 : ∑ i, (v ⬝ᵥ (xk k i).2) ^ 2 = len ((q (φ₁ k)).2ᵀ *ᵥ ((p (φ₁ k)).2.1 *ᵥ v)) := by
        have r1 : ∀ i, v ⬝ᵥ (xk k i).2 = (Dk k *ᵥ v) i := fun i => dotProduct_comm _ _
        simp only [r1]
        have r2 : Dk k *ᵥ v = -(U (φ₁ k) *ᵥ ((q (φ₁ k)).2ᵀ *ᵥ ((p (φ₁ k)).2.1 *ᵥ v))) := by
          simp only [Dk, neg_mulVec, mulVec_mulVec, Matrix.mul_assoc]
        have r3 := frame_dot (hU (φ₁ k)) ((q (φ₁ k)).2ᵀ *ᵥ ((p (φ₁ k)).2.1 *ᵥ v))
        unfold len
        rw [← r3, r2]
        unfold dotProduct
        exact Finset.sum_congr rfl fun i _ => by rw [Pi.neg_apply]; ring
      have e2 : len ((p (φ₁ k)).2.1 *ᵥ v) = v ⬝ᵥ ((p (φ₁ k)).2.1ᵀ * (p (φ₁ k)).2.1) *ᵥ v := by
        unfold len
        rw [← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]
      rw [e1]
      refine (mul_le_mul_of_nonneg_left g (by positivity)).trans (le_of_eq ?_)
      simp only [← e2]
      have := (nr k).ne'
      field_simp
    · refine rate.mul ?_
      exact (Continuous.tendsto (by unfold dotProduct mulVec dotProduct; fun_prop : Continuous fun M : Matrix s s ℝ => v ⬝ᵥ M *ᵥ v) A).comp lA
  -- the scores
  have rl : Tendsto (fun k => rt (p (φ₁ k)).2.1) atTop (𝓝 (root A)) :=
    (root_cont A psdA).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨lA, Eventually.of_forall fun k => gram_psd _⟩)
  have near : ∀ i, Tendsto (fun k => ∫ r, (Yk k r i - full A L (xk k r) i) ^ 2 ∂(unif (n k))) atTop (𝓝 0) := fun i => by
    let g₁ : ℕ → ℝ := fun k => ek (φ₁ k)
    let g₂ : ℕ → ℝ := fun k => (∑ j, ∫ r, (q (φ₁ k)).1 r j ^ 2 ∂(unif (n k))) * sqn (rt (p (φ₁ k)).2.1 - root A)
    let g₃ : ℕ → ℝ := fun k => (∑ j, ∫ r, ((p (φ₁ k)).1 r).1 j ^ 2 ∂(unif (n k))) * sqn ((p (φ₁ k)).2.2.1 - L)
    have l2 : Tendsto g₂ atTop (𝓝 0) := by
      have a1 := tendsto_finsetSum Finset.univ fun j _ => zl j
      have a2 : Tendsto (fun k => sqn (rt (p (φ₁ k)).2.1 - root A)) atTop (𝓝 0) := by
        have := (continuous_sqn.tendsto _).comp (rl.sub_const (root A))
        rwa [sub_self, sqn_zero] at this
      simpa using a1.mul a2
    have l3 : Tendsto g₃ atTop (𝓝 0) := by
      have a1 := tendsto_finsetSum Finset.univ fun j _ => tl j
      have a2 : Tendsto (fun k => sqn ((p (φ₁ k)).2.2.1 - L)) atTop (𝓝 0) := by
        have := (continuous_sqn.tendsto _).comp (lL.sub_const L)
        rwa [sub_self, sqn_zero] at this
      simpa using a1.mul a2
    have lim : Tendsto (fun k => 3 * (g₁ k + g₂ k + g₃ k)) atTop (𝓝 0) := by
      simpa using ((ekl'.add l2).add l3).const_mul 3
    refine squeeze_zero (fun k => integral_nonneg fun _ => sq_nonneg _) (fun k => ?_) lim
    let E₁ : Matrix (Fin (n k)) s ℝ := -(aux (p (φ₁ k)).2.1 (U (φ₁ k)) (q (φ₁ k)) - ((p (φ₁ k)).2.2.2 - marks (p (φ₁ k)).1 * (p (φ₁ k)).2.2.1))
    let E₂ : Matrix (Fin (n k)) s ℝ := (q (φ₁ k)).1 * (rt (p (φ₁ k)).2.1 - root A)
    let E₃ : Matrix (Fin (n k)) s ℝ := marks (p (φ₁ k)).1 * ((p (φ₁ k)).2.2.1 - L)
    have id1 : (p (φ₁ k)).2.2.2 - ((q (φ₁ k)).1 * root A + marks (p (φ₁ k)).1 * L + Dk k) = E₁ + E₂ + E₃ := by
      simp only [E₁, E₂, E₃, Dk, aux, Matrix.mul_sub]
      abel
    have id2 : ∀ r, Yk k r i - full A L (xk k r) i = (E₁ + E₂ + E₃) r i := fun r => by
      rw [← id1]
      have v1 : (root A *ᵥ (q (φ₁ k)).1 r) i = ((q (φ₁ k)).1 * root A) r i := by
        rw [Matrix.mul_apply]
        unfold mulVec dotProduct
        refine Finset.sum_congr rfl fun j _ => ?_
        have : root A i j = root A j i := congrFun (congrFun (root_symm A) j) i
        change root A i j * _ = _ * root A j i
        rw [this, mul_comm]
      have v2 : (Lᵀ *ᵥ ((p (φ₁ k)).1 r).1) i = (marks (p (φ₁ k)).1 * L) r i := by
        rw [Matrix.mul_apply]
        unfold mulVec dotProduct marks
        exact Finset.sum_congr rfl fun j _ => mul_comm (L j i) _
      change (p (φ₁ k)).2.2.2 r i - ((root A *ᵥ (q (φ₁ k)).1 r) i + (Lᵀ *ᵥ ((p (φ₁ k)).1 r).1) i + Dk k r i) = _
      rw [v1, v2]
      rfl
    simp only [id2]
    refine (entry_int_le (E₁ + E₂ + E₃) i).trans ?_
    have iv : (0 : ℝ) < (n k : ℝ)⁻¹ := inv_pos.2 (nr k)
    refine (mul_le_mul_of_nonneg_left (sqn_three E₁ E₂ E₃) iv.le).trans ?_
    have h1 : (n k : ℝ)⁻¹ * sqn E₁ ≤ g₁ k := by
      rw [inv_mul_le_iff₀ (nr k)]
      simp only [E₁, sqn_neg]
      exact (herr (φ₁ k)).trans (le_of_eq (mul_comm _ _))
    have h2 : (n k : ℝ)⁻¹ * sqn E₂ ≤ g₂ k := by
      simp only [g₂]
      rw [rows_sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (sqn_mul _ _) iv.le
    have h3 : (n k : ℝ)⁻¹ * sqn E₃ ≤ g₃ k := by
      simp only [g₃]
      have := rows_sq (marks (p (φ₁ k)).1)
      unfold marks at this
      simp only [of_apply] at this
      rw [this, mul_assoc]
      exact mul_le_mul_of_nonneg_left (sqn_mul _ _) iv.le
    linarith
  have app : Approach ρ δ A L (fun k => unif (n k)) xk Yk :=
    { psd := psdA
      mx := fun k => rowsOf_meas _
      mY := fun k => rowsOf_meas _
      law := lawlim
      z2 := fun k => disc k _
      t2 := fun k => disc k _
      d2 := fun k => disc k _
      y2 := fun k => disc k _
      marks := hρ
      zlim := zl
      tlim := tl
      budget := bud
      near := near }
  obtain ⟨φ₂, hφ₂, π, fits, weak, sat⟩ := app.limit
  have hφ₂' := hφ₂.tendsto_atTop
  refine ⟨φ₀ ∘ φ₁ ∘ φ₂, hφ₀.comp (hφ₁.comp hφ₂), fun k => n0 _, fun k => p (φ₁ (φ₂ k)), fun k => hp _, A, L, π, lA.comp hφ₂', lL.comp hφ₂', fits,
    fun F => ?_, fun j => (tl j).comp hφ₂', sat⟩
  have w := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 weak F
  have e : ∫ x, F x ∂(lawOf (π : Measure (Tri s η κ)) ((measurable_snd.comp measurable_fst).prodMk (full_cont A L).measurable) : Measure (Row η κ × (s → ℝ))) =
      ∫ x, F (x.1.2, full A L x) ∂(π : Measure (Tri s η κ)) :=
    integral_map ((measurable_snd.comp measurable_fst).prodMk (full_cont A L).measurable).aemeasurable F.continuous.measurable.aestronglyMeasurable
  rw [e] at w
  exact w

end MNL
