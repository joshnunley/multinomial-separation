import Free

/-! **The fitted parameters and the law of the training scores.** All unit margin fits of nearly least
cost have the parameters and the empirical law of the optimal witness. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {s η κ : Type} [Fintype s] [DecidableEq s] [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]

/-- The coded empirical law of the scores, marks and labels of the rows. -/
def trained {n : ℕ} (τ : Rows η κ n) (Y : Matrix (Fin n) s ℝ) : Measure (Fin (dims s η κ) → ℝ) := rowLaw fun i => code (Y i, τ i)

theorem far_closed {n r : ℕ} (hn : 0 < n) (ν : Measure (Fin r → ℝ)) (ε : ℝ≥0∞) : IsClosed {Y : Fin n → Fin r → ℝ | ε ≤ W2 (rowLaw Y) ν} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun Y₀ h₀ => ?_)
  have h1 : W2 (rowLaw Y₀) ν < ε := not_le.1 h₀
  obtain ⟨δ, hδ, h2⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 h1
  have hc : Continuous fun Y : Fin n → Fin r → ℝ => √((n : ℝ)⁻¹ * ∑ i, (Y i - Y₀ i) ⬝ᵥ (Y i - Y₀ i)) := by unfold dotProduct; fun_prop
  have h3 : ∀ᶠ Y in 𝓝 Y₀, √((n : ℝ)⁻¹ * ∑ i, (Y i - Y₀ i) ⬝ᵥ (Y i - Y₀ i)) < δ := by
    refine hc.continuousAt.eventually_lt continuousAt_const ?_
    simpa using hδ
  filter_upwards [h3] with Y hY
  have := rowLaw_prob hn Y₀
  refine not_le.2 (lt_of_le_of_lt ((W2_triangle _ (rowLaw Y₀) ν).trans ?_) h2)
  rw [add_comm]
  refine add_le_add le_rfl ((W2_rowLaw Y Y₀ hn).trans ?_)
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hY.le

theorem trained_closed {n d : ℕ} (hn : 0 < n) (ν : Measure (Fin (dims s η κ) → ℝ)) (ε : ℝ≥0∞) : IsClosed {p : Point s η κ n d | ε ≤ W2 (trained p.1 p.2.2.2) ν} := by
  have c3 : Continuous fun p : Point s η κ n d => p.2.2.2 := continuous_snd.comp (continuous_snd.comp continuous_snd)
  have c : Continuous fun p : Point s η κ n d => fun i => code (p.2.2.2 i, p.1 i) :=
    continuous_pi fun i => code_cont.comp (((continuous_apply i).comp c3).prodMk ((continuous_apply i).comp continuous_fst))
  exact (far_closed hn ν ε).preimage c

theorem code_size (p : (s → ℝ) × Row η κ) : len (code p) = len p.1 + len p.2.1 + 1 / 2 := by
  have e : len (code p) = len (raw p) := by
    unfold len dotProduct
    exact Equiv.sum_comp (Fintype.equivFin (s ⊕ η ⊕ κ)).symm fun j => raw p j * raw p j
  rw [e]
  unfold len dotProduct raw
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have r2 : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have : ∑ l, (if l = p.2.2 then (√2)⁻¹ else 0) * (if l = p.2.2 then (√2)⁻¹ else 0) = (1 / 2 : ℝ) := by
    rw [Finset.sum_eq_single p.2.2]
    · rw [if_pos rfl, r2]
    · intro b _ hb
      rw [if_neg hb, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [this, add_assoc]

variable {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ}

theorem coded_meas : Measurable (code (s := s) (η := η) (κ := κ)) := code_cont.measurable

/-- **Convergence in quadratic distance** along proposals that saturate the budget in the limit. -/
theorem Reached.trained {N D : ℕ → ℕ} {ψ : ℕ → ℕ} {p : ∀ k, Point s η κ (N (ψ k)) (D (ψ k))} {A : Matrix s s ℝ} {L : Matrix η s ℝ}
    {π : ProbabilityMeasure (Tri s η κ)} (hρ : MemLp (fun b : Row η κ => b.1) 2 ρ) (h : Reached ρ δ ψ p A L π)
    (sat : ∀ v : s → ℝ, δ * (v ⬝ᵥ A *ᵥ v) ≤ ∫ x, (v ⬝ᵥ x.2) ^ 2 ∂(π : Measure (Tri s η κ))) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ k in atTop, W2 (MNL.trained (p k).1 (p k).2.2.2) ((π : Measure (Tri s η κ)).map fun x => code (full A L x, x.1.2)) ≤ ENNReal.ofReal ε := by
  have pu : ∀ k, IsProbabilityMeasure (unif (N (ψ k))) := fun k => unif_prob (h.pos k)
  have mf : ∀ k, Measurable fun i => code ((p k).2.2.2 i, (p k).1 i) := fun k => measurable_of_countable _
  have mlim : Measurable fun x : Tri s η κ => code (full A L x, x.1.2) := coded_meas.comp ((full_cont A L).measurable.prodMk (measurable_snd.comp measurable_fst))
  -- the moments of the limit
  have t2 : MemLp (fun x : Tri s η κ => x.1.2.1) 2 (π : Measure (Tri s η κ)) := by
    have mp : MeasurePreserving (fun x : Tri s η κ => x.1.2) (π : Measure (Tri s η κ)) ρ := by
      have := (measurePreserving_snd (μ := gauss A) (ν := ρ)).comp h.fit.seen_law
      exact this
    exact hρ.comp_measurePreserving mp
  have n2 : MemLp (fun x : Tri s η κ => root A *ᵥ x.1.1) 2 (π : Measure (Tri s η κ)) := by
    have mp : MeasurePreserving (fun x : Tri s η κ => root A *ᵥ x.1.1) (π : Measure (Tri s η κ)) (gauss A) := by
      have := (measurePreserving_fst (μ := gauss A) (ν := ρ)).comp h.fit.seen_law
      exact this
    have q : MemLp (fun x : s → ℝ => x) 2 (gauss A) := by
      unfold gauss
      refine (memLp_map_measure_iff (g := fun x : s → ℝ => x) measurable_id.aestronglyMeasurable (mulVec_cont (root A)).measurable.aemeasurable).2 ?_
      exact memLp_mulVec (R := fun z : s → ℝ => z) (root A) (memLp_pi_iff.2 fun i => (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ i))
    exact q.comp_measurePreserving mp
  have f2 : MemLp (full A L) 2 (π : Measure (Tri s η κ)) := (n2.add (memLp_mulVec Lᵀ t2)).add h.fit.sq
  have j1 : ∀ i, Integrable (fun x => full A L x i ^ 2) (π : Measure (Tri s η κ)) := fun i => (memLp_pi_iff.1 f2 i).integrable_sq
  have j2 : ∀ i, Integrable (fun x : Tri s η κ => x.1.2.1 i ^ 2) (π : Measure (Tri s η κ)) := fun i => (memLp_pi_iff.1 t2 i).integrable_sq
  have e0 : ∀ q : (s → ℝ) × Row η κ, code q ⬝ᵥ code q = ∑ i, q.1 i ^ 2 + ∑ i, q.2.1 i ^ 2 + 1 / 2 := fun q => by
    have := code_size q
    unfold len at this
    rw [this]
    unfold dotProduct
    simp only [sq]
  have cs : Continuous fun x : Fin (dims s η κ) → ℝ => x ⬝ᵥ x := by unfold dotProduct; fun_prop
  have il : Integrable (fun x : Tri s η κ => ∑ i, full A L x i ^ 2 + ∑ i, x.1.2.1 i ^ 2 + 1 / 2) (π : Measure (Tri s η κ)) :=
    ((integrable_finsetSum _ fun i _ => j1 i).add (integrable_finsetSum _ fun i _ => j2 i)).add (integrable_const _)
  have w : Tendsto (fun k => lawOf (unif (N (ψ k))) (mf k)) atTop (𝓝 (lawOf (π : Measure (Tri s η κ)) mlim)) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun G => ?_
    let F : BoundedContinuousFunction (Row η κ × (s → ℝ)) ℝ := G.compContinuous ⟨fun q => code (q.2, q.1), code_cont.comp (continuous_snd.prodMk continuous_fst)⟩
    have a1 : ∫ x, G x ∂(lawOf (π : Measure (Tri s η κ)) mlim : Measure (Fin (dims s η κ) → ℝ)) = ∫ x, F (x.1.2, full A L x) ∂(π : Measure (Tri s η κ)) :=
      integral_map mlim.aemeasurable G.continuous.measurable.aestronglyMeasurable
    have a2 : ∀ k, ∫ x, G x ∂(lawOf (unif (N (ψ k))) (mf k) : Measure (Fin (dims s η κ) → ℝ)) = ∫ x, F x ∂(empLaw (p k).1 (p k).2.2.2) := fun k => by
      have m1 : Measurable fun i => ((p k).1 i, (p k).2.2.2 i) := measurable_of_countable _
      have b1 : ∫ x, F x ∂(empLaw (p k).1 (p k).2.2.2) = ∫ i, F ((p k).1 i, (p k).2.2.2 i) ∂(unif (N (ψ k))) :=
        integral_map m1.aemeasurable F.continuous.measurable.aestronglyMeasurable
      rw [b1]
      exact integral_map (mf k).aemeasurable G.continuous.measurable.aestronglyMeasurable
    rw [a1]
    simp only [a2]
    exact h.weak F
  refine W2_tendsto w (fun k => ?_) ?_ ?_ ε0
  · exact (integrable_map_measure cs.measurable.aestronglyMeasurable (mf k).aemeasurable).2 .of_finite
  · refine (integrable_map_measure cs.measurable.aestronglyMeasurable mlim.aemeasurable).2 (il.congr (Eventually.of_forall fun x => ?_))
    exact (e0 (full A L x, x.1.2)).symm
  · have a1 : ∫ x, x ⬝ᵥ x ∂(lawOf (π : Measure (Tri s η κ)) mlim : Measure (Fin (dims s η κ) → ℝ)) =
        ∑ i, ∫ x, full A L x i ^ 2 ∂(π : Measure (Tri s η κ)) + ∑ i, ∫ b, b.1 i ^ 2 ∂ρ + 1 / 2 := by
      have b1 : ∫ x, x ⬝ᵥ x ∂(lawOf (π : Measure (Tri s η κ)) mlim : Measure (Fin (dims s η κ) → ℝ)) = ∫ x, code (full A L x, x.1.2) ⬝ᵥ code (full A L x, x.1.2) ∂(π : Measure (Tri s η κ)) :=
        integral_map mlim.aemeasurable cs.measurable.aestronglyMeasurable
      have mp : MeasurePreserving (fun x : Tri s η κ => x.1.2) (π : Measure (Tri s η κ)) ρ := by
        have := (measurePreserving_snd (μ := gauss A) (ν := ρ)).comp h.fit.seen_law
        exact this
      rw [b1]
      simp only [e0]
      have J1 : Integrable (fun x : Tri s η κ => ∑ i, full A L x i ^ 2) (π : Measure (Tri s η κ)) := integrable_finsetSum _ fun i _ => j1 i
      have J2 : Integrable (fun x : Tri s η κ => ∑ i, x.1.2.1 i ^ 2) (π : Measure (Tri s η κ)) := integrable_finsetSum _ fun i _ => j2 i
      have J3 : Integrable (fun x : Tri s η κ => ∑ i, full A L x i ^ 2 + ∑ i, x.1.2.1 i ^ 2) (π : Measure (Tri s η κ)) := J1.add J2
      rw [integral_add J3 (integrable_const _), integral_add J1 J2,
        integral_finsetSum _ fun i _ => j1 i, integral_finsetSum _ fun i _ => j2 i]
      congr 2
      · refine Finset.sum_congr rfl fun i _ => ?_
        exact moved mp (memLp_pi_iff.1 hρ i)
      · simp
    have a2 : ∀ k, ∫ x, x ⬝ᵥ x ∂(lawOf (unif (N (ψ k))) (mf k) : Measure (Fin (dims s η κ) → ℝ)) =
        ∑ i, ∫ r, (p k).2.2.2 r i ^ 2 ∂(unif (N (ψ k))) + ∑ i, ∫ r, ((p k).1 r).1 i ^ 2 ∂(unif (N (ψ k))) + 1 / 2 := fun k => by
      have b1 : ∫ x, x ⬝ᵥ x ∂(lawOf (unif (N (ψ k))) (mf k) : Measure (Fin (dims s η κ) → ℝ)) = ∫ r, code ((p k).2.2.2 r, (p k).1 r) ⬝ᵥ code ((p k).2.2.2 r, (p k).1 r) ∂(unif (N (ψ k))) :=
        integral_map (mf k).aemeasurable cs.measurable.aestronglyMeasurable
      rw [b1]
      simp only [e0]
      rw [integral_add .of_finite .of_finite, integral_add .of_finite .of_finite, integral_finsetSum _ fun i _ => .of_finite, integral_finsetSum _ fun i _ => .of_finite]
      simp
    rw [a1]
    simp only [a2]
    exact ((tendsto_finsetSum _ fun i _ => h.sat sat i).add (tendsto_finsetSum _ fun i _ => h.marks i)).add tendsto_const_nhds

section margin
variable {o : Option η} {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ} {r : (κ → ℝ) × Row η κ → κ → ℝ}

/-- The coded law of the scores, marks and label of a witness. -/
def witLaw (ρ : Measure (Row η κ)) (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) (r : (κ → ℝ) × Row η κ → κ → ℝ) : Measure (Fin (dims κ η κ) → ℝ) :=
  (base κ ρ).map fun ω => code (out A L r ω, ω.2)

/-- The scores of any optimal fit have the law of the witness in standard form. -/
theorem same_law {P : Measure (Tri κ η κ)} [IsProbabilityMeasure P] (h : Fit ρ δ A r)
    (f : Fits ρ δ A P (fun x => root A *ᵥ x.1.1) (fun x => x.1.2) (fun x => x.2)) (e : ∀ᵐ x ∂P, x.2 = r (root A *ᵥ x.1.1, x.1.2)) :
    P.map (fun x => code (full A L x, x.1.2)) = witLaw ρ A L r := by
  let g : (κ → ℝ) × Row η κ → Fin (dims κ η κ) → ℝ := fun a => code (a.1 + Lᵀ *ᵥ a.2.1 + r a, a.2)
  have mg : Measurable g := coded_meas.comp (((measurable_fst.add ((mulVec_cont _).measurable.comp (measurable_fst.comp measurable_snd))).add h.1).prodMk measurable_snd)
  have mp := MNL.seen_law ρ A
  have e1 : witLaw ρ A L r = ((gauss A).prod ρ).map g := by
    rw [← mp.map_eq, Measure.map_map mg mp.measurable]
    rfl
  rw [e1, ← f.seen_law.map_eq, Measure.map_map mg f.seen_law.measurable]
  refine Measure.map_congr (e.mono fun x hx => ?_)
  change code (root A *ᵥ x.1.1 + Lᵀ *ᵥ x.1.2.1 + x.2, x.1.2) = code (root A *ᵥ x.1.1 + Lᵀ *ᵥ x.1.2.1 + r (root A *ᵥ x.1.1, x.1.2), x.1.2)
  rw [hx]

/-- Proposals whose parameters or training law are far from those of the witness. -/
def astray (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) (ν : Measure (Fin (dims κ η κ) → ℝ)) (ε : ℝ) (n d : ℕ) : Set (Point κ η κ n d) :=
  {p | ε ≤ sqn (p.2.1ᵀ * p.2.1 - A)} ∪ ({p | ε ≤ sqn (p.2.2.1 - L)} ∪ {p | ENNReal.ofReal ε ≤ W2 (trained p.1 p.2.2.2) ν})

theorem astray_closed (ν : Measure (Fin (dims κ η κ) → ℝ)) (ε : ℝ) {n : ℕ} (hn : 0 < n) (d : ℕ) : IsClosed (astray A L ν ε n d) := by
  have c1 : Continuous fun p : Point κ η κ n d => p.2.1 := continuous_fst.comp continuous_snd
  have c2 : Continuous fun p : Point κ η κ n d => p.2.2.1 := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have k1 : IsClosed {p : Point κ η κ n d | ε ≤ sqn (p.2.1ᵀ * p.2.1 - A)} :=
    isClosed_le continuous_const (continuous_sqn.comp ((c1.matrix_transpose.matrix_mul c1).sub continuous_const))
  have k2 : IsClosed {p : Point κ η κ n d | ε ≤ sqn (p.2.2.1 - L)} := isClosed_le continuous_const (continuous_sqn.comp (c2.sub continuous_const))
  exact k1.union (k2.union (trained_closed hn ν _))

/-- **All nearly optimal fits agree with the witness.** Here `c j` is any upper bound for the cost that
tends to the least cost `v` of the population. -/
theorem nearly_optimal (hρ : Model ρ o) (δ0 : 0 < δ) (hκ : 2 ≤ Fintype.card κ) {v : ℝ} (opt : ∀ A L, Flat A → Flat L → Passes ρ δ (even κ 1) A L → v ≤ cost o A L)
    (h : Fit ρ δ A r) (k : ∀ᵐ ω ∂(base κ ρ), Keeps (even κ 1) ω.2.2 (out A L r ω)) (fL : Flat L) (hv : cost o A L ≤ v)
    {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ)) {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 v)) {ε : ℝ} (ε0 : 0 < ε) :
    Tendsto (fun j => (data ρ (N j) (D j)).real (cheap o (even κ 1) (c j) (astray A L (witLaw ρ A L r) ε (N j) (D j)))) atTop (𝓝 0) := by
  by_contra hP
  -- closed exceptional sets also for the finitely many empty samples
  let Z : ∀ j, Set (Point κ η κ (N j) (D j)) := fun j => if 0 < N j then astray A L (witLaw ρ A L r) ε (N j) (D j) else ∅
  have cZ : ∀ j, IsClosed (Z j) := fun j => by
    by_cases hj : 0 < N j
    · simp only [Z, if_pos hj]; exact astray_closed _ ε hj _
    · simp only [Z, if_neg hj]; exact isClosed_empty
  have hP' : ¬Tendsto (fun j => (data ρ (N j) (D j)).real (cheap o (even κ 1) (c j) (Z j))) atTop (𝓝 0) := fun ht => hP (by
    refine ht.congr' ((hN.eventually_gt_atTop 0).mono fun j hj => ?_)
    simp only [Z, if_pos hj])
  obtain ⟨ψ, p, A', L', π, z, rc, fA', fL', hc', kk, hp⟩ := reach_margin hρ δ0 hN hD hc cZ hP'
  obtain ⟨e1, e2⟩ := unique_pair hρ δ0 hκ opt hp ⟨r, h, k⟩ fL' fL hc' hv
  subst e1 e2
  have opt' : ∀ A L, Meets ρ δ (wedge (even κ 1)) A L → v ≤ cost o A L := fun A L h => by
    obtain ⟨A', L', g1, g2, g3, g4⟩ := h.center (o := o) (wedge_closed _) (wedge_convex _) fun l y y' he hy j hj => by
      have := hy j hj
      rwa [he] at this
    exact (opt A' L' g1 g2 g3).trans g4
  obtain ⟨-, -, s1, s2⟩ := same_fits (o := o) δ0 (wedge_closed _) (wedge_convex _) opt' h k hv rc.fit (L₂ := L') kk hc'
  have t1 := rc.trained hρ.two (fun v => (s2 v).ge) (half_pos ε0)
  rw [same_law h rc.fit s1] at t1
  have c0 : ∀ {ι τ : Type} [Fintype ι] [Fintype τ] {M : ℕ → Matrix ι τ ℝ} {B : Matrix ι τ ℝ}, Tendsto M atTop (𝓝 B) → Tendsto (fun k => sqn (M k - B)) atTop (𝓝 0) := fun {ι τ _ _ M B} hM => by
    have := (continuous_sqn.tendsto (B - B)).comp (hM.sub_const B)
    rw [sub_self] at this
    have z : sqn (0 : Matrix ι τ ℝ) = 0 := by simp [sqn]
    rwa [z] at this
  obtain ⟨n, g1, g2, g3⟩ := (t1.and (((c0 rc.gram).eventually_lt_const ε0).and ((c0 rc.coef).eventually_lt_const ε0))).exists
  have zz := z n
  simp only [Z, if_pos (rc.pos n)] at zz
  rcases zz with h1 | h1 | h1
  · exact absurd (show ε ≤ _ from h1) (not_le.2 g2)
  · exact absurd (show ε ≤ _ from h1) (not_le.2 g3)
  · have h1 : ENNReal.ofReal ε ≤ W2 (MNL.trained (p n).1 (p n).2.2.2) (witLaw ρ A' L' r) := h1
    exact absurd (h1.trans g1) (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff ε0).2 (half_lt_self ε0)))

end margin

end MNL
