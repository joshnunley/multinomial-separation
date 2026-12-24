import Classes

/-! **Average losses.** For a convex Lipschitz loss of the scores of a row, bounded coefficients on the sample
cost asymptotically at least the population loss of a fit, and every fit is attained. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

/-- **The weak law of large numbers** for independent copies. -/
theorem weak_law {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {f : X → ℝ} (hf : MemLp f 2 ν) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {ε : ℝ} (ε0 : 0 < ε) :
    Tendsto (fun j => (Measure.pi fun _ : Fin (N j) => ν).real {w | ε ≤ |(N j : ℝ)⁻¹ * ∑ i, f (w i) - ∫ x, f x ∂ν|}) atTop (𝓝 0) := by
  have bound : ∀ n : ℕ, 0 < n → (Measure.pi fun _ : Fin n => ν).real {w | ε ≤ |(n : ℝ)⁻¹ * ∑ i, f (w i) - ∫ x, f x ∂ν|} ≤ (n : ℝ)⁻¹ * (Var[f; ν] / ε ^ 2) := fun n hn => by
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have co : ∀ i : Fin n, MemLp (fun w : Fin n → X => f (w i)) 2 (Measure.pi fun _ : Fin n => ν) := fun i => hf.comp_measurePreserving (measurePreserving_eval _ i)
    obtain ⟨S, hS⟩ : ∃ S : (Fin n → X) → ℝ, S = fun w => (n : ℝ)⁻¹ * ∑ i, f (w i) := ⟨_, rfl⟩
    have mS : MemLp S 2 (Measure.pi fun _ : Fin n => ν) := by rw [hS]; exact (memLp_finsetSum _ fun i _ => co i).const_mul _
    have eS : ∫ w, S w ∂(Measure.pi fun _ : Fin n => ν) = ∫ x, f x ∂ν := by
      rw [hS, integral_const_mul, integral_finsetSum _ fun i _ => (co i).integrable one_le_two]
      have : ∀ i : Fin n, ∫ w : Fin n → X, f (w i) ∂(Measure.pi fun _ : Fin n => ν) = ∫ x, f x ∂ν := fun i => by
        have mp := measurePreserving_eval (fun _ : Fin n => ν) i
        have q : ∫ x, f x ∂((Measure.pi fun _ : Fin n => ν).map (Function.eval i)) = ∫ w : Fin n → X, f (w i) ∂(Measure.pi fun _ : Fin n => ν) :=
          integral_map mp.measurable.aemeasurable (by rw [mp.map_eq]; exact hf.aestronglyMeasurable)
        rw [mp.map_eq] at q
        exact q.symm
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ n0.ne', one_mul]
    have vS : Var[S; Measure.pi fun _ : Fin n => ν] = (n : ℝ)⁻¹ * Var[f; ν] := by
      have v := variance_sum_pi (μ := fun _ : Fin n => ν) (X := fun _ => f) fun _ => hf
      have e : S = fun w => (n : ℝ)⁻¹ * (∑ i, fun w : Fin n → X => f (w i)) w := by rw [hS]; funext w; rw [Finset.sum_apply]
      rw [e, variance_const_mul, v, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have ch := meas_ge_le_variance_div_sq mS ε0
    rw [eS, vS] at ch
    have goal : (Measure.pi fun _ : Fin n => ν).real {w | ε ≤ |S w - ∫ x, f x ∂ν|} ≤ (n : ℝ)⁻¹ * (Var[f; ν] / ε ^ 2) := ?_
    · rw [hS] at goal; exact goal
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ch).trans (le_of_eq ?_)
    rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (by positivity) (variance_nonneg _ _)) (by positivity)), mul_div_assoc]
  have lim : Tendsto (fun j => (N j : ℝ)⁻¹ * (Var[f; ν] / ε ^ 2)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)).mul_const (Var[f; ν] / ε ^ 2)
  exact squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ((hN.eventually_gt_atTop 0).mono fun j hj => bound (N j) hj) lim

variable {s η κ : Type} [Fintype s] [DecidableEq s] [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η}

/-- **A convex Lipschitz loss** of the scores of a row, given the label. -/
structure Toll (g : κ → (s → ℝ) → ℝ) (C : ℝ) : Prop where
  conv : ∀ l, ConvexOn ℝ univ (g l)
  nonneg : ∀ l y, 0 ≤ g l y
  lip : ∀ l y y', |g l y - g l y'| ≤ C * √(len (y - y'))

/-- The average loss of a sample. -/
def bill (g : κ → (s → ℝ) → ℝ) {n : ℕ} (τ : Rows η κ n) (Y : Matrix (Fin n) s ℝ) : ℝ := (n : ℝ)⁻¹ * ∑ r, g (τ r).2 (Y r)

variable {g : κ → (s → ℝ) → ℝ} {C : ℝ}

theorem len_le (y : s → ℝ) : √(len y) ≤ √(Fintype.card s) * ‖y‖ := by
  rw [← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  unfold len dotProduct
  refine (Finset.sum_le_sum fun i _ => (?_ : y i * y i ≤ ‖y‖ ^ 2)).trans ?_
  · rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm y i) 2
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem Toll.cont (T : Toll g C) (l : κ) : Continuous (g l) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  have h : Tendsto (fun y => C * √(len (y - y₀))) (𝓝 y₀) (𝓝 0) := by
    have c : Continuous fun y : s → ℝ => C * √(len (y - y₀)) := by unfold len dotProduct; fun_prop
    have := c.tendsto y₀
    simpa [len] using this
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun y => by rw [Real.dist_eq]; exact T.lip l y y₀) h)

theorem Toll.joint (T : Toll g C) : Continuous fun p : Row η κ × (s → ℝ) => g p.1.2 p.2 := by
  have h : Continuous fun q : κ × (s → ℝ) => g q.1 q.2 := continuous_prod_of_discrete_left.2 fun l => T.cont l
  exact h.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)

theorem Toll.bound (T : Toll g C) (l : κ) (y : s → ℝ) : g l y ≤ ∑ l, g l 0 + |C| * √(Fintype.card s) * ‖y‖ := by
  have a1 := T.lip l y 0
  have a2 : g l 0 ≤ ∑ l, g l 0 := Finset.single_le_sum (f := fun l => g l 0) (fun l _ => T.nonneg l 0) (Finset.mem_univ _)
  have a3 := len_le y
  have a4 : C * √(len (y - 0)) ≤ |C| * √(Fintype.card s) * ‖y‖ := by
    rw [sub_zero, mul_assoc]
    exact mul_le_mul (le_abs_self C) a3 (Real.sqrt_nonneg _) (abs_nonneg C)
  linarith [(abs_le.1 a1).2]

theorem Toll.two (T : Toll g C) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {b : Ω → Row η κ} (mb : Measurable b) {Y : Ω → s → ℝ} (mY : Measurable Y) (h : MemLp Y 2 P) :
    MemLp (fun ω => g (b ω).2 (Y ω)) 2 P := by
  have m : Measurable fun ω => g (b ω).2 (Y ω) := T.joint.measurable.comp (mb.prodMk mY)
  obtain ⟨K, hK⟩ : ∃ K, K = ∑ l, g l 0 := ⟨_, rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K', K' = |C| * √(Fintype.card s) := ⟨_, rfl⟩
  have h1 : MemLp (fun ω => K' * ‖Y ω‖) 2 P := h.norm.const_mul K'
  have h2 : MemLp (fun _ : Ω => K) 2 P := memLp_const K
  have hb : MemLp (fun ω => K + K' * ‖Y ω‖) 2 P := h2.add h1
  refine hb.of_le m.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  have a := T.bound (b ω).2 (Y ω)
  rw [← hK, ← hK'] at a
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (T.nonneg _ _)]
  exact a.trans (le_abs_self _)

theorem Toll.int (T : Toll g C) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {b : Ω → Row η κ} (mb : Measurable b) {Y : Ω → s → ℝ} (mY : Measurable Y) (h : MemLp Y 2 P) :
    Integrable (fun ω => g (b ω).2 (Y ω)) P := (T.two mb mY h).integrable one_le_two

/-- The scores of a fit in standard form. -/
def pred (A : Matrix s s ℝ) (L : Matrix η s ℝ) (r : (s → ℝ) × Row η κ → s → ℝ) (ω : (s → ℝ) × Row η κ) : s → ℝ := root A *ᵥ ω.1 + Lᵀ *ᵥ ω.2.1 + r (seen A ω)

/-- The population loss of a fit. -/
def mean (g : κ → (s → ℝ) → ℝ) (ρ : Measure (Row η κ)) (A : Matrix s s ℝ) (L : Matrix η s ℝ) (r : (s → ℝ) × Row η κ → s → ℝ) : ℝ := ∫ ω, g ω.2.2 (pred A L r ω) ∂(base s ρ)

theorem Fits.score_meas {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix s s ℝ} {N R : Ω → s → ℝ} {b : Ω → Row η κ} (h : Fits ρ δ A P N b R) (L : Matrix η s ℝ) :
    Measurable fun ω => N ω + Lᵀ *ᵥ (b ω).1 + R ω := (h.mN.add ((mulVec_cont _).measurable.comp (measurable_fst.comp h.mb))).add h.mR

theorem gauss_two (A : Matrix s s ℝ) : MemLp (fun x : s → ℝ => x) 2 (gauss A) := by
  unfold gauss
  refine (memLp_map_measure_iff (g := fun x : s → ℝ => x) measurable_id.aestronglyMeasurable (mulVec_cont (root A)).measurable.aemeasurable).2 ?_
  exact memLp_mulVec (R := fun z : s → ℝ => z) (root A) gv_two

theorem Fits.noise_two {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix s s ℝ} {N R : Ω → s → ℝ} {b : Ω → Row η κ} (h : Fits ρ δ A P N b R) : MemLp N 2 P :=
  (gauss_two A).comp_measurePreserving ((measurePreserving_fst (μ := gauss A) (ν := ρ)).comp h.seen_law)

theorem Fits.marks_two {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix s s ℝ} {N R : Ω → s → ℝ} {b : Ω → Row η κ} (hρ : MemLp (fun b : Row η κ => b.1) 2 ρ) (h : Fits ρ δ A P N b R) :
    MemLp (fun ω => (b ω).1) 2 P := hρ.comp_measurePreserving ((measurePreserving_snd (μ := gauss A) (ν := ρ)).comp h.seen_law)

theorem Fits.score_two {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix s s ℝ} {N R : Ω → s → ℝ} {b : Ω → Row η κ} (hρ : MemLp (fun b : Row η κ => b.1) 2 ρ) (h : Fits ρ δ A P N b R) (L : Matrix η s ℝ) :
    MemLp (fun ω => N ω + Lᵀ *ᵥ (b ω).1 + R ω) 2 P := (h.noise_two.add (memLp_mulVec Lᵀ (h.marks_two hρ))).add h.sq

/-- **A fit with extra randomness loses at least as much as its standard form.** -/
theorem Toll.standard (T : Toll g C) (hρ : MemLp (fun b : Row η κ => b.1) 2 ρ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix s s ℝ} {N R : Ω → s → ℝ} {b : Ω → Row η κ}
    (h : Fits ρ δ A P N b R) (L : Matrix η s ℝ) :
    ∃ r, Fit ρ δ A r ∧ mean g ρ A L r ≤ ∫ ω, g (b ω).2 (N ω + Lᵀ *ᵥ (b ω).1 + R ω) ∂P ∧
      ∀ v : s → ℝ, ∫ ω, (v ⬝ᵥ R ω) ^ 2 ∂P = ∫ ω, (v ⬝ᵥ r (seen A ω)) ^ 2 ∂(base s ρ) + ∫ ω, (v ⬝ᵥ (R ω - r (N ω, b ω))) ^ 2 ∂P := by
  obtain ⟨r, h1, -, h3, h4⟩ := h.standard
  refine ⟨r, h1, ?_, h4⟩
  have c : Continuous fun p : ((s → ℝ) × Row η κ) × (s → ℝ) => (p.1.2, p.1.1 + Lᵀ *ᵥ p.1.2.1 + p.2) :=
    (continuous_snd.comp continuous_fst).prodMk (((continuous_fst.comp continuous_fst).add (continuous_const.matrix_mulVec (continuous_fst.comp (continuous_snd.comp continuous_fst)))).add continuous_snd)
  refine h3 (fun a y => g a.2.2 (a.1 + Lᵀ *ᵥ a.2.1 + y)) (T.joint.comp c).measurable (fun a => ?_) (fun a => (T.cont _).comp (continuous_const.add continuous_id)) (T.int h.mb (h.score_meas L) (h.score_two hρ L)) (T.int h1.2.mb (h1.2.score_meas L) (h1.2.score_two hρ L))
  exact (T.conv a.2.2).comp_affineMap (AffineMap.const ℝ (s → ℝ) (a.1 + Lᵀ *ᵥ a.2.1) + AffineMap.id ℝ (s → ℝ))

theorem bill_emp {n : ℕ} (T : Toll g C) (τ : Rows η κ n) (Y : Matrix (Fin n) s ℝ) : ∫ x, g x.1.2 x.2 ∂(empLaw τ Y) = bill g τ Y := by
  have m : Measurable fun i => (τ i, Y i) := measurable_of_countable _
  have : ∫ x, g x.1.2 x.2 ∂(empLaw τ Y) = ∫ i, g (τ i).2 (Y i) ∂(unif n) := integral_map m.aemeasurable T.joint.measurable.aestronglyMeasurable
  rw [this, integral_unif]; rfl

theorem bill_cont {n : ℕ} (T : Toll g C) : Continuous fun z : Rows η κ n × Matrix (Fin n) s ℝ => bill g z.1 z.2 := by
  unfold bill
  refine continuous_const.mul (continuous_finsetSum _ fun r _ => ?_)
  have c : Continuous fun z : Rows η κ n × Matrix (Fin n) s ℝ => (z.1 r, z.2 r) := ((continuous_apply r).comp continuous_fst).prodMk ((continuous_apply r).comp continuous_snd)
  exact T.joint.comp c

/-- **The loss of the limit** is at most the limit of the losses. -/
theorem Reached.toll (T : Toll g C) (hρ : MemLp (fun b : Row η κ => b.1) 2 ρ) {N D : ℕ → ℕ} {ψ : ℕ → ℕ} {p : ∀ k, Point s η κ (N (ψ k)) (D (ψ k))} {A : Matrix s s ℝ} {L : Matrix η s ℝ}
    {π : ProbabilityMeasure (Tri s η κ)} (h : Reached ρ δ ψ p A L π) {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀)) (hp : ∀ k, bill g (p k).1 (p k).2.2.2 ≤ c k) :
    ∫ x, g x.1.2.2 (full A L x) ∂(π : Measure (Tri s η κ)) ≤ c₀ := by
  have I := T.int h.fit.mb (h.fit.score_meas L) (h.fit.score_two hρ L)
  have cf : Continuous fun x : Tri s η κ => g x.1.2.2 (full A L x) := T.joint.comp ((continuous_snd.comp continuous_fst).prodMk (full_cont A L))
  have cut : ∀ M : ℕ, ∫ x, min (g x.1.2.2 (full A L x)) M ∂(π : Measure (Tri s η κ)) ≤ c₀ := fun M => by
    let F : BoundedContinuousFunction (Row η κ × (s → ℝ)) ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun q => min (g q.1.2 q.2) M) (T.joint.min continuous_const) M fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (T.nonneg _ _) (Nat.cast_nonneg M))]
      exact min_le_right _ _
    refine le_of_tendsto_of_tendsto (h.weak F) hc (Eventually.of_forall fun k => ?_)
    have pu := unif_prob (h.pos k)
    have m : Measurable fun i => ((p k).1 i, (p k).2.2.2 i) := measurable_of_countable _
    refine le_trans ?_ (hp k)
    rw [← bill_emp T]
    have e1 : ∫ x, F x ∂(empLaw (p k).1 (p k).2.2.2) = ∫ i, F ((p k).1 i, (p k).2.2.2 i) ∂(unif (N (ψ k))) := integral_map m.aemeasurable F.continuous.measurable.aestronglyMeasurable
    have e2 : ∫ x, g x.1.2 x.2 ∂(empLaw (p k).1 (p k).2.2.2) = ∫ i, g ((p k).1 i).2 ((p k).2.2.2 i) ∂(unif (N (ψ k))) := integral_map m.aemeasurable T.joint.measurable.aestronglyMeasurable
    change ∫ x, F x ∂(empLaw (p k).1 (p k).2.2.2) ≤ _
    rw [e1, e2]
    exact integral_mono .of_finite .of_finite fun i => min_le_left _ _
  refine le_of_tendsto (tendsto_integral_of_dominated_convergence (F := fun (M : ℕ) x => min (g x.1.2.2 (full A L x)) M) (fun x => g x.1.2.2 (full A L x))
    (fun M => (cf.min continuous_const).measurable.aestronglyMeasurable) I (fun M => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)) (Eventually.of_forall cut)
  · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (T.nonneg _ _) (Nat.cast_nonneg M))]
    exact min_le_left _ _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (g x.1.2.2 (full A L x))] with M hM
    exact (min_eq_left hM).symm

/-- Coefficients with parameters in `B`, average loss at most `c`, and in the set `Z`. -/
def lossy (g : κ → (s → ℝ) → ℝ) (B : Set (Matrix s s ℝ × Matrix η s ℝ)) (c : ℝ) {n d : ℕ} (Z : Set (Point s η κ n d)) : Set (Point s η κ n d) :=
  {p | ((p.2.1ᵀ * p.2.1, p.2.2.1) ∈ B ∧ bill g p.1 p.2.2.2 ≤ c) ∧ p ∈ Z}

/-- **Necessity for average losses.** Frequent coefficients in a bounded closed set have a population fit in the limit. -/
theorem reach_toll (hρ : Model ρ o) (δ0 : 0 < δ) (T : Toll g C) {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ))
    {B : Set (Matrix s s ℝ × Matrix η s ℝ)} (cB : IsClosed B) {K : ℝ} (hB : ∀ p ∈ B, p.1.trace + sqn p.2 ≤ K) {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀))
    {Z : ∀ j, Set (Point s η κ (N j) (D j))} (cZ : ∀ j, IsClosed (Z j)) (hP : ¬Tendsto (fun j => (data ρ (N j) (D j)).real (hits (lossy g B (c j) (Z j)))) atTop (𝓝 0)) :
    ∃ (ψ : ℕ → ℕ) (p : ∀ k, Point s η κ (N (ψ k)) (D (ψ k))) (A : Matrix s s ℝ) (L : Matrix η s ℝ) (π : ProbabilityMeasure (Tri s η κ)),
      (∀ k, p k ∈ Z (ψ k)) ∧ Reached ρ δ ψ p A L π ∧ (A, L) ∈ B ∧ ∫ x, g x.1.2.2 (full A L x) ∂(π : Measure (Tri s η κ)) ≤ c₀ := by
  have nκ : Nonempty κ := ⟨(ρ.nonempty_of_neZero.some).2⟩
  obtain ⟨p₁, p0, hp⟩ := hρ.label_low
  have cl : ∀ j, IsClosed (lossy g B (c j) (Z j)) := fun j => by
    have c1 : Continuous fun p : Point s η κ (N j) (D j) => p.2.1 := continuous_fst.comp continuous_snd
    have c2 : Continuous fun p : Point s η κ (N j) (D j) => p.2.2.1 := continuous_fst.comp (continuous_snd.comp continuous_snd)
    have c3 : Continuous fun p : Point s η κ (N j) (D j) => (p.1, p.2.2.2) := continuous_fst.prodMk (continuous_snd.comp (continuous_snd.comp continuous_snd))
    exact ((cB.preimage ((c1.matrix_transpose.matrix_mul c1).prodMk c2)).inter (isClosed_le ((bill_cont T).comp c3) continuous_const)).inter (cZ j)
  obtain ⟨ψ, p, A, L, π, h1, h2⟩ := reach (o := o) hρ δ0 hN hD cl (c := K)
    (fun j p hp => by have := hB _ hp.1.1; have h2 := sqn_nonneg p.2.2.1; rw [← sqn_trace] at this; linarith) p0 hp
    (fun M => ⟨K, fun j _ p hp _ _ => by have := hB _ hp.1.1; have h2 := sqn_nonneg p.2.1; rw [← sqn_trace] at this; linarith⟩) hP
  exact ⟨ψ, p, A, L, π, fun k => (h1 k).2, h2, cB.mem_of_tendsto (h2.gram.prodMk_nhds h2.coef) (Eventually.of_forall fun k => (h1 k).1.1),
    h2.toll T hρ.two (hc.comp h2.mono.tendsto_atTop) fun k => (h1 k).1.2⟩

theorem Toll.family (T : Toll g C) (C0 : 0 ≤ C) (L : Matrix η s ℝ) (n : ℕ) : Family n (fun (τ : Rows η κ n) (Y : Matrix (Fin n) s ℝ) => bill g τ (Y + marks τ * L)) C := by
  refine ⟨?_, fun τ => ⟨convex_univ, fun Y _ Y' _ a b a0 b0 hab => ?_⟩, fun τ Y Y' => ?_⟩
  · exact (bill_cont T).comp (continuous_fst.prodMk (continuous_snd.add ((marks_cont.comp continuous_fst).matrix_mul continuous_const)))
  · unfold bill
    have e : ∀ r, g (τ r).2 ((a • Y + b • Y' + marks τ * L) r) ≤ a * g (τ r).2 ((Y + marks τ * L) r) + b * g (τ r).2 ((Y' + marks τ * L) r) := fun r => by
      have := (T.conv (τ r).2).2 (mem_univ ((Y + marks τ * L) r)) (mem_univ ((Y' + marks τ * L) r)) a0 b0 hab
      refine le_of_eq_of_le (congrArg _ ?_) this
      funext j
      simp only [Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have : b = 1 - a := by linarith
      rw [this]; ring
    have n0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => e r) n0).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [smul_eq_mul]; ring
  · unfold bill
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
    have h1 : |∑ r, (g (τ r).2 ((Y + marks τ * L) r) - g (τ r).2 ((Y' + marks τ * L) r))| ≤ ∑ r, C * √(len ((Y - Y') r)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => (T.lip _ _ _).trans (le_of_eq ?_))
      congr 3
      funext j
      simp [Matrix.add_apply, Matrix.sub_apply]
    have h2 : (∑ r, √(len ((Y - Y') r))) ^ 2 ≤ n * sqn (Y - Y') := by
      refine (sq_sum_le_card_mul_sum_sq).trans (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_fin]
      congr 1
      unfold sqn
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Real.sq_sqrt (len_nonneg _)]
      unfold len dotProduct
      exact Finset.sum_congr rfl fun j _ => (sq _).symm
    have h3 : ∑ r, √(len ((Y - Y') r)) ≤ √n * √(sqn (Y - Y')) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
      exact Real.le_sqrt_of_sq_le h2
    rw [← Finset.mul_sum] at h1
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    calc (n : ℝ)⁻¹ * _ ≤ (n : ℝ)⁻¹ * (C * (√n * √(sqn (Y - Y')))) := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h3 C0)) (by positivity)
      _ = C / √n * √(sqn (Y - Y')) := by
        have : (n : ℝ)⁻¹ * √n = (√n)⁻¹ := by
          rw [← div_eq_inv_mul, Real.sqrt_div_self', one_div]
        rw [div_eq_mul_inv, ← this]; ring

/-- **Every fit is attained**: with high probability some coefficients with noise Gram at most `A` lose at most the
population loss of the fit, up to `ε`. -/
theorem Toll.attained (T : Toll g C) (C0 : 0 < C) (hρ : Model ρ o) (δ0 : 0 < δ) {A : Matrix s s ℝ} {r : (s → ℝ) × Row η κ → s → ℝ} (h : Fit ρ δ A r) (L : Matrix η s ℝ)
    {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ)) {ε : ℝ} (ε0 : 0 < ε) :
    Tendsto (fun j => (data ρ (N j) (D j)).real {x | ∀ Q ∈ cap A (D j), mean g ρ A L r + ε < bill g x.1 (predictor x Q L)}) atTop (𝓝 0) := by
  refine sufficiency δ0 h hN hD C0 (F := fun j τ Y => bill g τ (Y + marks τ * L)) (fun j => T.family C0.le L (N j)) (fun e e0 => ?_) ε0
  have f2 : MemLp (fun ω => g ω.2.2 (pred A L r ω)) 2 (base s ρ) := T.two h.2.mb (h.2.score_meas L) (h.2.score_two hρ.two L)
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => measureReal_mono fun w hw => ?_) (weak_law f2 hN e0)
  have hw : mean g ρ A L r + e ≤ bill g (fun i => (w i).2) (ideal A r w + marks (fun i => (w i).2) * L) := hw
  have eq : bill g (fun i => (w i).2) (ideal A r w + marks (fun i => (w i).2) * L) = ((N j : ℕ) : ℝ)⁻¹ * ∑ i, g (w i).2.2 (pred A L r (w i)) := by
    unfold bill
    congr 1
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have : (marks (fun i => (w i).2) * L) i = Lᵀ *ᵥ (w i).2.1 := by
      funext j
      simp [marks, Matrix.mul_apply, mulVec, dotProduct, mul_comm]
    change (root A *ᵥ (w i).1 + r (seen A (w i))) + (marks (fun i => (w i).2) * L) i = _
    rw [this]; unfold pred; abel
  rw [eq] at hw
  change e ≤ |_|
  refine le_trans ?_ (le_abs_self _)
  unfold mean at hw
  linarith

end MNL
