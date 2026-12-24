import Soft

/-! **The population problem of maximum likelihood.** Below the first split the loss is coercive, the least loss is
attained, and the optimal fit is unique. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

theorem gv_mean {ι : Type} [Fintype ι] (c : ι → ℝ) : ∫ z, c ⬝ᵥ z ∂(gv ι) = 0 := by
  classical
  have z : ∀ i, ∫ z : ι → ℝ, z i ∂(gv ι) = 0 := fun i => by
    have mp := measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i
    have q : ∫ x, x ∂((gv ι).map (Function.eval i)) = ∫ w : ι → ℝ, w i ∂(gv ι) := integral_map (f := fun x : ℝ => x) mp.measurable.aemeasurable measurable_id.aestronglyMeasurable
    rw [← q]
    have e : (gv ι).map (Function.eval i) = gaussianReal 0 1 := mp.map_eq
    rw [e]
    exact integral_id_gaussianReal
  have i : ∀ i, Integrable (fun z : ι → ℝ => c i * z i) (gv ι) := fun i => (((memLp_pi_iff.1 (gv_two (s := ι)) i).integrable one_le_two).const_mul _)
  unfold dotProduct
  rw [integral_finsetSum _ fun j _ => i j]
  exact Finset.sum_eq_zero fun j _ => by rw [integral_const_mul, z, mul_zero]

variable {s η κ : Type} [Fintype s] [DecidableEq s] [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η}

theorem root_dot (A : Matrix s s ℝ) (u z : s → ℝ) : u ⬝ᵥ root A *ᵥ z = (root A *ᵥ u) ⬝ᵥ z := by
  rw [dotProduct_mulVec, ← mulVec_transpose, root_symm]

theorem coef_dot (L : Matrix η s ℝ) (v : s → ℝ) (t : η → ℝ) : v ⬝ᵥ Lᵀ *ᵥ t = (L *ᵥ v) ⬝ᵥ t := by rw [dotProduct_mulVec, vecMul_transpose]

theorem gauss_mean (A : Matrix s s ℝ) (u : s → ℝ) : ∫ x, u ⬝ᵥ x ∂(gauss A) = 0 := by
  have q : ∫ x, u ⬝ᵥ x ∂(gauss A) = ∫ z, u ⬝ᵥ root A *ᵥ z ∂(gv s) := integral_map (mulVec_cont _).measurable.aemeasurable (dot_cont_right u).measurable.aestronglyMeasurable
  rw [q]
  simp only [root_dot]
  exact gv_mean _

section moments
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix s s ℝ} {N R : Ω → s → ℝ} {b : Ω → Row η κ} {L : Matrix η s ℝ}

/-- The noise has mean zero given the row. -/
theorem Fits.cross (h : Fits ρ δ A P N b R) (u : s → ℝ) {k : Row η κ → ℝ} (hk : MemLp k 2 ρ) : ∫ ω, (u ⬝ᵥ N ω) * k (b ω) ∂P = 0 := by
  have mp := h.seen_law
  have m : AEStronglyMeasurable (fun a : (s → ℝ) × Row η κ => (u ⬝ᵥ a.1) * k a.2) ((gauss A).prod ρ) :=
    ((dot_cont_right u).measurable.comp measurable_fst).aestronglyMeasurable.mul (hk.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have q : ∫ a, (u ⬝ᵥ a.1) * k a.2 ∂((gauss A).prod ρ) = ∫ ω, (u ⬝ᵥ N ω) * k (b ω) ∂P := by
    rw [← mp.map_eq] at m ⊢
    exact integral_map mp.measurable.aemeasurable m
  rw [← q, integral_prod_mul (fun x : s → ℝ => u ⬝ᵥ x) k, gauss_mean, zero_mul]

theorem Fits.noise_sq (h : Fits ρ δ A P N b R) (u : s → ℝ) : ∫ ω, (u ⬝ᵥ N ω) ^ 2 ∂P = u ⬝ᵥ A *ᵥ u := by
  have mp : MeasurePreserving N P (gauss A) := (measurePreserving_fst (μ := gauss A) (ν := ρ)).comp h.seen_law
  have e1 := moved mp (dot_memLp (gauss_two A) u)
  have mq : MeasurePreserving (fun z : s → ℝ => root A *ᵥ z) (gv s) (gauss A) := ⟨(mulVec_cont _).measurable, rfl⟩
  have e2 := moved mq (dot_memLp (gauss_two A) u)
  rw [e1, ← e2]
  simp only [root_dot]
  have := (gv_dot_sq (root A *ᵥ u)).2
  rw [← root_len h.psd]
  simp only [dotProduct_comm _ (root A *ᵥ u)] at this
  exact this

theorem dot_marks (hρ : MemLp (fun b : Row η κ => b.1) 2 ρ) (w : η → ℝ) : MemLp (fun b : Row η κ => w ⬝ᵥ b.1) 2 ρ := dot_memLp hρ w

/-- The second moment of the noise and the marks together. -/
theorem Fits.energy (hρ : MemLp (fun b : Row η κ => b.1) 2 ρ) (h : Fits ρ δ A P N b R) (v : s → ℝ) :
    ∫ ω, (v ⬝ᵥ (N ω + Lᵀ *ᵥ (b ω).1)) ^ 2 ∂P = v ⬝ᵥ A *ᵥ v + ∫ b, ((L *ᵥ v) ⬝ᵥ b.1) ^ 2 ∂ρ := by
  have a1 := dot_memLp h.noise_two v
  have a2 := dot_memLp (h.marks_two hρ) (L *ᵥ v)
  have e : ∀ ω, (v ⬝ᵥ (N ω + Lᵀ *ᵥ (b ω).1)) ^ 2 = (v ⬝ᵥ N ω) ^ 2 + 2 * ((v ⬝ᵥ N ω) * ((L *ᵥ v) ⬝ᵥ (b ω).1)) + ((L *ᵥ v) ⬝ᵥ (b ω).1) ^ 2 := fun ω => by
    rw [dotProduct_add, coef_dot]; ring
  have i2 : Integrable (fun ω => 2 * ((v ⬝ᵥ N ω) * ((L *ᵥ v) ⬝ᵥ (b ω).1))) P := (a1.integrable_mul a2).const_mul 2
  have i12 : Integrable (fun ω => (v ⬝ᵥ N ω) ^ 2 + 2 * ((v ⬝ᵥ N ω) * ((L *ᵥ v) ⬝ᵥ (b ω).1))) P := a1.integrable_sq.add i2
  simp only [e]
  rw [integral_add i12 a2.integrable_sq, integral_add a1.integrable_sq i2, integral_const_mul, h.cross v (dot_marks hρ (L *ᵥ v)), h.noise_sq,
    mul_zero, add_zero]
  congr 1
  exact moved ((measurePreserving_snd (μ := gauss A) (ν := ρ)).comp h.seen_law) (dot_marks hρ (L *ᵥ v))

/-- **Scores cannot vanish below ratio one** unless all parameters vanish. -/
theorem Fits.still_zero (hρ : Model ρ o) (δ1 : δ < 1) (h : Fits ρ δ A P N b R) (z : ∀ᵐ ω ∂P, N ω + Lᵀ *ᵥ (b ω).1 + R ω = 0) : A = 0 ∧ L = 0 := by
  have key : ∀ v : s → ℝ, v ⬝ᵥ A *ᵥ v = 0 ∧ L *ᵥ v = 0 := fun v => by
    have e := h.energy (L := L) hρ.two v
    have q : ∫ ω, (v ⬝ᵥ (N ω + Lᵀ *ᵥ (b ω).1)) ^ 2 ∂P = ∫ ω, (v ⬝ᵥ R ω) ^ 2 ∂P := integral_congr_ae (z.mono fun ω hω => by
      have : R ω = -(N ω + Lᵀ *ᵥ (b ω).1) := (neg_eq_of_add_eq_zero_right hω).symm
      simp only [this, dotProduct_neg, neg_sq])
    have bu := h.budget v
    have p1 : 0 ≤ v ⬝ᵥ A *ᵥ v := by rw [← root_len h.psd]; exact len_nonneg _
    have p2 : 0 ≤ ∫ b, ((L *ᵥ v) ⬝ᵥ b.1) ^ 2 ∂ρ := integral_nonneg fun _ => sq_nonneg _
    have z1 : v ⬝ᵥ A *ᵥ v = 0 := by nlinarith
    refine ⟨z1, ?_⟩
    by_contra hc
    have := hρ.gram _ hc
    rw [z1] at e bu
    linarith
  constructor
  · refine h.psd.trace_eq_zero_iff.1 ?_
    unfold Matrix.trace
    refine Finset.sum_eq_zero fun i _ => ?_
    have := (key (Pi.single i 1)).1
    rwa [single_one_dotProduct, mulVec_single_one] at this
  · ext i j
    have := congrFun (key (Pi.single j 1)).2 i
    rwa [mulVec_single_one] at this

end moments

section flat
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix κ κ ℝ} {N R : Ω → κ → ℝ} {b : Ω → Row η κ} {L : Matrix η κ ℝ}

theorem sq_zero {f : Ω → ℝ} (hf : MemLp f 2 P) (h : ∫ ω, f ω ^ 2 ∂P ≤ 0) : ∀ᵐ ω ∂P, f ω = 0 :=
  ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hf.integrable_sq).1 (le_antisymm h (integral_nonneg fun _ => sq_nonneg _))).mono fun _ hω => pow_eq_zero_iff two_ne_zero |>.1 hω

theorem Fits.flatR (h : Fits ρ δ A P N b R) (fA : Flat A) : ∀ᵐ ω ∂P, (1 : κ → ℝ) ⬝ᵥ R ω = 0 :=
  sq_zero (dot_memLp h.sq 1) ((h.budget 1).trans (by rw [show A *ᵥ 1 = 0 from fA, dotProduct_zero, mul_zero]))

theorem Fits.flatN (h : Fits ρ δ A P N b R) (fA : Flat A) : ∀ᵐ ω ∂P, (1 : κ → ℝ) ⬝ᵥ N ω = 0 :=
  sq_zero (dot_memLp h.noise_two 1) (by rw [h.noise_sq, show A *ᵥ 1 = 0 from fA, dotProduct_zero])

theorem flat_marks (fL : Flat L) (t : η → ℝ) : (1 : κ → ℝ) ⬝ᵥ Lᵀ *ᵥ t = 0 := by rw [coef_dot, show L *ᵥ 1 = 0 from fL, zero_dotProduct]

theorem Fits.flatY (h : Fits ρ δ A P N b R) (fA : Flat A) (fL : Flat L) : ∀ᵐ ω ∂P, (1 : κ → ℝ) ⬝ᵥ (N ω + Lᵀ *ᵥ (b ω).1 + R ω) = 0 := by
  filter_upwards [h.flatR fA, h.flatN fA] with ω h1 h2
  rw [dotProduct_add, dotProduct_add, h1, h2, flat_marks fL, add_zero, add_zero]

/-- Vectors with sum zero and equal gaps are equal. -/
theorem gaps_eq {y y' : κ → ℝ} (h1 : (1 : κ → ℝ) ⬝ᵥ y = 0) (h2 : (1 : κ → ℝ) ⬝ᵥ y' = 0) {l : κ} (h : ∀ i, y i - y l = y' i - y' l) : y = y' := by
  have s1 : ∑ i, y i = 0 := by simpa [dotProduct] using h1
  have s2 : ∑ i, y' i = 0 := by simpa [dotProduct] using h2
  have s3 := Finset.sum_congr (rfl : (Finset.univ : Finset κ) = Finset.univ) fun i _ => h i
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, s1, s2, Finset.sum_const, Finset.sum_const, Finset.card_univ, zero_sub, zero_sub, neg_inj, nsmul_eq_mul, nsmul_eq_mul] at s3
  have c : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨l⟩).ne'
  have e := mul_left_cancel₀ c s3
  funext i
  have := h i
  linarith

end flat

variable {g : κ → (κ → ℝ) → ℝ} {C : ℝ}

/-- **Limits of fits** lose at most the limit of the losses. -/
theorem limit_toll (T : Toll g C) (hρ : MemLp (fun b : Row η κ => b.1) 2 ρ) {An : ℕ → Matrix κ κ ℝ} {Ln : ℕ → Matrix η κ ℝ} {rn : ℕ → (κ → ℝ) × Row η κ → κ → ℝ} {cn : ℕ → ℝ} {c : ℝ}
    {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ} (h : ∀ n, Fit ρ δ (An n) (rn n)) (hn : ∀ n, mean g ρ (An n) (Ln n) (rn n) ≤ cn n) (hA : Tendsto An atTop (𝓝 A)) (hL : Tendsto Ln atTop (𝓝 L)) (hc : Tendsto cn atTop (𝓝 c)) :
    ∃ r, Fit ρ δ A r ∧ mean g ρ A L r ≤ c := by
  have ap := approach_params hρ h hA hL (tendsto_const_nhds (x := δ))
  obtain ⟨φ, hφ, π, f, w, -⟩ := ap.limit
  obtain ⟨r, h1, h2, -⟩ := T.standard hρ f L
  refine ⟨r, h1, h2.trans ?_⟩
  have I := T.int f.mb (f.score_meas L) (f.score_two hρ L)
  have cf : Continuous fun x : Tri κ η κ => g x.1.2.2 (full A L x) := T.joint.comp ((continuous_snd.comp continuous_fst).prodMk (full_cont A L))
  have cut : ∀ M : ℕ, ∫ x, min (g x.1.2.2 (full A L x)) M ∂(π : Measure (Tri κ η κ)) ≤ c := fun M => by
    let F : BoundedContinuousFunction (Row η κ × (κ → ℝ)) ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun q => min (g q.1.2 q.2) M) (T.joint.min continuous_const) M fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (T.nonneg _ _) (Nat.cast_nonneg M))]
      exact min_le_right _ _
    have w' := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 w) F
    have mlim : Measurable fun x : Tri κ η κ => (x.1.2, full A L x) := (measurable_snd.comp measurable_fst).prodMk (full_cont A L).measurable
    have e0 : ∫ q, F q ∂(lawOf (π : Measure (Tri κ η κ)) mlim : Measure (Row η κ × (κ → ℝ))) = ∫ x, F (x.1.2, full A L x) ∂(π : Measure (Tri κ η κ)) :=
      integral_map mlim.aemeasurable F.continuous.measurable.aestronglyMeasurable
    rw [e0] at w'
    refine le_of_tendsto_of_tendsto w' (hc.comp hφ.tendsto_atTop) (Eventually.of_forall fun n => ?_)
    refine le_trans ?_ (hn (φ n))
    have m := (((measurable_snd.comp measurable_fst).comp (ap.mx (φ n))).prodMk (ap.mY (φ n)))
    refine (integral_map m.aemeasurable F.continuous.measurable.aestronglyMeasurable).trans_le ?_
    have J := T.int (h (φ n)).2.mb ((h (φ n)).2.score_meas (Ln (φ n))) ((h (φ n)).2.score_two hρ (Ln (φ n)))
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => le_min (T.nonneg _ _) (Nat.cast_nonneg M)) J (Eventually.of_forall fun ω => min_le_left _ _)
  refine le_of_tendsto (tendsto_integral_of_dominated_convergence (F := fun (M : ℕ) x => min (g x.1.2.2 (full A L x)) M) (fun x => g x.1.2.2 (full A L x))
    (fun M => (cf.min continuous_const).measurable.aestronglyMeasurable) I (fun M => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)) (Eventually.of_forall cut)
  · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (T.nonneg _ _) (Nat.cast_nonneg M))]
    exact min_le_left _ _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (g x.1.2.2 (full A L x))] with M hM
    exact (min_eq_left hM).symm

/-- Bounded parameters have convergent subsequences. -/
theorem params_compact {An : ℕ → Matrix κ κ ℝ} {Ln : ℕ → Matrix η κ ℝ} {K : ℝ} (p : ∀ n, (An n).PosSemidef) (h : ∀ n, (An n).trace + sqn (Ln n) ≤ K) :
    ∃ (φ : ℕ → ℕ) (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ), StrictMono φ ∧ Tendsto (fun n => An (φ n)) atTop (𝓝 A) ∧ Tendsto (fun n => Ln (φ n)) atTop (𝓝 L) := by
  have tr : ∀ n, (An n).trace ≤ K := fun n => by have := sqn_nonneg (Ln n); linarith [h n]
  have K0 : 0 ≤ K := (p 0).trace_nonneg.trans (tr 0)
  have bA : ∀ n, sqn (An n) ≤ K * K := fun n => by
    have e : An n = root (An n) * root (An n) := (root_sq (p n)).symm
    rw [e]
    refine (sqn_mul _ _).trans ?_
    rw [entry_sum _ (p n)]
    exact mul_le_mul (tr n) (tr n) (p n).trace_nonneg K0
  have bL : ∀ n, sqn (Ln n) ≤ K := fun n => by have := (p n).trace_nonneg; linarith [h n]
  have kM : ∀ {ι τ : Type} [Fintype ι] [Fintype τ] (b : ℝ), IsCompact {M : Matrix ι τ ℝ | sqn M ≤ b} := fun b =>
    compact_sqn (isClosed_le continuous_sqn continuous_const) fun _ h => h
  obtain ⟨⟨A, L⟩, -, φ, hφ, hAL⟩ := ((kM (ι := κ) (τ := κ) (K * K)).prod (kM (ι := η) (τ := κ) K)).tendsto_subseq
    (x := fun n => (An n, Ln n)) fun n => ⟨bA n, bL n⟩
  exact ⟨φ, A, L, hφ, (continuous_fst.tendsto _).comp hAL, (continuous_snd.tendsto _).comp hAL⟩

/-- **The least loss on a bounded closed set of parameters is attained.** -/
theorem attain (T : Toll g C) (hρ : MemLp (fun b : Row η κ => b.1) 2 ρ) {B : Set (Matrix κ κ ℝ × Matrix η κ ℝ)} (cB : IsClosed B) {K : ℝ} (hB : ∀ p ∈ B, p.1.trace + sqn p.2 ≤ K)
    (ne : ∃ A L r, (A, L) ∈ B ∧ Fit ρ δ A r) :
    ∃ A L r, (A, L) ∈ B ∧ Fit ρ δ A r ∧ ∀ A' L' r', (A', L') ∈ B → Fit ρ δ A' r' → mean g ρ A L r ≤ mean g ρ A' L' r' := by
  obtain ⟨V, hV⟩ : ∃ V : Set ℝ, V = {v | ∃ A L r, (A, L) ∈ B ∧ Fit ρ δ A r ∧ mean g ρ A L r = v} := ⟨_, rfl⟩
  have V0 : BddBelow V := ⟨0, by rw [hV]; rintro _ ⟨A, L, r, -, -, rfl⟩; exact integral_nonneg fun _ => T.nonneg _ _⟩
  have Vn : V.Nonempty := by obtain ⟨A, L, r, h1, h2⟩ := ne; exact ⟨_, by rw [hV]; exact ⟨A, L, r, h1, h2, rfl⟩⟩
  obtain ⟨u, -, u2, u3⟩ := exists_seq_tendsto_sInf Vn V0
  rw [hV] at u3
  choose An Ln rn a1 a2 a3 using u3
  obtain ⟨φ, A, L, hφ, lA, lL⟩ := params_compact (fun n => (a2 n).2.psd) fun n => hB _ (a1 n)
  obtain ⟨r, h1, h2⟩ := limit_toll T hρ (fun n => a2 (φ n)) (fun n => (a3 (φ n)).le) lA lL (u2.comp hφ.tendsto_atTop)
  refine ⟨A, L, r, cB.mem_of_tendsto (lA.prodMk_nhds lL) (Eventually.of_forall fun n => a1 (φ n)), h1, fun A' L' r' b1 b2 => h2.trans (csInf_le V0 ?_)⟩
  rw [hV]; exact ⟨A', L', r', b1, b2, rfl⟩

/-- Centered parameters of a given size. -/
def disc (η κ : Type) [Fintype η] [Fintype κ] (K : ℝ) : Set (Matrix κ κ ℝ × Matrix η κ ℝ) := {p | (Flat p.1 ∧ Flat p.2) ∧ p.1.trace + sqn p.2 ≤ K}
def sphere (η κ : Type) [Fintype η] [Fintype κ] : Set (Matrix κ κ ℝ × Matrix η κ ℝ) := {p | (Flat p.1 ∧ Flat p.2) ∧ p.1.trace + sqn p.2 = 1}

theorem trace_sum_cont : Continuous fun p : Matrix κ κ ℝ × Matrix η κ ℝ => p.1.trace + sqn p.2 := by
  have ct : Continuous fun M : Matrix κ κ ℝ => M.trace := by unfold Matrix.trace; fun_prop
  exact (ct.comp continuous_fst).add (continuous_sqn.comp continuous_snd)

theorem disc_closed (K : ℝ) : IsClosed (disc η κ K) :=
  ((flat_closed.preimage continuous_fst).inter (flat_closed.preimage continuous_snd)).inter (isClosed_le trace_sum_cont continuous_const)

theorem sphere_closed : IsClosed (sphere η κ) :=
  ((flat_closed.preimage continuous_fst).inter (flat_closed.preimage continuous_snd)).inter (isClosed_eq trace_sum_cont continuous_const)

theorem zero_fit (δ0 : 0 ≤ δ) {A : Matrix s s ℝ} (h : A.PosSemidef) : Fit ρ δ A (fun _ => 0) := by
  refine ⟨measurable_const, h, (mulVec_cont _).measurable.comp measurable_fst, measurable_snd, measurable_const, (MNL.seen_law ρ A).map_eq, MemLp.zero, fun v => ?_⟩
  have : 0 ≤ v ⬝ᵥ A *ᵥ v := by rw [← root_len h]; exact len_nonneg _
  simp only [dotProduct_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
  positivity

/-- **Coercivity below the first split.** The largest gap grows at least linearly with the parameters. -/
theorem hinge_floor (hρ : Model ρ o) (δ0 : 0 < δ) (h : δ < weakThr ρ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix κ κ ℝ} {N R : Ω → κ → ℝ} {b : Ω → Row η κ} (L : Matrix η κ ℝ),
      Flat A → Flat L → Fits ρ δ A P N b R → h₀ * √(A.trace + sqn L) ≤ ∫ ω, hinge (b ω).2 (N ω + Lᵀ *ᵥ (b ω).1 + R ω) ∂P := by
  obtain ⟨h₀, p0, low⟩ : ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ A L r, (A, L) ∈ sphere η κ → Fit ρ δ A r → h₀ ≤ mean hinge ρ A L r := by
    by_cases ne : ∃ A L r, (A, L) ∈ sphere η κ ∧ Fit ρ δ A r
    · obtain ⟨A, L, r, h1, h2, h3⟩ := attain hinge_toll hρ.two sphere_closed (K := 1) (fun p hp => hp.2.le) ne
      refine ⟨mean hinge ρ A L r, lt_of_le_of_ne (integral_nonneg fun _ => hinge_nonneg _ _) fun h0 => ?_, h3⟩
      have I := hinge_toll.int h2.2.mb (h2.2.score_meas L) (h2.2.score_two hρ.two L)
      have z := (integral_eq_zero_iff_of_nonneg (fun _ => hinge_nonneg _ _) I).1 h0.symm
      have w : Weak ρ δ A L := ⟨h1.1.1, h1.1.2, ⟨r, h2, z.mono fun ω hω => hinge_zero hω⟩, h1.2⟩
      exact absurd (csInf_le weak_bdd ⟨δ0, A, L, w⟩) (not_le.2 h)
    · exact ⟨1, one_pos, fun A L r h1 h2 => (ne ⟨A, L, r, h1, h2⟩).elim⟩
  refine ⟨h₀, p0, fun {Ω} _ {P} _ {A N R b} L fA fL f => ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, t = A.trace + sqn L := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; exact add_nonneg f.psd.trace_nonneg (sqn_nonneg _)
  rw [← ht]
  rcases eq_or_lt_of_le t0 with h0 | h0
  · rw [← h0, Real.sqrt_zero, mul_zero]; exact integral_nonneg fun _ => hinge_nonneg _ _
  obtain ⟨c, hc⟩ : ∃ c, c = (√t)⁻¹ := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; exact inv_pos.2 (Real.sqrt_pos.2 h0)
  have c2 : c ^ 2 * t = 1 := by rw [hc, inv_pow, Real.sq_sqrt h0.le, inv_mul_cancel₀ h0.ne']
  have p := f.push (c • (1 : Matrix κ κ ℝ))
  have e : (c • (1 : Matrix κ κ ℝ)) * A * (c • (1 : Matrix κ κ ℝ))ᵀ = c ^ 2 • A := by
    rw [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, sq]
  rw [e] at p
  obtain ⟨r, h1, h2, -⟩ := hinge_toll.standard hρ.two p (c • L)
  have mem : (c ^ 2 • A, c • L) ∈ sphere η κ := ⟨⟨fA.smul _, fL.smul _⟩, by
    change (c ^ 2 • A).trace + sqn (c • L) = 1
    rw [trace_smul, sqn_smul, smul_eq_mul, ← mul_add, ← ht, c2]⟩
  have k := (low _ _ r mem h1).trans h2
  have e2 : ∀ ω, hinge (b ω).2 ((c • (1 : Matrix κ κ ℝ)) *ᵥ N ω + (c • L)ᵀ *ᵥ (b ω).1 + (c • (1 : Matrix κ κ ℝ)) *ᵥ R ω) = c * hinge (b ω).2 (N ω + Lᵀ *ᵥ (b ω).1 + R ω) := fun ω => by
    rw [← hinge_smul _ _ c0.le]
    simp [smul_mulVec, transpose_smul, smul_add]
  simp only [e2] at k
  rw [integral_const_mul] at k
  have k2 := mul_le_mul_of_nonneg_left k (Real.sqrt_nonneg t)
  have e3 : √t * c = 1 := by rw [hc, mul_inv_cancel₀ (Real.sqrt_pos.2 h0).ne']
  rw [← mul_assoc, e3, one_mul, mul_comm] at k2
  exact k2

end MNL
