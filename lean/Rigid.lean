import Halves
import Split

/-! **The sample below the first split of a group**: with high probability no nonzero centered coefficients
separate the rows of the group weakly. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {s η κ G : Type} [Fintype s] [DecidableEq s] [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η}

theorem sits_closed {K : κ → Set (s → ℝ)} (cl : ∀ l, IsClosed (K l)) : IsClosed {p : Row η κ × (s → ℝ) | p.2 ∈ K p.1.2} := by
  have : {p : Row η κ × (s → ℝ) | p.2 ∈ K p.1.2} = ⋂ l : κ, ({p | p.1.2 = l}ᶜ ∪ {p | p.2 ∈ K l}) := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
    exact ⟨fun h l => (em (p.1.2 = l)).elim (fun hl => Or.inr (hl ▸ h)) Or.inl, fun h => (h p.1.2).resolve_left fun h => h rfl⟩
  rw [this]
  refine isClosed_iInter fun l => IsClosed.union ?_ ((cl l).preimage continuous_snd)
  exact ((isOpen_discrete {l}).preimage (continuous_snd.comp continuous_fst)).isClosed_compl

/-- Closed row constraints met by all proposed scores are met in the limit. -/
theorem Reached.sits {N D : ℕ → ℕ} {ψ : ℕ → ℕ} {p : ∀ k, Point s η κ (N (ψ k)) (D (ψ k))} {A : Matrix s s ℝ} {L : Matrix η s ℝ}
    {π : ProbabilityMeasure (Tri s η κ)} (h : Reached ρ δ ψ p A L π) {K : κ → Set (s → ℝ)} (cl : ∀ l, IsClosed (K l)) (hk : ∀ k r, (p k).2.2.2 r ∈ K ((p k).1 r).2) :
    ∀ᵐ x ∂(π : Measure (Tri s η κ)), full A L x ∈ K x.1.2.2 := by
  have pu : ∀ k, IsProbabilityMeasure (unif (N (ψ k))) := fun k => unif_prob (h.pos k)
  have mf : ∀ k, Measurable fun i => ((p k).1 i, (p k).2.2.2 i) := fun k => measurable_of_countable _
  have mlim : Measurable fun x : Tri s η κ => (x.1.2, full A L x) := (measurable_snd.comp measurable_fst).prodMk (full_cont A L).measurable
  have w : Tendsto (fun k => lawOf (unif (N (ψ k))) (mf k)) atTop (𝓝 (lawOf (π : Measure (Tri s η κ)) mlim)) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => ?_
    have e : ∫ x, F x ∂(lawOf (π : Measure (Tri s η κ)) mlim : Measure (Row η κ × (s → ℝ))) = ∫ x, F (x.1.2, full A L x) ∂(π : Measure (Tri s η κ)) :=
      integral_map mlim.aemeasurable F.continuous.measurable.aestronglyMeasurable
    rw [e]
    exact h.weak F
  have cC := sits_closed (η := η) cl
  have p1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto w cC
  have one : ∀ k, (lawOf (unif (N (ψ k))) (mf k) : Measure (Row η κ × (s → ℝ))) {p | p.2 ∈ K p.1.2} = 1 := fun k => by
    refine (prob_compl_eq_zero_iff cC.measurableSet).1 ?_
    refine (ae_map_iff (mf k).aemeasurable cC.measurableSet).2 ?_
    exact Eventually.of_forall fun r => hk k r
  rw [limsup_congr (Eventually.of_forall one), limsup_const] at p1
  have p2 := (prob_compl_eq_zero_iff cC.measurableSet).2 (le_antisymm prob_le_one p1)
  exact (ae_map_iff mlim.aemeasurable cC.measurableSet).1 p2

/-- Scores with any set of output coordinates. -/
def predictor {n d : ℕ} (x : Sample η κ n d) (Q : Matrix (Fin d) s ℝ) (L : Matrix η s ℝ) : Matrix (Fin n) s ℝ := x.2 * Q + marks x.1 * L

theorem predictor_smul {n d : ℕ} (x : Sample η κ n d) (Q : Matrix (Fin d) s ℝ) (L : Matrix η s ℝ) (c : ℝ) : predictor x (c • Q) (c • L) = c • predictor x Q L := by
  unfold predictor; rw [Matrix.mul_smul, Matrix.mul_smul, smul_add]

theorem predictor_add {n d : ℕ} (x : Sample η κ n d) (Q Q' : Matrix (Fin d) s ℝ) (L L' : Matrix η s ℝ) : predictor x (Q + Q') (L + L') = predictor x Q L + predictor x Q' L' := by
  unfold predictor; rw [Matrix.mul_add, Matrix.mul_add]; abel

/-- The scores weakly prefer the true label, on the rows with a label in the group `f`. -/
def Prefers (f : G → κ) {n d : ℕ} (x : Sample η κ n d) (y : Matrix (Fin n) G ℝ) : Prop := ∀ r i, f i = (x.1 r).2 → ∀ i', y r i' ≤ y r i

variable [Fintype G] [DecidableEq G]

/-- **No nonzero centered weak separator** exists on the rows of the group `f`. -/
def Rigid (f : G → κ) {n d : ℕ} (x : Sample η κ n d) : Prop :=
  ∀ (Q : Matrix (Fin d) G ℝ) (L : Matrix η G ℝ), Flat Q → Flat L → Prefers f x (predictor x Q L) → Q = 0 ∧ L = 0

/-- The score sets of a weak preference within the group. -/
def order (f : G → κ) (l : κ) : Set (G → ℝ) := {y | ∀ i, f i = l → ∀ i', y i' ≤ y i}

theorem order_closed (f : G → κ) (l : κ) : IsClosed (order f l) := by
  have : order f l = ⋂ i, ⋂ (_ : f i = l), ⋂ i', {y : G → ℝ | y i' ≤ y i} := by
    ext y; simp only [order, mem_ofPred_eq, mem_iInter]
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun i' => isClosed_le (continuous_apply i') (continuous_apply i)

variable [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]

/-- Normalized weak separators on the rows of the group. -/
def norms (f : G → κ) (n d : ℕ) : Set (Point G η κ n d) := {p | Flat p.2.1 ∧ Flat p.2.2.1 ∧ sqn p.2.1 + sqn p.2.2.1 = 1 ∧ ∀ r, p.2.2.2 r ∈ order f (p.1 r).2}

theorem norms_closed (f : G → κ) (n d : ℕ) : IsClosed (norms (η := η) f n d) := by
  have c1 : Continuous fun p : Point G η κ n d => p.2.1 := continuous_fst.comp continuous_snd
  have c2 : Continuous fun p : Point G η κ n d => p.2.2.1 := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have c3 : ∀ r, Continuous fun p : Point G η κ n d => (p.1 r, p.2.2.2 r) := fun r =>
    ((continuous_apply r).comp continuous_fst).prodMk ((continuous_apply r).comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have e : norms (η := η) f n d = {p | Flat p.2.1} ∩ ({p | Flat p.2.2.1} ∩ ({p | sqn p.2.1 + sqn p.2.2.1 = 1} ∩ ⋂ r, {p | p.2.2.2 r ∈ order f (p.1 r).2})) := by
    ext p; simp only [norms, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [e]
  exact (flat_closed.preimage c1).inter ((flat_closed.preimage c2).inter ((isClosed_eq ((continuous_sqn.comp c1).add (continuous_sqn.comp c2)) continuous_const).inter
    (isClosed_iInter fun r => (sits_closed (η := η) (order_closed f)).preimage (c3 r))))

theorem not_rigid {f : G → κ} {n d : ℕ} {x : Sample η κ n d} (h : ¬Rigid f x) : x ∈ hits (norms f n d) := by
  unfold Rigid at h
  push Not at h
  obtain ⟨Q, L, h1, h2, h3, h4⟩ := h
  have pos : 0 < sqn Q + sqn L := by
    refine lt_of_le_of_ne (add_nonneg (sqn_nonneg _) (sqn_nonneg _)) fun h0 => ?_
    have a1 := sqn_nonneg Q
    have a2 := sqn_nonneg L
    exact h4 (sqn_zero (by linarith)) (sqn_zero (by linarith))
  obtain ⟨c, hc⟩ : ∃ c, c = (√(sqn Q + sqn L))⁻¹ := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; exact inv_pos.2 (Real.sqrt_pos.2 pos)
  refine ⟨c • Q, c • L, h1.smul c, h2.smul c, ?_, fun r i hi i' => ?_⟩
  · change sqn (c • Q) + sqn (c • L) = 1
    rw [sqn_smul, sqn_smul, ← mul_add, hc, inv_pow, Real.sq_sqrt pos.le, inv_mul_cancel₀ pos.ne']
  · change predictor x (c • Q) (c • L) r i' ≤ predictor x (c • Q) (c • L) r i
    rw [predictor_smul]
    exact mul_le_mul_of_nonneg_left (h3 r i hi i') c0.le

variable [Nonempty G]

/-- **No weak separation on the rows of a group** with high probability, when the conditional problem has no weak
witness at the ratio of the group. The coefficients may have any size. -/
theorem no_weak (hρ : Model ρ o) (δ0 : 0 < δ) {f : G → κ} (hf : Function.Injective f) (hno : ∀ A L, ¬Weak (part ρ f) (δ / mass ρ f) A L)
    {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ)) :
    Tendsto (fun j => (data ρ (N j) (D j)).real {x | ¬Rigid f x}) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => measureReal_mono fun x hx => not_rigid hx) ?_
  by_contra hP
  obtain ⟨p₁, p0, hp⟩ := hρ.label_low
  obtain ⟨ψ, p, A, L, π, h1, h2⟩ := reach (o := o) hρ δ0 hN hD (fun j => norms_closed f (N j) (D j)) (c := 1)
    (fun j p hp => by have := hp.2.2.1; have := sqn_nonneg p.2.2.1; linarith) p0 hp
    (fun M => ⟨1, fun j _ p hp _ _ => by have := hp.2.2.1; have := sqn_nonneg p.2.1; linarith⟩) hP
  have fA : Flat A := flat_closed.mem_of_tendsto h2.gram (Eventually.of_forall fun k => flat_gram (h1 k).1)
  have fL : Flat L := flat_closed.mem_of_tendsto h2.coef (Eventually.of_forall fun k => (h1 k).2.1)
  have ct : Continuous fun M : Matrix G G ℝ => M.trace := by unfold Matrix.trace; fun_prop
  have lim := ((ct.tendsto A).comp h2.gram).add ((continuous_sqn.tendsto L).comp h2.coef)
  have one : A.trace + sqn L = 1 := tendsto_nhds_unique lim ((tendsto_congr fun k => by
    change ((p k).2.1ᵀ * (p k).2.1).trace + sqn (p k).2.2.1 = 1
    rw [trace_gram]; exact (h1 k).2.2.1).2 tendsto_const_nhds)
  have keep := h2.sits (order_closed f) fun k r => (h1 k).2.2.2 r
  have pr := part_prob (hρ.mass_pos f)
  obtain ⟨n0, F⟩ := h2.fit.restrict (hρ.mass_pos f)
  have pc : IsProbabilityMeasure ((π : Measure (Tri G η κ))[|(fun x : Tri G η κ => x.1.2) ⁻¹' within f]) := cond_isProbabilityMeasure n0
  refine hno A L ⟨fA, fL, F.passes ?_, one⟩
  have a1 : ∀ᵐ x ∂((π : Measure (Tri G η κ))[|(fun x : Tri G η κ => x.1.2) ⁻¹' within f]), full A L x ∈ order f x.1.2.2 := cond_absolutelyContinuous.ae_le keep
  have a2 : ∀ᵐ x ∂((π : Measure (Tri G η κ))[|(fun x : Tri G η κ => x.1.2) ⁻¹' within f]), x ∈ (fun x : Tri G η κ => x.1.2) ⁻¹' within f :=
    ae_cond_mem (h2.fit.mb (inside_meas f))
  filter_upwards [a1, a2] with x b1 b2 j _
  obtain ⟨i, hi⟩ := b2
  have e : Function.invFun f x.1.2.2 = i := by rw [← hi, Function.leftInverse_invFun hf]
  change (0 : ℝ) ≤ full A L x (Function.invFun f x.1.2.2) - full A L x j
  rw [e]
  exact sub_nonneg.2 (b1 i hi j)

/-- **A weak separator has equal columns within a rigid group.** -/
theorem Rigid.ties {f : G → κ} {n d : ℕ} {x : Sample η κ n d} (h : Rigid f x) {Q : Matrix (Fin d) κ ℝ} {L : Matrix η κ ℝ} (hw : ∀ r j, scores x Q L r j ≤ scores x Q L r (x.1 r).2)
    (i i' : G) : (∀ a, Q a (f i) = Q a (f i')) ∧ ∀ a, L a (f i) = L a (f i') := by
  obtain ⟨Q', hQ'⟩ : ∃ Q' : Matrix (Fin d) G ℝ, Q' = Q.submatrix id f := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : Matrix η G ℝ, L' = L.submatrix id f := ⟨_, rfl⟩
  have fl : ∀ {ι : Type} (M : Matrix ι G ℝ), Flat (M * cent G) := fun M => by
    unfold Flat; rw [← mulVec_mulVec, show cent G *ᵥ 1 = 0 from cent_flat, mulVec_zero]
  have e1 : predictor x Q' L' = (scores x Q L).submatrix id f := by rw [hQ', hL']; rfl
  have e2 : predictor x (Q' * cent G) (L' * cent G) = predictor x Q' L' * cent G := by
    unfold predictor; rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  obtain ⟨z1, z2⟩ := h (Q' * cent G) (L' * cent G) (fl _) (fl _) fun r a ha a' => by
    rw [e2, mul_cent, mul_cent, e1]
    have := hw r (f a')
    rw [← ha] at this
    exact sub_le_sub_right this _
  have eq : ∀ {ι : Type} (M : Matrix ι κ ℝ), M.submatrix id f * cent G = 0 → ∀ a, M a (f i) = M a (f i') := fun M hM a => by
    have c1 := congrFun (congrFun hM a) i
    have c2 := congrFun (congrFun hM a) i'
    rw [mul_cent] at c1 c2
    have c1 : M a (f i) - _ = 0 := c1
    have c2 : M a (f i') - _ = 0 := c2
    linarith
  exact ⟨eq Q (hQ' ▸ z1), eq L (hL' ▸ z2)⟩

end MNL
