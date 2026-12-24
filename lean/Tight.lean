import Fresh

/-! **The tight comparisons of the optimal witness.** The displacement vanishes where the fresh score
already keeps its margins, and elsewhere some comparison is tight. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ} {r : (κ → ℝ) × Row η κ → κ → ℝ}

/-- A hyperplane has probability zero. -/
theorem no_plane {q : κ → ℝ} (hq : q ≠ 0) (a : ℝ) : gv κ {w | q ⬝ᵥ w = a} = 0 := by
  have q0 : 0 < len q := lt_of_le_of_ne (len_nonneg q) fun h0 => hq (dotProduct_self_eq_zero.1 h0.symm)
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ κ, u = WithLp.toLp 2 q := ⟨_, rfl⟩
  have un : ‖u‖ ^ 2 ≠ 0 := by
    rw [EuclideanSpace.norm_sq_eq, hu]
    have : ∑ i, ‖q i‖ ^ 2 = len q := Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
    exact this.trans_ne q0.ne'
  have law : (gv κ).map (fun w => q ⬝ᵥ w) = gaussianReal 0 ⟨‖u‖ ^ 2, sq_nonneg _⟩ := by
    have h0 : (stdGaussian (EuclideanSpace ℝ κ)).map (innerSL ℝ u) = gaussianReal 0 ⟨‖u‖ ^ 2, sq_nonneg _⟩ := by
      rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm]
      congr 1
      exact NNReal.eq (by rw [Real.coe_toNNReal _ (sq_nonneg _)]; rfl)
    have h1 : (stdGaussian (EuclideanSpace ℝ κ)).map (fun x => x.ofLp) = gv κ := by
      have := (PiLp.volume_preserving_ofLp κ)
      rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
      exact Measure.map_id
    rw [← h1, Measure.map_map (by unfold dotProduct; fun_prop) (by fun_prop), ← h0]
    congr 1
    funext x
    change q ⬝ᵥ x.ofLp = inner ℝ u x
    rw [EuclideanSpace.inner_eq_star_dotProduct, hu, star_trivial, dotProduct_comm]
  have na := nullSingletonClass_gaussianReal (μ := 0) (v := ⟨‖u‖ ^ 2, sq_nonneg _⟩) fun h => un (congrArg NNReal.toReal h)
  have : (gv κ).map (fun w => q ⬝ᵥ w) {a} = 0 := by rw [law]; exact measure_singleton a
  rwa [Measure.map_apply (dot_cont_right q).measurable (measurableSet_singleton a)] at this

/-- The data of an optimal witness for unit margins. -/
structure Opt (ρ : Measure (Row η κ)) (o : Option η) (δ v : ℝ) (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) (r : (κ → ℝ) × Row η κ → κ → ℝ) : Prop where
  fit : Fit ρ δ A r
  keep : ∀ᵐ ω ∂(base κ ρ), Keeps (even κ 1) ω.2.2 (out A L r ω)
  flatA : Flat A
  flatL : Flat L
  cost : MNL.cost o A L ≤ v
  least : ∀ A L, Flat A → Flat L → Passes ρ δ (even κ 1) A L → v ≤ MNL.cost o A L

theorem Opt.all {v : ℝ} (h : Opt ρ o δ v A L r) : ∀ A L, Meets ρ δ (wedge (even κ 1)) A L → v ≤ MNL.cost o A L := fun A L g => by
  obtain ⟨A', L', g1, g2, g3, g4⟩ := g.center (o := o) (wedge_closed _) (wedge_convex _) fun l y y' he hy j hj => by
    have := hy j hj
    rwa [he] at this
  exact (h.least A' L' g1 g2 g3).trans g4

/-- A displacement that keeps the margins after a partial reduction was zero there. -/
theorem Opt.trim {v : ℝ} (h : Opt ρ o δ v A L r) (δ0 : 0 < δ) {E : Set ((κ → ℝ) × Row η κ)} (mE : MeasurableSet E) {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1)
    (k : ∀ᵐ ω ∂(base κ ρ), seen A ω ∈ E → Keeps (even κ 1) ω.2.2 (plain A L ω + (1 - t) • r (seen A ω))) :
    ∀ᵐ ω ∂(base κ ρ), seen A ω ∈ E → r (seen A ω) = 0 := by
  classical
  let r' : (κ → ℝ) × Row η κ → κ → ℝ := fun a => (if a ∈ E then 1 - t else 1 : ℝ) • r a
  have ms : Measurable (seen (s := κ) (B := Row η κ) A) := (MNL.seen_law ρ A).measurable
  have mi : Measurable fun a : (κ → ℝ) × Row η κ => (if a ∈ E then 1 - t else 1 : ℝ) := Measurable.ite mE measurable_const measurable_const
  have mr : Measurable r' := mi.smul h.fit.1
  have b : ∀ ω, |(if seen A ω ∈ E then 1 - t else 1 : ℝ)| ≤ 1 := fun ω => by
    split_ifs
    · rw [abs_le]; constructor <;> linarith
    · simp
  have f : Fit ρ δ A r' := by
    refine ⟨mr, h.fit.2.psd, h.fit.2.mN, h.fit.2.mb, mr.comp ms, h.fit.2.law, ?_, fun u => ?_⟩
    · refine h.fit.2.sq.mono (mr.comp ms).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      change ‖(if seen A ω ∈ E then 1 - t else 1 : ℝ) • r (seen A ω)‖ ≤ ‖r (seen A ω)‖
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (b ω)
    · refine le_trans ?_ (h.fit.2.budget u)
      have i1 : Integrable (fun ω => (u ⬝ᵥ r (seen A ω)) ^ 2) (base κ ρ) := (dot_memLp h.fit.2.sq u).integrable_sq
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) i1 (Eventually.of_forall fun ω => ?_)
      change (u ⬝ᵥ ((if seen A ω ∈ E then 1 - t else 1 : ℝ) • r (seen A ω))) ^ 2 ≤ (u ⬝ᵥ r (seen A ω)) ^ 2
      rw [dotProduct_smul, smul_eq_mul, mul_pow]
      refine mul_le_of_le_one_left (sq_nonneg _) ?_
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (b ω)
  have k' : ∀ᵐ ω ∂(base κ ρ), Keeps (even κ 1) ω.2.2 (out A L r' ω) := by
    filter_upwards [k, h.keep] with ω h1 h2
    by_cases hE : seen A ω ∈ E
    · have := h1 hE
      have e : out A L r' ω = plain A L ω + (1 - t) • r (seen A ω) := by
        change plain A L ω + (if seen A ω ∈ E then 1 - t else 1 : ℝ) • r (seen A ω) = _
        rw [if_pos hE]
      rwa [e]
    · have e : out A L r' ω = out A L r ω := by
        change plain A L ω + (if seen A ω ∈ E then 1 - t else 1 : ℝ) • r (seen A ω) = plain A L ω + r (seen A ω)
        rw [if_neg hE, one_smul]
      rwa [e]
  obtain ⟨-, -, e, -⟩ := same δ0 (wedge_closed _) (wedge_convex _) h.all h.fit f h.keep k' h.cost h.cost
  filter_upwards [e] with ω hω hE
  have e1 : r (seen A ω) = (if seen A ω ∈ E then 1 - t else 1 : ℝ) • r (seen A ω) := hω
  rw [if_pos hE, sub_smul, one_smul] at e1
  have e2 : t • r (seen A ω) = 0 := by
    have := sub_eq_zero.2 e1
    rwa [sub_sub_cancel] at this
  exact (smul_eq_zero.1 e2).resolve_left t0.ne'

/-- The set of scores and rows that keep the margins with room `t`. -/
theorem keeps_both (m : κ → κ → ℝ) {f : (κ → ℝ) × Row η κ → κ → ℝ} (mf : Measurable f) : MeasurableSet {a : (κ → ℝ) × Row η κ | Keeps m a.2.2 (f a)} :=
  keeps_meas m measurable_snd mf

theorem Opt.free {v : ℝ} (h : Opt ρ o δ v A L r) (δ0 : 0 < δ) : ∀ᵐ ω ∂(base κ ρ), Keeps (even κ 1) ω.2.2 (plain A L ω) → r (seen A ω) = 0 := by
  have m1 : Measurable fun a : (κ → ℝ) × Row η κ => a.1 + Lᵀ *ᵥ a.2.1 := measurable_fst.add ((mulVec_cont _).measurable.comp (measurable_fst.comp measurable_snd))
  refine h.trim δ0 (keeps_both (even κ 1) m1) one_pos le_rfl (Eventually.of_forall fun ω hω => ?_)
  rw [sub_self, zero_smul, add_zero]
  exact hω

/-- If all comparisons have room, the displacement vanishes. -/
theorem Opt.room {v : ℝ} (h : Opt ρ o δ v A L r) (δ0 : 0 < δ) :
    ∀ᵐ ω ∂(base κ ρ), (∀ j, j ≠ ω.2.2 → 1 < out A L r ω ω.2.2 - out A L r ω j) → r (seen A ω) = 0 := by
  have m1 : Measurable fun a : (κ → ℝ) × Row η κ => a.1 + Lᵀ *ᵥ a.2.1 := measurable_fst.add ((mulVec_cont _).measurable.comp (measurable_fst.comp measurable_snd))
  have all : ∀ᵐ ω ∂(base κ ρ), ∀ n : ℕ, Keeps (even κ 1) ω.2.2 (plain A L ω + (1 - 1 / ((n : ℝ) + 1)) • r (seen A ω)) → r (seen A ω) = 0 := by
    refine ae_all_iff.2 fun n => ?_
    have m2 : Measurable fun a : (κ → ℝ) × Row η κ => a.1 + Lᵀ *ᵥ a.2.1 + (1 - 1 / ((n : ℝ) + 1)) • r a := m1.add (h.fit.1.const_smul (1 - 1 / ((n : ℝ) + 1)))
    refine h.trim δ0 (keeps_both (even κ 1) m2) (t := 1 / ((n : ℝ) + 1)) (by positivity) ?_ (Eventually.of_forall fun ω hω => hω)
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  filter_upwards [all] with ω h1 h2
  have ev : ∀ᶠ n : ℕ in atTop, ∀ j, j ≠ ω.2.2 → 1 < (plain A L ω + (1 - 1 / ((n : ℝ) + 1)) • r (seen A ω)) ω.2.2 - (plain A L ω + (1 - 1 / ((n : ℝ) + 1)) • r (seen A ω)) j := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j = ω.2.2
    · exact Eventually.of_forall fun _ h => absurd hj h
    · have l0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
      rw [sub_zero] at l0
      have l1 : Tendsto (fun n : ℕ => (plain A L ω + (1 - 1 / ((n : ℝ) + 1)) • r (seen A ω)) ω.2.2 - (plain A L ω + (1 - 1 / ((n : ℝ) + 1)) • r (seen A ω)) j) atTop
          (𝓝 (out A L r ω ω.2.2 - out A L r ω j)) := by
        have e : out A L r ω ω.2.2 - out A L r ω j = (plain A L ω ω.2.2 + 1 * r (seen A ω) ω.2.2) - (plain A L ω j + 1 * r (seen A ω) j) := by
          rw [one_mul, one_mul]; rfl
        rw [e]
        exact ((l0.mul_const _).const_add _).sub ((l0.mul_const _).const_add _)
      exact (l1.eventually_const_lt (h2 j hj)).mono fun _ g _ => g
  obtain ⟨n, hn⟩ := ev.exists
  exact h1 n fun j hj => (hn j hj).le

/-- Noise contrasts are not degenerate. -/
theorem Opt.contrast {v : ℝ} (h : Opt ρ o δ v A L r) (hρ : Model ρ o) {i j : κ} (hij : i ≠ j) : root A *ᵥ (Pi.single i 1 - Pi.single j 1) ≠ 0 := fun h0 => by
  obtain ⟨u, hu⟩ : ∃ u : κ → ℝ, u = Pi.single i 1 - Pi.single j 1 := ⟨_, rfl⟩
  rw [← hu] at h0
  have ud : ∀ y : κ → ℝ, u ⬝ᵥ y = y i - y j := fun y => by rw [hu, sub_dotProduct, single_one_dotProduct, single_one_dotProduct]
  have q0 : u ⬝ᵥ A *ᵥ u = 0 := by
    rw [← root_sq h.fit.2.psd, ← mulVec_mulVec, h0, mulVec_zero, dotProduct_zero]
  have n0 : ∀ ω : (κ → ℝ) × Row η κ, u ⬝ᵥ root A *ᵥ ω.1 = 0 := fun ω => by
    rw [dotProduct_mulVec, ← mulVec_transpose, root_symm, h0, zero_dotProduct]
  have r0 : ∀ᵐ ω ∂(base κ ρ), u ⬝ᵥ r (seen A ω) = 0 := by
    have b := h.fit.2.budget u
    rw [q0, mul_zero] at b
    have i1 : Integrable (fun ω => (u ⬝ᵥ r (seen A ω)) ^ 2) (base κ ρ) := (dot_memLp h.fit.2.sq u).integrable_sq
    have := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) i1).1 (le_antisymm b (integral_nonneg fun _ => sq_nonneg _))
    exact this.mono fun ω hω => pow_eq_zero_iff two_ne_zero |>.1 hω
  have k : ∀ᵐ ω ∂(base κ ρ), (ω.2.2 = i → 1 ≤ u ⬝ᵥ Lᵀ *ᵥ ω.2.1) ∧ (ω.2.2 = j → u ⬝ᵥ Lᵀ *ᵥ ω.2.1 ≤ -1) := by
    filter_upwards [h.keep, r0] with ω h1 h2
    have e : u ⬝ᵥ out A L r ω = u ⬝ᵥ Lᵀ *ᵥ ω.2.1 := by
      change u ⬝ᵥ (root A *ᵥ ω.1 + Lᵀ *ᵥ ω.2.1 + r (seen A ω)) = _
      rw [dotProduct_add, dotProduct_add, n0, h2, zero_add, add_zero]
    rw [← e, ud]
    constructor <;> intro hl
    · have := h1 j (by rw [hl]; exact hij.symm)
      rw [hl] at this
      exact this
    · have := h1 i (by rw [hl]; exact hij)
      rw [hl] at this
      have this : (1 : ℝ) ≤ out A L r ω j - out A L r ω i := this
      linarith
  have mp : MeasurePreserving (Prod.snd : (κ → ℝ) × Row η κ → Row η κ) (base κ ρ) ρ := measurePreserving_snd
  have mc : Measurable fun b : Row η κ => u ⬝ᵥ Lᵀ *ᵥ b.1 := (dot_cont_right u).measurable.comp ((mulVec_cont _).measurable.comp measurable_fst)
  have k' : ∀ᵐ b ∂ρ, (b.2 = i → 1 ≤ u ⬝ᵥ Lᵀ *ᵥ b.1) ∧ (b.2 = j → u ⬝ᵥ Lᵀ *ᵥ b.1 ≤ -1) := by
    have ms : MeasurableSet {b : Row η κ | (b.2 = i → 1 ≤ u ⬝ᵥ Lᵀ *ᵥ b.1) ∧ (b.2 = j → u ⬝ᵥ Lᵀ *ᵥ b.1 ≤ -1)} := by
      have a1 : MeasurableSet {b : Row η κ | b.2 = i} := measurable_snd (measurableSet_singleton i)
      have a2 : MeasurableSet {b : Row η κ | b.2 = j} := measurable_snd (measurableSet_singleton j)
      exact (a1.imp (measurableSet_le measurable_const mc)).inter (a2.imp (measurableSet_le mc measurable_const))
    have := (ae_map_iff mp.measurable.aemeasurable ms).2 k
    rwa [mp.map_eq] at this
  have mS : MeasurableSet {T : η → ℝ | ¬1 ≤ u ⬝ᵥ Lᵀ *ᵥ T} := (measurableSet_le measurable_const ((dot_cont_right u).measurable.comp (mulVec_cont _).measurable)).compl
  have z : ρ {b | b.1 ∈ {T : η → ℝ | ¬1 ≤ u ⬝ᵥ Lᵀ *ᵥ T} ∧ b.2 = i} = 0 := by
    refine measure_mono_null (fun b hb => ?_) (ae_iff.1 k')
    exact fun hc => hb.1 (hc.1 hb.2)
  have all : ∀ᵐ b ∂ρ, 1 ≤ u ⬝ᵥ Lᵀ *ᵥ b.1 := ae_iff.2 (hρ.overlap i _ mS z)
  have no : ∀ᵐ b ∂ρ, ¬b.2 = j := by
    filter_upwards [all, k'] with b h1 h2 h3
    linarith [h2.2 h3]
  have z2 : ρ {b | b.2 = j} = 0 := by
    have := ae_iff.1 no
    simpa only [not_not] using this
  exact (hρ.label_pos j).ne' (by rw [measureReal_def, z2, ENNReal.toReal_zero])

/-- A nondegenerate contrast of the fresh score has no atoms. -/
theorem no_atom {u : κ → ℝ} (h : root A *ᵥ u ≠ 0) (a : ℝ) : ∀ᵐ ω ∂(base κ ρ), u ⬝ᵥ plain A L ω ≠ a := by
  have ms : MeasurableSet {ω : (κ → ℝ) × Row η κ | u ⬝ᵥ plain A L ω ≠ a} :=
    (((dot_cont_right u).measurable.comp (plain_meas A L)) (measurableSet_singleton a)).compl
  have sw : MeasurePreserving (Prod.swap : Row η κ × (κ → ℝ) → (κ → ℝ) × Row η κ) (ρ.prod (gv κ)) (base κ ρ) := Measure.measurePreserving_swap
  rw [← sw.map_eq]
  refine (ae_map_iff sw.measurable.aemeasurable ms).2 ?_
  refine (Measure.ae_prod_iff_ae_ae (sw.measurable ms)).2 (Eventually.of_forall fun b => ?_)
  refine measure_mono_null (fun z hz => ?_) (no_plane h (a - u ⬝ᵥ Lᵀ *ᵥ b.1))
  have hz : u ⬝ᵥ (root A *ᵥ z + Lᵀ *ᵥ b.1) = a := not_not.1 hz
  rw [dotProduct_add, dotProduct_mulVec, ← mulVec_transpose, root_symm] at hz
  change root A *ᵥ u ⬝ᵥ z = _
  linarith

/-- Some comparison of the row is tight. -/
def Tight (l : κ) (y : κ → ℝ) : Prop := ∃ j, j ≠ l ∧ y l - y j ≤ 1

/-- **Tight comparisons of the optimal witness**: exactly where the fresh score fails its margins. -/
theorem Opt.tight {v : ℝ} (h : Opt ρ o δ v A L r) (hρ : Model ρ o) (δ0 : 0 < δ) :
    ∀ᵐ ω ∂(base κ ρ), Tight ω.2.2 (out A L r ω) ↔ ¬Keeps (even κ 1) ω.2.2 (plain A L ω) := by
  have na : ∀ᵐ ω ∂(base κ ρ), ∀ p : κ × κ, p.1 ≠ p.2 → plain A L ω p.1 - plain A L ω p.2 ≠ 1 := by
    refine ae_all_iff.2 fun p => ?_
    by_cases hp : p.1 = p.2
    · exact Eventually.of_forall fun _ h => absurd hp h
    · refine (no_atom (L := L) (h.contrast hρ hp) 1).mono fun ω hω _ => ?_
      rwa [sub_dotProduct, single_one_dotProduct, single_one_dotProduct] at hω
  filter_upwards [h.free δ0, h.room δ0, h.keep, na] with ω h1 h2 h3 h4
  have e : out A L r ω = plain A L ω + r (seen A ω) := rfl
  constructor
  · rintro ⟨j, hj, hs⟩ hk
    have z := h1 hk
    rw [e, z, add_zero] at hs
    exact h4 (ω.2.2, j) hj.symm (le_antisymm hs (hk j hj))
  · intro hk
    by_contra hn
    have z := h2 fun j hj => by
      by_contra hc
      exact hn ⟨j, hj, not_lt.1 hc⟩
    rw [e, z, add_zero] at h3
    exact hk h3

theorem tight_closed : IsClosed {p : (κ → ℝ) × Row η κ | Tight p.2.2 p.1} := by
  have e : {p : (κ → ℝ) × Row η κ | Tight p.2.2 p.1} = ⋃ l : κ, ⋃ j : κ, ({p | p.2.2 = l ∧ j ≠ l} ∩ {p | p.1 l - p.1 j ≤ 1}) := by
    ext p
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, Tight]
    constructor
    · rintro ⟨j, h1, h2⟩; exact ⟨p.2.2, j, ⟨rfl, h1⟩, h2⟩
    · rintro ⟨l, j, ⟨rfl, h1⟩, h2⟩; exact ⟨j, h1, h2⟩
  rw [e]
  refine isClosed_iUnion_of_finite fun l => isClosed_iUnion_of_finite fun j => IsClosed.inter ?_ ?_
  · have : IsClosed ((fun p : (κ → ℝ) × Row η κ => p.2.2) ⁻¹' {x | x = l ∧ j ≠ l}) := (isClosed_discrete _).preimage (continuous_snd.comp continuous_snd)
    exact this
  · exact isClosed_le (((continuous_apply l).comp continuous_fst).sub ((continuous_apply j).comp continuous_fst)) continuous_const

/-- The probability of a closed set is nearly upper semicontinuous in quadratic distance. -/
theorem closed_near {q : ℕ} {ν : Measure (Fin q → ℝ)} [IsProbabilityMeasure ν] (h2 : MemLp (fun x => x) 2 ν) {W : Set (Fin q → ℝ)} (hW : IsClosed W) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ ∀ μ : Measure (Fin q → ℝ), IsProbabilityMeasure μ → MemLp (fun x => x) 2 μ → W2 μ ν < ENNReal.ofReal e → μ.real W ≤ ν.real W + ε := by
  by_contra hcon
  push Not at hcon
  choose μ m1 m2 m3 m4 using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have w := (of_W2 (μ := fun n => (⟨μ n, m1 n⟩ : ProbabilityMeasure (Fin q → ℝ))) (ν := ⟨ν, inferInstance⟩) m2 h2 (e := fun n => 1 / ((n : ℝ) + 1))
    (fun n => by positivity) tendsto_one_div_add_atTop_nhds_zero_nat m3).1
  have ls := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto w hW
  have lt : limsup (fun n => (μ n) W) atTop < ENNReal.ofReal (ν.real W + ε) := by
    refine lt_of_le_of_lt ls ?_
    change ν W < _
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν W)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by rw [measureReal_def]; linarith)
  obtain ⟨n, hn⟩ := (Filter.eventually_lt_of_limsup_lt lt).exists
  have := m1 n
  have c := (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top (μ n) W)).1 hn
  exact absurd c (not_lt.2 (m4 n).le)

end MNL
