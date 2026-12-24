import Sufficiency

/-! **Margins.** Row constraints on gaps between scores, population fits that meet them, and the
operations on such fits: linear maps, relabelling of rows, limits and tightening. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]

/-- The score of the true class `l` exceeds the score of every rival `j` by `m l j`. -/
def Keeps (m : κ → κ → ℝ) (l : κ) (y : κ → ℝ) : Prop := ∀ j, j ≠ l → m l j ≤ y l - y j

theorem keeps_closed (m : κ → κ → ℝ) (l : κ) : IsClosed {y | Keeps m l y} := by
  have : {y | Keeps m l y} = ⋂ j, ⋂ _ : j ≠ l, {y : κ → ℝ | m l j ≤ y l - y j} := by ext y; simp [Keeps]
  rw [this]
  exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_le continuous_const ((continuous_apply l).sub (continuous_apply j))

theorem keeps_convex (m : κ → κ → ℝ) (l : κ) : Convex ℝ {y | Keeps m l y} := fun x hx y hy a b a0 b0 hab j hj => by
  have h1 := hx j hj
  have h2 := hy j hj
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc m l j = a * m l j + b * m l j := by rw [← add_mul, hab, one_mul]
    _ ≤ a * (x l - x j) + b * (y l - y j) := by gcongr
    _ = _ := by ring

theorem keeps_joint (m : κ → κ → ℝ) : IsClosed {p : Row η κ × (κ → ℝ) | Keeps m p.1.2 p.2} := by
  have : {p : Row η κ × (κ → ℝ) | Keeps m p.1.2 p.2} = ⋂ l : κ, ({p | p.1.2 = l}ᶜ ∪ {p | Keeps m l p.2}) := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
    refine ⟨fun h l => ?_, fun h => (h p.1.2).resolve_left fun h' => h' rfl⟩
    by_cases hl : p.1.2 = l
    · exact Or.inr (hl ▸ h)
    · exact Or.inl hl
  rw [this]
  refine isClosed_iInter fun l => IsClosed.union ?_ ((keeps_closed m l).preimage continuous_snd)
  exact ((isOpen_discrete {l}).preimage (continuous_snd.comp continuous_fst)).isClosed_compl

theorem Keeps.mono {m m' : κ → κ → ℝ} {l : κ} {y : κ → ℝ} (h : Keeps m l y) (hm : ∀ i j, i ≠ j → m' i j ≤ m i j) : Keeps m' l y :=
  fun j hj => (hm l j hj.symm).trans (h j hj)

theorem Keeps.smul {m : κ → κ → ℝ} {l : κ} {y : κ → ℝ} (h : Keeps m l y) {c : ℝ} (c0 : 0 ≤ c) : Keeps (fun i j => c * m i j) l (c • y) :=
  fun j hj => by simpa [mul_sub] using mul_le_mul_of_nonneg_left (h j hj) c0

theorem Keeps.add {m m' : κ → κ → ℝ} {l : κ} {y y' : κ → ℝ} (h : Keeps m l y) (h' : Keeps m' l y') :
    Keeps (fun i j => m i j + m' i j) l (y + y') := fun j hj => by
  have h1 := h j hj
  have h2 := h' j hj
  simp only [Pi.add_apply]
  linarith

section maps
variable {s t B B' Ω : Type} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t] [MeasurableSpace B] [MeasurableSpace B'] [MeasurableSpace Ω]
  {ρ : Measure B} [IsProbabilityMeasure ρ] {δ : ℝ} {A : Matrix s s ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {N R : Ω → s → ℝ} {b : Ω → B}

theorem memLp_mulVec (M : Matrix t s ℝ) (h : MemLp R 2 P) : MemLp (fun ω => M *ᵥ R ω) 2 P := memLp_pi_iff.2 fun i => dot_memLp h (M i)

/-- A linear map of a fit is a fit. -/
theorem Fits.push (h : Fits ρ δ A P N b R) (M : Matrix t s ℝ) :
    Fits ρ δ (M * A * Mᵀ) P (fun ω => M *ᵥ N ω) b (fun ω => M *ᵥ R ω) := by
  have q : ∀ v : t → ℝ, v ⬝ᵥ (M * A * Mᵀ) *ᵥ v = (Mᵀ *ᵥ v) ⬝ᵥ A *ᵥ (Mᵀ *ᵥ v) := fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v, ← mulVec_transpose]
  have p : (M * A * Mᵀ).PosSemidef := psd_of_quad (by rw [transpose_mul, transpose_mul, transpose_transpose, psd_symm h.psd, Matrix.mul_assoc]) fun v => by
    rw [q, ← root_len h.psd]; exact len_nonneg _
  have mM : Measurable fun x : s → ℝ => M *ᵥ x := (mulVec_cont M).measurable
  refine ⟨p, mM.comp h.mN, h.mb, mM.comp h.mR, ?_, memLp_mulVec M h.sq, fun v => ?_⟩
  · have e1 : P.map (fun ω => (M *ᵥ N ω, b ω)) = (P.map fun ω => (N ω, b ω)).map (Prod.map (fun x => M *ᵥ x) id) :=
      (Measure.map_map (mM.prodMap measurable_id) (h.mN.prodMk h.mb)).symm
    have e2 : (gauss A).map (fun x => M *ᵥ x) = gauss (M * A * Mᵀ) := by
      unfold gauss
      rw [Measure.map_map mM (mulVec_cont _).measurable]
      have : (fun x => M *ᵥ x) ∘ (fun z => root A *ᵥ z) = fun z => (M * root A) *ᵥ z := funext fun z => mulVec_mulVec _ _ _
      rw [this]
      refine image_normal p (M * root A) ?_
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (root A), root_gram h.psd, Matrix.mul_assoc]
    rw [e1, h.law, ← Measure.map_prod_map _ _ mM measurable_id, e2, Measure.map_id]
  · rw [q]
    refine le_trans (le_of_eq ?_) (h.budget (Mᵀ *ᵥ v))
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change (v ⬝ᵥ M *ᵥ R ω) ^ 2 = _
    rw [dotProduct_mulVec, ← mulVec_transpose]

/-- A fit for the rows is a fit for a function of the rows. -/
theorem Fits.relabel (h : Fits ρ δ A P N b R) {g : B → B'} (mg : Measurable g) : Fits (ρ.map g) δ A P N (fun ω => g (b ω)) R := by
  refine ⟨h.psd, h.mN, mg.comp h.mb, h.mR, ?_, h.sq, h.budget⟩
  have e1 : P.map (fun ω => (N ω, g (b ω))) = (P.map fun ω => (N ω, b ω)).map (Prod.map id g) :=
    (Measure.map_map (measurable_id.prodMap mg) (h.mN.prodMk h.mb)).symm
  rw [e1, h.law, ← Measure.map_prod_map _ _ measurable_id mg, Measure.map_id]

/-- A fit for a function of the rows is a fit for the rows. -/
theorem Fit.pull {g : B → B'} (mg : Measurable g) {r : (s → ℝ) × B' → s → ℝ} (h : Fit (ρ.map g) δ A r) :
    Fits ρ δ A (base s ρ) (fun ω => root A *ᵥ ω.1) Prod.snd (fun ω => r (seen A (ω.1, g ω.2))) ∧
      MeasurePreserving (fun ω : (s → ℝ) × B => (ω.1, g ω.2)) (base s ρ) (base s (ρ.map g)) := by
  have p : IsProbabilityMeasure (ρ.map g) := Measure.isProbabilityMeasure_map mg.aemeasurable
  have mp : MeasurePreserving (fun ω : (s → ℝ) × B => (ω.1, g ω.2)) (base s ρ) (base s (ρ.map g)) :=
    (MeasurePreserving.id (gv s)).prod ⟨mg, rfl⟩
  refine ⟨⟨h.2.psd, (mulVec_cont _).measurable.comp measurable_fst, measurable_snd, ?_, (seen_law ρ A).map_eq, h.2.sq.comp_measurePreserving mp, fun v => ?_⟩, mp⟩
  · exact h.2.mR.comp mp.measurable
  · refine le_trans (le_of_eq ?_) (h.2.budget v)
    exact moved mp (dot_memLp h.2.sq v)

end maps

variable {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ} {m : κ → κ → ℝ}

/-- **A witness.** The parameters `A`, `L` admit a displacement within the budget `δ A` such that all
scores keep the margins `m`. -/
def Passes (ρ : Measure (Row η κ)) (δ : ℝ) (m : κ → κ → ℝ) (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) : Prop :=
  ∃ r : (κ → ℝ) × Row η κ → κ → ℝ, Fit ρ δ A r ∧ ∀ᵐ ω ∂(base κ ρ), Keeps m ω.2.2 (root A *ᵥ ω.1 + Lᵀ *ᵥ ω.2.1 + r (seen A ω))

theorem keeps_meas {Ω : Type*} [MeasurableSpace Ω] (m : κ → κ → ℝ) {b : Ω → Row η κ} (mb : Measurable b) {y : Ω → κ → ℝ} (my : Measurable y) :
    MeasurableSet {ω | Keeps m (b ω).2 (y ω)} := (keeps_joint m).measurableSet.preimage (mb.prodMk my)

/-- Any fit whose scores keep the margins gives a witness. -/
theorem Fits.passes {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N R : Ω → κ → ℝ} {b : Ω → Row η κ}
    (h : Fits ρ δ A P N b R) (hk : ∀ᵐ ω ∂P, Keeps m (b ω).2 (N ω + Lᵀ *ᵥ (b ω).1 + R ω)) : Passes ρ δ m A L := by
  obtain ⟨r, h1, h2, -, -⟩ := h.standard
  refine ⟨r, h1, ?_⟩
  refine h2 (fun a => {y | Keeps m a.2.2 (a.1 + Lᵀ *ᵥ a.2.1 + y)}) ?_ (fun a => ?_) (fun a => ?_) hk
  · refine keeps_meas m (measurable_snd.comp measurable_fst) ?_
    exact ((measurable_fst.comp measurable_fst).add ((mulVec_cont _).measurable.comp (measurable_fst.comp (measurable_snd.comp measurable_fst)))).add measurable_snd
  · have := (keeps_convex m a.2.2).translate_preimage_right (a.1 + Lᵀ *ᵥ a.2.1)
    exact this
  · exact (keeps_closed m a.2.2).preimage (continuous_const.add continuous_id)

theorem Passes.mono (h : Passes ρ δ m A L) {m' : κ → κ → ℝ} (hm : ∀ i j, i ≠ j → m' i j ≤ m i j) : Passes ρ δ m' A L := by
  obtain ⟨r, h1, h2⟩ := h
  exact ⟨r, h1, h2.mono fun ω hω => hω.mono hm⟩

theorem Passes.psd (h : Passes ρ δ m A L) : A.PosSemidef := by
  obtain ⟨r, h1, -⟩ := h
  exact h1.2.psd

theorem quad_nonneg {A : Matrix κ κ ℝ} (h : A.PosSemidef) (v : κ → ℝ) : 0 ≤ v ⬝ᵥ A *ᵥ v := by
  rw [← root_len h]; exact len_nonneg _

theorem Passes.ratio (h : Passes ρ δ m A L) {δ' : ℝ} (hd : δ ≤ δ') : Passes ρ δ' m A L := by
  obtain ⟨r, h1, h2⟩ := h
  exact ⟨r, ⟨h1.1, h1.2.psd, h1.2.mN, h1.2.mb, h1.2.mR, h1.2.law, h1.2.sq, fun v => (h1.2.budget v).trans
    (mul_le_mul_of_nonneg_right hd (quad_nonneg h1.2.psd v))⟩, h2⟩

theorem Passes.scale (h : Passes ρ δ m A L) {c : ℝ} (c0 : 0 ≤ c) : Passes ρ δ (fun i j => c * m i j) (c ^ 2 • A) (c • L) := by
  obtain ⟨r, h1, h2⟩ := h
  have f := h1.2.push (c • (1 : Matrix κ κ ℝ))
  have e : (c • (1 : Matrix κ κ ℝ)) * A * (c • (1 : Matrix κ κ ℝ))ᵀ = c ^ 2 • A := by
    rw [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, sq]
  rw [e] at f
  refine f.passes (h2.mono fun ω hω => ?_)
  have := hω.smul c0
  simpa [smul_mulVec, transpose_smul, smul_add] using this

theorem entry_mulVec {ι : Type} [Fintype ι] (M : Matrix κ ι ℝ) (v : ι → ℝ) (i : κ) : (M *ᵥ v) i ^ 2 ≤ sqn M * len v := by
  have c := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M i j) v
  refine c.trans ?_
  have e : ∑ j, v j ^ 2 = len v := Finset.sum_congr rfl fun j _ => sq _
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (len_nonneg v)
  exact Finset.single_le_sum (f := fun i => ∑ j, M i j ^ 2) (fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- The scores of a fit at given parameters. -/
def score (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) (r : (κ → ℝ) × Row η κ → κ → ℝ) (ω : (κ → ℝ) × Row η κ) : κ → ℝ :=
  root A *ᵥ ω.1 + Lᵀ *ᵥ ω.2.1 + r (seen A ω)

theorem score_meas {r : (κ → ℝ) × Row η κ → κ → ℝ} (h : Fit ρ δ A r) (L : Matrix η κ ℝ) : Measurable (score A L r) := by
  have m1 : Measurable fun ω : (κ → ℝ) × Row η κ => root A *ᵥ ω.1 := (mulVec_cont _).measurable.comp measurable_fst
  have m2 : Measurable fun ω : (κ → ℝ) × Row η κ => Lᵀ *ᵥ ω.2.1 := (mulVec_cont _).measurable.comp (measurable_fst.comp measurable_snd)
  have m3 : Measurable fun ω : (κ → ℝ) × Row η κ => r (seen A ω) := h.2.mR
  exact (m1.add m2).add m3

theorem score_two (hρ : MemLp (fun b : Row η κ => b.1) 2 ρ) {r : (κ → ℝ) × Row η κ → κ → ℝ} (h : Fit ρ δ A r) (L : Matrix η κ ℝ) :
    MemLp (score A L r) 2 (base κ ρ) := by
  classical
  have b2 := base_two (s := κ) hρ
  have m1 : MemLp (fun ω : (κ → ℝ) × Row η κ => root A *ᵥ ω.1) 2 (base κ ρ) := memLp_mulVec _ b2.1
  have m2 : MemLp (fun ω : (κ → ℝ) × Row η κ => Lᵀ *ᵥ ω.2.1) 2 (base κ ρ) := memLp_mulVec _ b2.2
  have m3 : MemLp (fun ω : (κ → ℝ) × Row η κ => r (seen A ω)) 2 (base κ ρ) := h.2.sq
  exact (m1.add m2).add m3

/-- Close parameters give close scores. -/
theorem near_params (hρ : MemLp (fun b : Row η κ => b.1) 2 ρ) (S S' : Matrix κ κ ℝ) (K K' : Matrix κ η ℝ) (i : κ) :
    ∫ ω, ((S *ᵥ ω.1 + K *ᵥ ω.2.1) i - (S' *ᵥ ω.1 + K' *ᵥ ω.2.1) i) ^ 2 ∂(base κ ρ) ≤
      2 * (sqn (S - S') * ∫ ω, len ω.1 ∂(base κ ρ)) + 2 * (sqn (K - K') * ∫ ω, len ω.2.1 ∂(base κ ρ)) := by
  have b2 := base_two (s := κ) hρ
  have i1 := (len_int b2.1).1
  have i2 := (len_int b2.2).1
  have pt : ∀ ω : (κ → ℝ) × Row η κ, ((S *ᵥ ω.1 + K *ᵥ ω.2.1) i - (S' *ᵥ ω.1 + K' *ᵥ ω.2.1) i) ^ 2 ≤
      2 * (sqn (S - S') * len ω.1) + 2 * (sqn (K - K') * len ω.2.1) := fun ω => by
    have e : (S *ᵥ ω.1 + K *ᵥ ω.2.1) i - (S' *ᵥ ω.1 + K' *ᵥ ω.2.1) i = ((S - S') *ᵥ ω.1) i + ((K - K') *ᵥ ω.2.1) i := by
      rw [sub_mulVec, sub_mulVec]
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [e]
    have a1 := entry_mulVec (S - S') ω.1 i
    have a2 := entry_mulVec (K - K') ω.2.1 i
    nlinarith [sq_nonneg (((S - S') *ᵥ ω.1) i - ((K - K') *ᵥ ω.2.1) i)]
  have j1 : Integrable (fun ω : (κ → ℝ) × Row η κ => 2 * (sqn (S - S') * len ω.1)) (base κ ρ) := (i1.const_mul _).const_mul _
  have j2 : Integrable (fun ω : (κ → ℝ) × Row η κ => 2 * (sqn (K - K') * len ω.2.1)) (base κ ρ) := (i2.const_mul _).const_mul _
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (j1.add j2) (Eventually.of_forall pt)).trans (le_of_eq ?_)
  change ∫ ω, (2 * (sqn (S - S') * len ω.1) + 2 * (sqn (K - K') * len ω.2.1)) ∂(base κ ρ) = _
  rw [integral_add j1 j2, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]

/-- Convergent parameters give approximate fits. -/
theorem approach_params (hρ : MemLp (fun b : Row η κ => b.1) 2 ρ) {An : ℕ → Matrix κ κ ℝ} {Ln : ℕ → Matrix η κ ℝ} {dn : ℕ → ℝ}
    {r : ℕ → (κ → ℝ) × Row η κ → κ → ℝ} (h1 : ∀ n, Fit ρ (dn n) (An n) (r n)) (hA : Tendsto An atTop (𝓝 A)) (hL : Tendsto Ln atTop (𝓝 L))
    (hd : Tendsto dn atTop (𝓝 δ)) :
    Approach ρ δ A L (fun _ : ℕ => base κ ρ) (fun n ω => (ω, r n (seen (An n) ω))) (fun n => score (An n) (Ln n) (r n)) := by
  have psd : A.PosSemidef := isClosed_psd.mem_of_tendsto hA (Eventually.of_forall fun n => (h1 n).2.psd)
  have b2 := base_two (s := κ) hρ
  have rl : Tendsto (fun n => root (An n)) atTop (𝓝 (root A)) :=
    (root_cont A psd).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hA, Eventually.of_forall fun n => (h1 n).2.psd⟩)
  refine ⟨psd, fun n => measurable_id.prodMk (h1 n).2.mR, fun n => score_meas (h1 n) _, ?_, fun n => b2.1, fun n => b2.2, fun n => (h1 n).2.sq, fun n => score_two hρ (h1 n) _, hρ,
    fun i => ?_, fun j => ?_, fun v => ?_, fun i => ?_⟩
  · refine tendsto_const_nhds.congr fun n => Subtype.ext ?_
    exact (Measure.map_id (μ := base κ ρ)).symm
  · have e : ∫ ω, ω.1 i ^ 2 ∂(base κ ρ) = ∫ z, z i ^ 2 ∂(gv κ) :=
      moved (f := fun z : κ → ℝ => z i) (measurePreserving_fst (μ := gv κ) (ν := ρ)) (memLp_pi_iff.1 gv_two i)
    exact tendsto_const_nhds.congr fun _ => e.symm
  · have e : ∫ ω, ω.2.1 j ^ 2 ∂(base κ ρ) = ∫ b, b.1 j ^ 2 ∂ρ :=
      moved (f := fun b : Row η κ => b.1 j) (measurePreserving_snd (μ := gv κ) (ν := ρ)) (memLp_pi_iff.1 hρ j)
    exact tendsto_const_nhds.congr fun _ => e.symm
  · exact ⟨fun n => dn n * (v ⬝ᵥ An n *ᵥ v), fun n => (h1 n).2.budget v, hd.mul
      ((Continuous.tendsto (by unfold dotProduct mulVec dotProduct; fun_prop : Continuous fun M : Matrix κ κ ℝ => v ⬝ᵥ M *ᵥ v) A).comp hA)⟩
  · have l1 : Tendsto (fun n => sqn (root (An n) - root A)) atTop (𝓝 0) := by
      have := (continuous_sqn.tendsto _).comp (rl.sub_const (root A))
      rwa [sub_self, sqn_zero] at this
    have l2 : Tendsto (fun n => sqn ((Ln n)ᵀ - Lᵀ)) atTop (𝓝 0) := by
      have := (continuous_sqn.tendsto _).comp (hL.sub_const L)
      rw [sub_self, sqn_zero] at this
      refine this.congr fun n => ?_
      change sqn (Ln n - L) = _
      rw [← transpose_sub, sqn_transpose]
    have lim := ((l1.mul_const (∫ ω : (κ → ℝ) × Row η κ, len ω.1 ∂(base κ ρ))).const_mul 2).add
      ((l2.mul_const (∫ ω : (κ → ℝ) × Row η κ, len ω.2.1 ∂(base κ ρ))).const_mul 2)
    simp only [zero_mul, mul_zero, add_zero] at lim
    refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) lim
    refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun ω => ?_))) (near_params hρ (root (An n)) (root A) (Ln n)ᵀ Lᵀ i)
    simp only [score, full, Pi.add_apply]
    ring

/-- A closed condition on the margins survives a weak limit in which the margins converge. -/
theorem keeps_limit {X : ℕ → ProbabilityMeasure (Row η κ × (κ → ℝ))} {ν : ProbabilityMeasure (Row η κ × (κ → ℝ))} (w : Tendsto X atTop (𝓝 ν))
    {mn : ℕ → κ → κ → ℝ} (hm : ∀ i j, Tendsto (fun n => mn n i j) atTop (𝓝 (m i j)))
    (h : ∀ n, ∀ᵐ p ∂(X n : Measure (Row η κ × (κ → ℝ))), Keeps (mn n) p.1.2 p.2) : ∀ᵐ p ∂(ν : Measure (Row η κ × (κ → ℝ))), Keeps m p.1.2 p.2 := by
  have weaker : ∀ k : ℕ, ∀ᵐ p ∂(ν : Measure (Row η κ × (κ → ℝ))), Keeps (fun i j => m i j - 1 / ((k : ℝ) + 1)) p.1.2 p.2 := fun k => by
    have e0 : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have ev : ∀ᶠ n in atTop, ∀ i j, m i j - 1 / ((k : ℝ) + 1) ≤ mn n i j := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      exact ((hm i j).eventually_const_lt (show m i j - 1 / ((k : ℝ) + 1) < m i j by linarith)).mono fun _ h => h.le
    have cl := keeps_joint (η := η) fun i j => m i j - 1 / ((k : ℝ) + 1)
    have p1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto w cl
    have one : ∀ᶠ n in atTop, (X n : Measure (Row η κ × (κ → ℝ))) {p | Keeps (fun i j => m i j - 1 / ((k : ℝ) + 1)) p.1.2 p.2} = 1 := by
      filter_upwards [ev] with n hn
      exact (prob_compl_eq_zero_iff cl.measurableSet).1 ((h n).mono fun p hp => hp.mono fun i j _ => hn i j)
    rw [limsup_congr one, limsup_const] at p1
    exact (prob_compl_eq_zero_iff cl.measurableSet).2 (le_antisymm prob_le_one p1)
  filter_upwards [ae_all_iff.2 weaker] with x hx j hj
  have lim : Tendsto (fun k : ℕ => m x.1.2 j - 1 / ((k : ℝ) + 1)) atTop (𝓝 (m x.1.2 j)) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (m x.1.2 j)
  exact le_of_tendsto' lim fun k => hx k j hj

/-- **Limits of witnesses.** The ratio and the margins may vary along the sequence. -/
theorem Passes.limit (hρ : MemLp (fun b : Row η κ => b.1) 2 ρ) {An : ℕ → Matrix κ κ ℝ} {Ln : ℕ → Matrix η κ ℝ} {dn : ℕ → ℝ}
    {mn : ℕ → κ → κ → ℝ} (h : ∀ n, Passes ρ (dn n) (mn n) (An n) (Ln n)) (hA : Tendsto An atTop (𝓝 A)) (hL : Tendsto Ln atTop (𝓝 L))
    (hd : Tendsto dn atTop (𝓝 δ)) (hm : ∀ i j, Tendsto (fun n => mn n i j) atTop (𝓝 (m i j))) : Passes ρ δ m A L := by
  classical
  choose r h1 h2 using h
  have ap := approach_params hρ h1 hA hL hd
  obtain ⟨φ, hφ, π, f, w, -⟩ := ap.limit
  refine f.passes ?_
  have mlim : Measurable fun x : Tri κ η κ => (x.1.2, full A L x) := (measurable_snd.comp measurable_fst).prodMk (full_cont A L).measurable
  have k := keeps_limit w (mn := fun n => mn (φ n)) (fun i j => (hm i j).comp hφ.tendsto_atTop) fun n => by
    refine (ae_map_iff (((measurable_snd.comp measurable_fst).comp (ap.mx (φ n))).prodMk (ap.mY (φ n))).aemeasurable (keeps_joint (mn (φ n))).measurableSet).2 ?_
    exact h2 (φ n)
  exact (ae_map_iff mlim.aemeasurable (keeps_joint m).measurableSet).1 k

end MNL
