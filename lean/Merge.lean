import Joint

/-! **Merged labels.** Merging the labels by a map and repeating the scores of the merged problem. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ ι : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ}

/-- The matrix that reads the coordinate `f i`. -/
def reads {s t : Type} [DecidableEq s] (f : t → s) : Matrix t s ℝ := Matrix.of fun i j => if f i = j then 1 else 0

theorem reads_apply {s t : Type} [Fintype s] [DecidableEq s] (f : t → s) (y : s → ℝ) (i : t) : (reads f *ᵥ y) i = y (f i) := by
  simp [reads, mulVec, dotProduct]

/-- Relabeling a row. -/
def rename (q : κ → ι) (b : Row η κ) : Row η ι := (b.1, q b.2)

theorem rename_meas (q : κ → ι) : Measurable (rename (η := η) q) := measurable_fst.prodMk ((measurable_of_finite q).comp measurable_snd)

/-- The law of the marks and the merged label. -/
def merge (q : κ → ι) (ρ : Measure (Row η κ)) : Measure (Row η ι) := ρ.map (rename q)

instance merge_prob (q : κ → ι) : IsProbabilityMeasure (merge q ρ) := Measure.isProbabilityMeasure_map (rename_meas q).aemeasurable

theorem merge_mp (q : κ → ι) : MeasurePreserving (rename q) ρ (merge q ρ) := ⟨rename_meas q, rfl⟩

/-- The assumptions pass to merged labels. -/
theorem Model.merge (h : Model ρ o) {q : κ → ι} (hq : Function.Surjective q) : Model (merge q ρ) o := by
  have mp := merge_mp (ρ := ρ) q
  have mf : Measurable fun b : Row η ι => b.1 := measurable_fst
  refine ⟨?_, fun v hv => ?_, fun i S mS hS => ?_, ?_, fun i hi => ?_⟩
  · exact (memLp_map_measure_iff (g := fun b : Row η ι => b.1) mf.aestronglyMeasurable (rename_meas q).aemeasurable).2 h.two
  · have : ∫ b, (v ⬝ᵥ b.1) ^ 2 ∂(MNL.merge q ρ) = ∫ b, (v ⬝ᵥ b.1) ^ 2 ∂ρ :=
      integral_map (rename_meas q).aemeasurable (((dot_cont_right v).measurable.comp mf).pow_const 2).aestronglyMeasurable
    rw [this]
    exact h.gram v hv
  · obtain ⟨j, rfl⟩ := hq i
    have m1 : MeasurableSet {b : Row η ι | b.1 ∈ S ∧ b.2 = q j} := (mf mS).inter (measurable_snd (measurableSet_singleton _))
    have m0 : MeasurableSet {b : Row η ι | b.1 ∈ S} := mf mS
    rw [← mp.measure_preimage m0.nullMeasurableSet]
    rw [← mp.measure_preimage m1.nullMeasurableSet] at hS
    refine h.overlap j S mS (measure_mono_null (fun b hb => ?_) hS)
    exact ⟨hb.1, congrArg q hb.2⟩
  · rcases h.sign with ⟨c, hc⟩ | hc
    · refine Or.inl ⟨c, ?_⟩
      exact (ae_map_iff (rename_meas q).aemeasurable (((dot_cont_right c).measurable.comp mf) (measurableSet_singleton 1))).2 hc
    · refine Or.inr fun c c0 hn => hc c c0 ?_
      exact (ae_map_iff (rename_meas q).aemeasurable (measurableSet_le measurable_const ((dot_cont_right c).measurable.comp mf))).1 hn
  · exact (ae_map_iff (rename_meas q).aemeasurable (((measurable_pi_apply i).comp mf) (measurableSet_singleton 1))).2 (h.free i hi)

/-- Scores that are equal within the groups of the partition `π` and keep margin `m` between groups. -/
def glue (π : Setoid κ) (m : ℝ) (l : κ) : Set (κ → ℝ) := {y | ∀ j, (π j l → y j = y l) ∧ (¬π j l → m ≤ y l - y j)}

theorem glue_closed (π : Setoid κ) (m : ℝ) (l : κ) : IsClosed (glue π m l) := by
  have e : glue π m l = ⋂ j, ({y | π j l → y j = y l} ∩ {y | ¬π j l → m ≤ y l - y j}) := by
    ext y; simp only [glue, mem_ofPred_eq, mem_iInter, mem_inter_iff]
  rw [e]
  refine isClosed_iInter fun j => IsClosed.inter ?_ ?_
  · by_cases h : π j l
    · simp only [h, forall_const]; exact isClosed_eq (continuous_apply j) (continuous_apply l)
    · simp only [h, IsEmpty.forall_iff]; exact isClosed_univ
  · by_cases h : π j l
    · simp only [h, not_true_eq_false, IsEmpty.forall_iff]; exact isClosed_univ
    · simp only [h, not_false_eq_true, forall_const]; exact isClosed_le continuous_const ((continuous_apply l).sub (continuous_apply j))

theorem glue_convex (π : Setoid κ) (m : ℝ) (l : κ) : Convex ℝ (glue π m l) := by
  intro y hy z hz a b a0 b0 hab j
  have g1 := hy j
  have g2 := hz j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun h => by rw [g1.1 h, g2.1 h], fun h => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (g1.2 h) a0
  have h2 := mul_le_mul_of_nonneg_left (g2.2 h) b0
  have : m = a * m + b * m := by rw [← add_mul, hab, one_mul]
  linarith

theorem glue_gappy (π : Setoid κ) (m : ℝ) : Gappy (glue π m) := fun l y y' he hy j => by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (hy j).1 h
    have := he j l
    linarith
  · rw [← he]; exact (hy j).2 h

/-- **Repeating the scores of a merged witness.** -/
theorem Passes.lift {q : κ → ι} {m : ℝ} {A : Matrix ι ι ℝ} {L : Matrix η ι ℝ} (h : Passes (merge q ρ) δ (even ι m) A L) :
    Meets ρ δ (glue (Setoid.ker q) m) (reads q * A * (reads q)ᵀ) (L * (reads q)ᵀ) := by
  obtain ⟨r, h1, h2⟩ := h
  have pr : IsProbabilityMeasure (ρ.map (rename q)) := merge_prob q
  obtain ⟨f, mp⟩ := h1.pull (rename_meas q)
  refine (f.push (reads q)).meets (glue_closed _ m) (glue_convex _ m) ?_
  filter_upwards [mp.quasiMeasurePreserving.ae h2] with ω hω
  have hω : Keeps (even ι m) (q ω.2.2) (root A *ᵥ ω.1 + Lᵀ *ᵥ ω.2.1 + r (seen A (ω.1, rename q ω.2))) := hω
  obtain ⟨y, hy⟩ : ∃ y, y = root A *ᵥ ω.1 + Lᵀ *ᵥ ω.2.1 + r (seen A (ω.1, rename q ω.2)) := ⟨_, rfl⟩
  rw [← hy] at hω
  have e : reads q *ᵥ (root A *ᵥ ω.1) + (L * (reads q)ᵀ)ᵀ *ᵥ ω.2.1 + reads q *ᵥ r (seen A (ω.1, rename q ω.2)) = reads q *ᵥ y := by
    rw [transpose_mul, transpose_transpose, ← mulVec_mulVec, ← mulVec_add, ← mulVec_add, ← hy]
  change reads q *ᵥ (root A *ᵥ ω.1) + (L * (reads q)ᵀ)ᵀ *ᵥ ω.2.1 + reads q *ᵥ r (seen A (ω.1, rename q ω.2)) ∈ glue _ m ω.2.2
  rw [e]
  intro j
  rw [reads_apply, reads_apply]
  exact ⟨fun h => by rw [show q j = q ω.2.2 from h], fun h => hω (q j) h⟩

/-- Reading one score for each group. -/
theorem Fits.gather {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N R : Ω → κ → ℝ} {b : Ω → Row η κ} (q : κ → ι) (s : ι → κ)
    (h : Fits ρ δ A P N b R) : Fits (merge q ρ) δ (reads s * A * (reads s)ᵀ) P (fun ω => reads s *ᵥ N ω) (fun ω => rename q (b ω)) (fun ω => reads s *ᵥ R ω) ∧
      ∀ ω i, (reads s *ᵥ N ω + (L * (reads s)ᵀ)ᵀ *ᵥ (rename q (b ω)).1 + reads s *ᵥ R ω) i = (N ω + Lᵀ *ᵥ (b ω).1 + R ω) (s i) := by
  refine ⟨(h.push (reads s)).relabel (rename_meas q), fun ω i => ?_⟩
  have e : reads s *ᵥ N ω + (L * (reads s)ᵀ)ᵀ *ᵥ (rename q (b ω)).1 + reads s *ᵥ R ω = reads s *ᵥ (N ω + Lᵀ *ᵥ (b ω).1 + R ω) := by
    rw [transpose_mul, transpose_transpose, ← mulVec_mulVec, mulVec_add, mulVec_add]; rfl
  rw [e, reads_apply]

/-- **A glued witness is a witness for the merged labels.** -/
theorem Meets.descend {q : κ → ι} (hq : Function.Surjective q) {m : ℝ} (h : Meets ρ δ (glue (Setoid.ker q) m) A L) :
    ∃ A' L', Passes (merge q ρ) δ (even ι m) A' L' := by
  obtain ⟨r, h1, h2⟩ := h
  obtain ⟨s, hs⟩ := hq.hasRightInverse
  obtain ⟨f, e⟩ := h1.2.gather (L := L) q s
  refine ⟨_, _, f.passes (L := L * (reads s)ᵀ) (m := even ι m) ?_⟩
  filter_upwards [h2] with ω hω
  intro j hj
  rw [e ω, e ω]
  have hj : j ≠ q ω.2.2 := hj
  have g1 := (hω (s (q ω.2.2))).1 (hs _)
  have g2 := (hω (s j)).2 (fun hc => hj (by rw [← hs j]; exact hc))
  change m ≤ out A L r ω (s (q ω.2.2)) - out A L r ω (s j)
  rw [g1]
  exact g2

/-- Rescaling a glued witness. -/
theorem Meets.scale {π : Setoid κ} {m : ℝ} (h : Meets ρ δ (glue π m) A L) {c : ℝ} (c0 : 0 ≤ c) : Meets ρ δ (glue π (c * m)) (c ^ 2 • A) (c • L) := by
  obtain ⟨r, h1, h2⟩ := h
  have f := h1.2.push (c • (1 : Matrix κ κ ℝ))
  have e : (c • (1 : Matrix κ κ ℝ)) * A * (c • (1 : Matrix κ κ ℝ))ᵀ = c ^ 2 • A := by
    rw [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, sq]
  rw [e] at f
  refine f.meets (glue_closed _ _) (glue_convex _ _) ?_
  filter_upwards [h2] with ω hω
  have e2 : (c • (1 : Matrix κ κ ℝ)) *ᵥ (root A *ᵥ ω.1) + (c • L)ᵀ *ᵥ ω.2.1 + (c • (1 : Matrix κ κ ℝ)) *ᵥ r (seen A ω) = c • out A L r ω := by
    rw [smul_mulVec, one_mulVec, smul_mulVec, one_mulVec, transpose_smul, smul_mulVec, ← smul_add, ← smul_add]; rfl
  rw [e2]
  intro j
  have g := hω j
  simp only [Pi.smul_apply, smul_eq_mul]
  refine ⟨fun h => by rw [g.1 h], fun h => ?_⟩
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (g.2 h) c0

/-- A witness at a ratio is one at every larger ratio. -/
theorem Meets.ratio {K : κ → Set (κ → ℝ)} (h : Meets ρ δ K A L) {δ' : ℝ} (hd : δ ≤ δ') : Meets ρ δ' K A L := by
  obtain ⟨r, h1, h2⟩ := h
  exact ⟨r, ⟨h1.1, h1.2.psd, h1.2.mN, h1.2.mb, h1.2.mR, h1.2.law, h1.2.sq, fun v => (h1.2.budget v).trans
    (mul_le_mul_of_nonneg_right hd (quad_nonneg h1.2.psd v))⟩, h2⟩

/-- Margins that see only gaps. -/
theorem wedge_gappy (m : κ → κ → ℝ) : Gappy (wedge m) := fun l y y' he hy j hj => by
  have := hy j hj
  rwa [he] at this

theorem Passes.flat {m : κ → κ → ℝ} (h : Passes ρ δ m A L) : ∃ A' L', Flat A' ∧ Flat L' ∧ Passes ρ δ m A' L' ∧ cost o A' L' ≤ cost o A L :=
  Meets.center (o := o) (wedge_closed m) (wedge_convex m) (wedge_gappy m) h

/-- A group of the partition `π`, used as a single label. -/
def Block (π : Setoid κ) : Type := Quotient π

variable (π : Setoid κ)
instance : DecidableEq (Block π) := Classical.decEq _
instance : Finite (Block π) := inferInstanceAs (Finite (Quotient π))
instance : Fintype (Block π) := Fintype.ofFinite _
instance : TopologicalSpace (Block π) := ⊥
instance : DiscreteTopology (Block π) := ⟨rfl⟩
instance : MeasurableSpace (Block π) := ⊤
instance : BorelSpace (Block π) := ⟨borel_eq_top_of_discrete.symm⟩

/-- The group of a label. -/
def cls (i : κ) : Block π := Quotient.mk π i

variable {π}
theorem cls_eq {i j : κ} : cls π i = cls π j ↔ π i j := Quotient.eq
theorem cls_ker : Setoid.ker (cls π) = π := Setoid.ext fun _ _ => cls_eq
theorem cls_onto : Function.Surjective (cls π) := Quotient.mk_surjective

/-- The threshold `d_π` for separating the groups of `π`: the threshold for all classes of the merged problem. -/
def splitThr (ρ : Measure (Row η κ)) (π : Setoid κ) : ℝ := allThr (merge (cls π) ρ)

/-- The partition `π` has a witness with unit margin at ratio `δ`. -/
def Parted (ρ : Measure (Row η κ)) (δ : ℝ) (π : Setoid κ) : Prop := ∃ (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ), Meets ρ δ (glue π 1) A L

theorem splits_iff : Parted ρ δ π ↔ ∃ A L, Flat A ∧ Flat L ∧ Passes (merge (cls π) ρ) δ (even (Block π) 1) A L := by
  constructor
  · rintro ⟨A, L, h⟩
    rw [← cls_ker (π := π)] at h
    obtain ⟨A', L', h'⟩ := h.descend cls_onto
    obtain ⟨A2, L2, h1, h2, h3, -⟩ := h'.flat (o := none)
    exact ⟨A2, L2, h1, h2, h3⟩
  · rintro ⟨A, L, -, -, h⟩
    have := h.lift
    rw [cls_ker] at this
    exact ⟨_, _, this⟩

theorem splits_four : Parted ρ 4 π := by
  obtain ⟨b⟩ := nonempty_of_isProbabilityMeasure (merge (cls π) ρ)
  have : Nonempty (Block π) := ⟨b.2⟩
  exact splits_iff.2 ⟨_, _, cent_flat, zero_mulVec _, large_ratio (ρ := merge (cls π) ρ)⟩

/-- **A partition has a unit margin witness exactly above its threshold.** -/
theorem splits_above (δ0 : 0 < δ) : Parted ρ δ π ↔ splitThr ρ π < δ := by
  rw [splits_iff, ← worth_finite (o := none)]
  exact finite_above δ0 ⟨4, by norm_num, splits_iff.1 splits_four⟩

theorem splitThr_nonneg : 0 ≤ splitThr ρ π := Real.sInf_nonneg fun _ h => h.1.le

theorem splitThr_le (h : ∀ μ, δ < μ → Parted ρ μ π) (d0 : 0 ≤ δ) : splitThr ρ π ≤ δ :=
  le_of_forall_gt fun μ hμ => (splits_above (d0.trans_lt hμ)).1 (h μ hμ)

end MNL
