import Part

/-! **Lemma 7, keeping a specified pair apart.** -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ}
  {r : (κ → ℝ) × Row η κ → κ → ℝ} {K : κ → Set (κ → ℝ)}

/-- The contrast of two labels. -/
def diff (i j : κ) : κ → ℝ := Pi.single i 1 - Pi.single j 1

theorem diff_dot (i j : κ) (y : κ → ℝ) : diff i j ⬝ᵥ y = y i - y j := by
  unfold diff; rw [sub_dotProduct, single_one_dotProduct, single_one_dotProduct]

/-- In a direction without noise the scores are linear in the marks. -/
theorem Fit.still (h : Fit ρ δ A r) (L : Matrix η κ ℝ) {v : κ → ℝ} (hv : v ⬝ᵥ A *ᵥ v = 0) : ∀ᵐ ω ∂(base κ ρ), v ⬝ᵥ out A L r ω = (L *ᵥ v) ⬝ᵥ ω.2.1 := by
  have b := h.2.budget v
  rw [hv, mul_zero] at b
  have i1 : Integrable (fun ω => (v ⬝ᵥ r (seen A ω)) ^ 2) (base κ ρ) := (dot_memLp h.2.sq v).integrable_sq
  have z := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) i1).1 (le_antisymm b (integral_nonneg fun _ => sq_nonneg _))
  have e2 : root A *ᵥ v = 0 := by
    have := root_len h.2.psd v
    rw [hv] at this
    exact dotProduct_self_eq_zero.1 this
  filter_upwards [z] with ω hω
  have hω : v ⬝ᵥ r (seen A ω) = 0 := pow_eq_zero_iff two_ne_zero |>.1 hω
  have e3 : v ⬝ᵥ root A *ᵥ ω.1 = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, root_symm, e2, zero_dotProduct]
  have e4 : v ⬝ᵥ Lᵀ *ᵥ ω.2.1 = (L *ᵥ v) ⬝ᵥ ω.2.1 := by
    rw [dotProduct_mulVec, vecMul_transpose]
  unfold out
  rw [dotProduct_add, dotProduct_add, hω, e3, e4, zero_add, add_zero]

/-- A linear bound on the rows of one label holds on all rows. -/
theorem Model.every (hρ : Model ρ o) {i : κ} {c : η → ℝ} {t : ℝ} (h : ∀ᵐ ω ∂(base κ ρ), ω.2.2 = i → t ≤ c ⬝ᵥ ω.2.1) : ∀ᵐ b ∂ρ, t ≤ c ⬝ᵥ b.1 := by
  have mp : MeasurePreserving (Prod.snd : (κ → ℝ) × Row η κ → Row η κ) (base κ ρ) ρ := measurePreserving_snd
  have mf : Measurable fun b : Row η κ => c ⬝ᵥ b.1 := (dot_cont_right c).measurable.comp measurable_fst
  have ms : MeasurableSet {b : Row η κ | b.2 = i → t ≤ c ⬝ᵥ b.1} := (measurable_snd (measurableSet_singleton i)).imp (measurableSet_le measurable_const mf)
  have h1 : ∀ᵐ b ∂ρ, b.2 = i → t ≤ c ⬝ᵥ b.1 := by
    rw [← mp.map_eq]
    exact (ae_map_iff mp.measurable.aemeasurable ms).2 h
  have mS : MeasurableSet {T : η → ℝ | ¬t ≤ c ⬝ᵥ T} := (measurableSet_le measurable_const (dot_cont_right c).measurable).compl
  refine ae_iff.2 (hρ.overlap i _ mS (measure_mono_null (fun b hb => ?_) (ae_iff.1 h1)))
  exact fun hc => hb.1 (hc hb.2)

/-- **Two labels without a noise contrast**: a gap that holds on the rows of one label holds for the marks on all rows. -/
theorem Meets.marks (hρ : Model ρ o) (h : Meets ρ δ K A L) {i j : κ} (hq : diff i j ⬝ᵥ A *ᵥ diff i j = 0) {t : ℝ} (hK : ∀ y ∈ K i, t ≤ y i - y j) :
    ∀ᵐ b ∂ρ, t ≤ (L *ᵥ diff i j) ⬝ᵥ b.1 := by
  obtain ⟨r, h1, h2⟩ := h
  refine hρ.every (i := i) ?_
  filter_upwards [h2, h1.still L hq] with ω a1 a2 hi
  rw [← a2, diff_dot]
  exact hK _ (by rw [← hi]; exact a1)

theorem diff_quad_symm (i j : κ) : diff j i ⬝ᵥ A *ᵥ diff j i = diff i j ⬝ᵥ A *ᵥ diff i j := by
  have : diff j i = -diff i j := by unfold diff; rw [neg_sub]
  rw [this, mulVec_neg, neg_dotProduct_neg]

theorem Meets.quad_nonneg (h : Meets ρ δ K A L) (v : κ → ℝ) : 0 ≤ v ⬝ᵥ A *ᵥ v := by
  obtain ⟨r, h1, -⟩ := h
  rw [← root_len h1.2.psd]; exact len_nonneg _

/-- **Separated labels have a noise contrast.** -/
theorem Meets.contrast (hρ : Model ρ o) (h : Meets ρ δ K A L) {i j : κ} {t : ℝ} (t0 : 0 < t) (h1 : ∀ y ∈ K i, t ≤ y i - y j) (h2 : ∀ y ∈ K j, t ≤ y j - y i) :
    0 < diff i j ⬝ᵥ A *ᵥ diff i j := by
  refine lt_of_le_of_ne (h.quad_nonneg _) fun h0 => ?_
  have a1 := h.marks hρ h0.symm h1
  have a2 := h.marks hρ (i := j) (j := i) (by rw [diff_quad_symm]; exact h0.symm) h2
  obtain ⟨b, b1, b2⟩ := (a1.and a2).exists
  have : diff j i = -diff i j := by unfold diff; rw [neg_sub]
  rw [this, mulVec_neg, neg_dotProduct] at b2
  linarith

/-- **A bounded shift along the noise directions** changes the ratio by an arbitrarily small amount. -/
theorem Fits.boost {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N R : Ω → κ → ℝ} {b : Ω → Row η κ} (h : Fits ρ δ A P N b R) (d0 : 0 ≤ δ)
    {μ : ℝ} (hμ : δ < μ) (g : κ → κ → ℝ) : ∃ e : ℝ, 0 < e ∧ Fits ρ μ A P N b (fun ω => R ω + e • (root A *ᵥ g (b ω).2)) := by
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ l, len (g l) + 1 := ⟨_, rfl⟩
  have G0 : 0 < G := by rw [hG]; have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => len_nonneg (g l); linarith
  have gG : ∀ l, len (g l) ≤ G := fun l => by
    rw [hG]; have := Finset.single_le_sum (fun l _ => len_nonneg (g l)) (Finset.mem_univ l); linarith
  obtain ⟨t, ht⟩ : ∃ t, t = (μ - δ) / (2 * (δ + 1)) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; exact div_pos (by linarith) (by linarith)
  have t1 : t * δ ≤ (μ - δ) / 2 := by
    have : t * (δ + 1) = (μ - δ) / 2 := by rw [ht]; field_simp
    nlinarith
  obtain ⟨w, hw⟩ : ∃ w, w = (1 + 1 / t) * G := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; positivity
  obtain ⟨e, he⟩ : ∃ e, e = min 1 ((μ - δ) / (2 * w)) := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; exact lt_min one_pos (div_pos (by linarith) (by linarith))
  have e1 : e ^ 2 * w ≤ (μ - δ) / 2 := by
    have a1 : e ≤ 1 := he ▸ min_le_left _ _
    have a2 : e ≤ (μ - δ) / (2 * w) := he ▸ min_le_right _ _
    have a3 : e * w ≤ (μ - δ) / 2 := by
      have := mul_le_mul_of_nonneg_right a2 w0.le
      rwa [show (μ - δ) / (2 * w) * w = (μ - δ) / 2 by field_simp] at this
    nlinarith [mul_nonneg e0.le w0.le]
  have ml : Measurable fun ω => root A *ᵥ g (b ω).2 := (measurable_of_finite fun l => root A *ᵥ g l).comp (measurable_snd.comp h.mb)
  have m2 : MemLp (fun ω => root A *ᵥ g (b ω).2) 2 P := by
    obtain ⟨C, hC⟩ : ∃ C, ∀ l, ‖root A *ᵥ g l‖ ≤ C := ⟨∑ l, ‖root A *ᵥ g l‖, fun l => Finset.single_le_sum (fun l _ => norm_nonneg (root A *ᵥ g l)) (Finset.mem_univ l)⟩
    exact MemLp.of_bound ml.aestronglyMeasurable C (Eventually.of_forall fun ω => hC _)
  refine ⟨e, e0, h.psd, h.mN, h.mb, h.mR.add (ml.const_smul e), h.law, h.sq.add (m2.const_smul e), fun v => ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, q = v ⬝ᵥ A *ᵥ v := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq, ← root_len h.psd]; exact len_nonneg _
  have cs : ∀ ω, (v ⬝ᵥ root A *ᵥ g (b ω).2) ^ 2 ≤ q * G := fun ω => by
    have : v ⬝ᵥ root A *ᵥ g (b ω).2 = (root A *ᵥ v) ⬝ᵥ g (b ω).2 := by rw [dotProduct_mulVec, ← mulVec_transpose, root_symm]
    rw [this]
    have c1 : ((root A *ᵥ v) ⬝ᵥ g (b ω).2) ^ 2 ≤ len (root A *ᵥ v) * len (g (b ω).2) := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (root A *ᵥ v) (g (b ω).2)
      simpa only [len, dotProduct, ← pow_two] using this
    rw [root_len h.psd, ← hq] at c1
    exact c1.trans (mul_le_mul_of_nonneg_left (gG _) q0)
  have i1 : Integrable (fun ω => (v ⬝ᵥ R ω) ^ 2) P := (dot_memLp h.sq v).integrable_sq
  have pt : ∀ ω, (v ⬝ᵥ (R ω + e • (root A *ᵥ g (b ω).2))) ^ 2 ≤ (1 + t) * (v ⬝ᵥ R ω) ^ 2 + e ^ 2 * w * q := fun ω => by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    obtain ⟨x, hx⟩ : ∃ x, x = v ⬝ᵥ R ω := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = v ⬝ᵥ root A *ᵥ g (b ω).2 := ⟨_, rfl⟩
    have c := cs ω
    rw [← hy] at c
    rw [← hx, ← hy]
    have y1 : (x + e * y) ^ 2 ≤ (1 + t) * x ^ 2 + (1 + 1 / t) * (e * y) ^ 2 := by
      have : 0 ≤ (t * x - e * y) ^ 2 / t := by positivity
      have e5 : (t * x - e * y) ^ 2 / t = t * x ^ 2 - 2 * x * (e * y) + 1 / t * (e * y) ^ 2 := by field_simp; ring
      nlinarith
    have y2 : (1 + 1 / t) * (e * y) ^ 2 ≤ e ^ 2 * w * q := by
      have : (1 + 1 / t) * (e * y) ^ 2 = (1 + 1 / t) * e ^ 2 * y ^ 2 := by ring
      rw [this, hw]
      have : (1 + 1 / t) * e ^ 2 * y ^ 2 ≤ (1 + 1 / t) * e ^ 2 * (q * G) := mul_le_mul_of_nonneg_left c (by positivity)
      linarith
    linarith
  have i2 : Integrable (fun ω => (1 + t) * (v ⬝ᵥ R ω) ^ 2 + e ^ 2 * w * q) P := (i1.const_mul _).add (integrable_const _)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _) i2 (Eventually.of_forall pt)).trans ?_
  rw [integral_add (i1.const_mul _) (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul, ← hq]
  have b1 := mul_le_mul_of_nonneg_left (h.budget v) (by linarith : 0 ≤ 1 + t)
  rw [← hq] at b1
  have b2 := mul_le_mul_of_nonneg_right t1 q0
  have b3 := mul_le_mul_of_nonneg_right e1 q0
  nlinarith

/-- Any positive margin can be rescaled to one. -/
theorem splits_of {π : Setoid κ} {m : ℝ} (m0 : 0 < m) (h : Meets ρ δ (glue π m) A L) : Parted ρ δ π := by
  have := h.scale (inv_nonneg.2 m0.le)
  rw [inv_mul_cancel₀ m0.ne'] at this
  exact ⟨_, _, this⟩

/-- The point of a label: its row in the square root of the covariance. -/
def point (A : Matrix κ κ ℝ) (h : κ) : κ → ℝ := root A *ᵥ Pi.single h 1

theorem point_dot (A : Matrix κ κ ℝ) (h : κ) (y : κ → ℝ) : (root A *ᵥ y) h = point A h ⬝ᵥ y := by
  unfold point
  rw [← single_one_dotProduct h (root A *ᵥ y), dotProduct_mulVec, ← mulVec_transpose, root_symm]

theorem point_diff (i j : κ) : root A *ᵥ diff i j = point A i - point A j := by unfold diff point; rw [mulVec_sub]

theorem len_pos {ι : Type} [Fintype ι] {v : ι → ℝ} (h : v ≠ 0) : 0 < len v := lt_of_le_of_ne (len_nonneg v) fun h0 => h (dotProduct_self_eq_zero.1 h0.symm)

/-- **Lemma 7 with a constant among the marks.** Identical points are grouped. -/
theorem pair_const (hρ : Model ρ o) (d0 : 0 ≤ δ) (h : Passes ρ δ (even κ 0) A L) {c : η → ℝ} (hc : ∀ᵐ b ∂ρ, c ⬝ᵥ b.1 = 1) {μ : ℝ} (hμ : δ < μ) :
    Parted ρ μ (Setoid.ker (point A)) := by
  have psd := h.psd
  obtain ⟨r, h1, h2⟩ := h
  have hm : Meets ρ δ (wedge (even κ 0)) A L := ⟨r, h1, h2⟩
  -- identical points have identical scores
  have eq1 : ∀ i j, point A i = point A j → ∀ᵐ ω ∂(base κ ρ), out A L r ω i = out A L r ω j := fun i j hij => by
    by_cases ij : i = j
    · subst ij; exact Eventually.of_forall fun _ => rfl
    have q0 : diff i j ⬝ᵥ A *ᵥ diff i j = 0 := by rw [← root_len psd, point_diff, hij, sub_self]; exact zero_dotProduct _
    have a1 := hm.marks hρ (i := i) (j := j) (t := 0) q0 fun y hy => hy j (Ne.symm ij)
    have a2 := hm.marks hρ (i := j) (j := i) (t := 0) (by rw [diff_quad_symm]; exact q0) fun y hy => hy i ij
    have mp : MeasurePreserving (Prod.snd : (κ → ℝ) × Row η κ → Row η κ) (base κ ρ) ρ := measurePreserving_snd
    filter_upwards [h1.still L q0, mp.quasiMeasurePreserving.ae a1, mp.quasiMeasurePreserving.ae a2] with ω b1 b2 b3
    have : diff j i = -diff i j := by unfold diff; rw [neg_sub]
    rw [this, mulVec_neg, neg_dotProduct] at b3
    rw [diff_dot] at b1
    linarith
  obtain ⟨m, m0, hm'⟩ := low_bound (ι := {p : κ × κ // point A p.1 ≠ point A p.2}) (f := fun p => len (point A p.1.1 - point A p.1.2)) fun p => len_pos (sub_ne_zero.2 p.2)
  obtain ⟨e, e0, f⟩ := h1.2.boost d0 hμ fun l => (2 : ℝ) • point A l
  obtain ⟨L', hL'⟩ : ∃ L' : Matrix η κ ℝ, L' = L - e • vecMulVec c fun k => len (point A k) := ⟨_, rfl⟩
  refine splits_of (m := e * m) (L := L') (mul_pos e0 m0) (f.meets (glue_closed _ _) (glue_convex _ _) ?_)
  have mp : MeasurePreserving (Prod.snd : (κ → ℝ) × Row η κ → Row η κ) (base κ ρ) ρ := measurePreserving_snd
  have eqs : ∀ᵐ ω ∂(base κ ρ), ∀ i j, point A i = point A j → out A L r ω i = out A L r ω j := ae_all_iff.2 fun i => ae_all_iff.2 fun j => by
    by_cases hij : point A i = point A j
    · exact (eq1 i j hij).mono fun ω hω _ => hω
    · exact Eventually.of_forall fun ω hc => absurd hc hij
  filter_upwards [h2, eqs, mp.quasiMeasurePreserving.ae hc] with ω b1 b2 b3
  have val : ∀ k, (root A *ᵥ ω.1 + L'ᵀ *ᵥ ω.2.1 + (r (seen A ω) + e • (root A *ᵥ ((2 : ℝ) • point A ω.2.2)))) k =
      out A L r ω k + e * (2 * (point A k ⬝ᵥ point A ω.2.2) - len (point A k)) := fun k => by
    have b3 : c ⬝ᵥ ω.2.1 = 1 := b3
    have a1 : (L'ᵀ *ᵥ ω.2.1) k = (Lᵀ *ᵥ ω.2.1) k - e * len (point A k) := by
      rw [hL', transpose_sub, transpose_smul, transpose_vecMulVec, sub_mulVec, smul_mulVec, vecMulVec_mulVec, b3]
      simp
    have a2 : (root A *ᵥ ((2 : ℝ) • point A ω.2.2)) k = 2 * (point A k ⬝ᵥ point A ω.2.2) := by
      rw [point_dot, dotProduct_smul, smul_eq_mul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a1, a2, out]
    ring
  intro j
  refine ⟨fun hj => ?_, fun hj => ?_⟩
  · have hj : point A j = point A ω.2.2 := hj
    rw [val, val, hj, b2 j ω.2.2 hj]
  · have hj : ¬point A j = point A ω.2.2 := hj
    have g1 : 0 ≤ out A L r ω ω.2.2 - out A L r ω j := b1 j fun hc => hj (by rw [hc])
    have g2 := hm' ⟨(ω.2.2, j), fun hc => hj hc.symm⟩
    have g3 : len (point A ω.2.2 - point A j) = len (point A ω.2.2) - 2 * (point A j ⬝ᵥ point A ω.2.2) + len (point A j) := by
      unfold len
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (point A ω.2.2) (point A j)]; ring
    change m ≤ len (point A ω.2.2 - point A j) at g2
    rw [val, val]
    have g4 := mul_le_mul_of_nonneg_left g2 e0.le
    rw [g3] at g4
    unfold len at g4 ⊢
    nlinarith

/-- A finite set of points contains a set of vertices: they span the same hull, and each is strictly exposed among them. -/
theorem vertices (a : κ → κ → ℝ) : ∃ V : Finset (κ → ℝ), (∀ p ∈ V, ∃ h, a h = p) ∧ (∀ h, a h ∈ convexHull ℝ (V : Set (κ → ℝ))) ∧
    ∀ p ∈ V, ∃ u : κ → ℝ, ∀ q ∈ V, q ≠ p → q ⬝ᵥ u < p ⬝ᵥ u := by
  classical
  let good : Finset (Finset (κ → ℝ)) := (Finset.univ.image a).powerset.filter fun V => ∀ h, a h ∈ convexHull ℝ (V : Set (κ → ℝ))
  have ne : good.Nonempty := ⟨Finset.univ.image a, Finset.mem_filter.2 ⟨Finset.mem_powerset_self _, fun h => subset_convexHull ℝ _ (by simp)⟩⟩
  obtain ⟨V, hV, least⟩ := good.exists_min_image Finset.card ne
  obtain ⟨V1, V2⟩ := Finset.mem_filter.1 hV
  have V1 := Finset.mem_powerset.1 V1
  refine ⟨V, fun p hp => ?_, V2, fun p hp => ?_⟩
  · obtain ⟨h, -, hh⟩ := Finset.mem_image.1 (V1 hp)
    exact ⟨h, hh⟩
  have hn : p ∉ convexHull ℝ ((V.erase p : Finset (κ → ℝ)) : Set (κ → ℝ)) := fun hc => by
    have sub : (V : Set (κ → ℝ)) ⊆ convexHull ℝ ((V.erase p : Finset (κ → ℝ)) : Set (κ → ℝ)) := fun q hq => by
      by_cases hqp : q = p
      · rw [hqp]; exact hc
      · exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hqp, hq⟩))
    have mem : V.erase p ∈ good := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ((Finset.erase_subset _ _).trans V1), fun h =>
      convexHull_min sub (convex_convexHull ℝ _) (V2 h)⟩
    have := least _ mem
    have := Finset.card_erase_lt_of_mem hp
    omega
  have cl : IsClosed (convexHull ℝ ((V.erase p : Finset (κ → ℝ)) : Set (κ → ℝ))) := ((V.erase p).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) cl hn
  have fe : ∀ y : κ → ℝ, f y = y ⬝ᵥ fun j => f (Pi.single j 1) := fun y => by
    conv_lhs => rw [show y = ∑ j, y j • (Pi.single j (1 : ℝ) : κ → ℝ) by
      ext k; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  refine ⟨-fun j => f (Pi.single j 1), fun q hq hqp => ?_⟩
  have := hu q (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hqp, hq⟩)))
  rw [dotProduct_neg, dotProduct_neg, ← fe, ← fe]
  linarith

end MNL
