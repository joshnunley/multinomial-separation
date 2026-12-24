import Thresholds

/-! **Two groups need at most half a feature for each row**: `δ_all ≤ 1/2`, and the finest partition below a ratio. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ}

theorem root_one' {s : Type} [Fintype s] [DecidableEq s] : root (1 : Matrix s s ℝ) = 1 := by
  have h2 : (0 : Matrix s s ℝ) ≤ 1 := nonneg_iff_posSemidef.mpr PosSemidef.one
  exact (CFC.sqrt_eq_iff _ _ h2 h2).2 (Matrix.one_mul 1)

theorem part_two (e : ℝ) : MemLp (fun z : ℝ => max 0 (e * z)) 2 (gaussianReal 0 1) := by
  have h : MemLp (fun z : ℝ => e * z) 2 (gaussianReal 0 1) := (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).const_mul e
  refine h.of_le (measurable_const.max (measurable_const.mul measurable_id)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact max_le (abs_nonneg _) (le_abs_self _)

/-- Half of the second moment lies on each side. -/
theorem half_square {e : ℝ} (he : e = 1 ∨ e = -1) : ∫ z, (max 0 (e * z)) ^ 2 ∂(gaussianReal 0 1) = 1 / 2 := by
  have neg : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) := ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
  have i0 : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) := (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_sq
  have m0 : Measurable fun z : ℝ => (max 0 z) ^ 2 := (measurable_const.max measurable_id).pow_const 2
  have i1 : Integrable (fun z : ℝ => (max 0 z) ^ 2) (gaussianReal 0 1) := by
    refine i0.mono' m0.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rcases le_total 0 z with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h]; nlinarith [sq_nonneg z]
  have e1 : ∫ z, (max 0 (-z)) ^ 2 ∂(gaussianReal 0 1) = ∫ z, (max 0 z) ^ 2 ∂(gaussianReal 0 1) :=
    moved neg (by simpa only [one_mul] using part_two 1)
  have i2 : Integrable (fun z : ℝ => (max 0 (-z)) ^ 2) (gaussianReal 0 1) := neg.integrable_comp_of_integrable i1
  have e2 : ∫ z, ((max 0 z) ^ 2 + (max 0 (-z)) ^ 2) ∂(gaussianReal 0 1) = 1 := by
    have : ∀ z : ℝ, (max 0 z) ^ 2 + (max 0 (-z)) ^ 2 = z ^ 2 := fun z => by
      rcases le_total 0 z with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    simp only [this]
    have v := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at v
    simpa using v
  rw [integral_add i1 i2, e1] at e2
  rcases he with h | h
  · simp only [h, one_mul]; linarith
  · simp only [h, neg_one_mul, e1]; linarith

/-- The side of a label for the split of `i` from the other labels. -/
def side1 (i k : κ) : ℝ := if k = i then 1 else -1

theorem side_or (i k : κ) : side1 i k = 1 ∨ side1 i k = -1 := by
  unfold side1; by_cases h : k = i <;> simp [h]

theorem side_sq (i k : κ) : side1 i k * side1 i k = 1 := by rcases side_or i k with h | h <;> rw [h] <;> norm_num

/-- **One label can be separated from the others above the ratio one half.** -/
theorem splits_half (i : κ) (hδ : 1 / 2 < δ) : Parted ρ δ (Setoid.ker (side1 i)) := by
  obtain ⟨u, hu⟩ : ∃ u, u = δ - 1 / 2 := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; linarith
  obtain ⟨t, t0, ht⟩ : ∃ t : ℝ, 0 < t ∧ (1 + u) * (1 / 2) + (1 + 1 / u) * t ^ 2 ≤ δ := by
    have ct : Tendsto (fun t : ℝ => (1 + 1 / u) * t ^ 2) (𝓝[>] 0) (𝓝 ((1 + 1 / u) * 0 ^ 2)) := ((by fun_prop : Continuous fun t : ℝ => (1 + 1 / u) * t ^ 2).tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, h1, h2⟩ := ((ct.eventually_lt_const (show (1 + 1 / u) * 0 ^ 2 < u / 2 by simpa using half_pos u0)).and self_mem_nhdsWithin).exists
    exact ⟨t, h2, by rw [hu] at h1 ⊢; linarith⟩
  let r : (Unit → ℝ) × Row η κ → Unit → ℝ := fun x _ => side1 i x.2.2 * max 0 (t - side1 i x.2.2 * x.1 ())
  have ms : Measurable fun x : (Unit → ℝ) × Row η κ => side1 i x.2.2 := (measurable_of_finite (side1 i)).comp (measurable_snd.comp measurable_snd)
  have mz : Measurable fun x : (Unit → ℝ) × Row η κ => x.1 () := (measurable_pi_apply ()).comp measurable_fst
  have mr : Measurable r := measurable_pi_lambda _ fun _ => ms.mul (measurable_const.max (measurable_const.sub (ms.mul mz)))
  have se : ∀ ω : (Unit → ℝ) × Row η κ, seen (1 : Matrix Unit Unit ℝ) ω = ω := fun ω => by unfold seen; rw [root_one', one_mulVec]
  have pt : ∀ ω : (Unit → ℝ) × Row η κ, (r ω ()) ^ 2 ≤ (1 + u) * (max 0 (-(side1 i ω.2.2) * ω.1 ())) ^ 2 + (1 + 1 / u) * t ^ 2 := fun ω => by
    have e : (r ω ()) ^ 2 = (max 0 (t - side1 i ω.2.2 * ω.1 ())) ^ 2 := by
      change (side1 i ω.2.2 * _) ^ 2 = _
      rw [mul_pow, pow_two (side1 i ω.2.2), side_sq, one_mul]
    rw [e]
    obtain ⟨x, hx⟩ : ∃ x, x = max 0 (-(side1 i ω.2.2) * ω.1 ()) := ⟨_, rfl⟩
    have x0 : 0 ≤ x := hx ▸ le_max_left _ _
    have x1 : -(side1 i ω.2.2) * ω.1 () ≤ x := hx ▸ le_max_right _ _
    have b : max 0 (t - side1 i ω.2.2 * ω.1 ()) ≤ x + t := max_le (by linarith) (by linarith)
    rw [← hx]
    refine (pow_le_pow_left₀ (le_max_left _ _) b 2).trans ?_
    have e5 : (u * x - t) ^ 2 / u = u * x ^ 2 - 2 * x * t + 1 / u * t ^ 2 := by field_simp; ring
    have : 0 ≤ (u * x - t) ^ 2 / u := by positivity
    nlinarith
  have hz : ∀ l : κ, ∫ z : Unit → ℝ, (max 0 (-(side1 i l) * z ())) ^ 2 ∂(gv Unit) = 1 / 2 := fun l => by
    have mp : MeasurePreserving (fun z : Unit → ℝ => z ()) (gv Unit) (gaussianReal 0 1) := measurePreserving_eval (fun _ : Unit => gaussianReal 0 1) ()
    have h := half_square (e := -(side1 i l)) (by rcases side_or i l with h | h <;> rw [h] <;> norm_num)
    rw [← h]
    exact moved mp (part_two (-(side1 i l)))
  have z2 : MemLp (fun ω : (Unit → ℝ) × Row η κ => ω.1 ()) 2 (base Unit ρ) := (memLp_pi_iff.1 gv_two ()).comp_measurePreserving measurePreserving_fst
  have mq : Measurable fun ω : (Unit → ℝ) × Row η κ => (max 0 (-(side1 i ω.2.2) * ω.1 ())) ^ 2 := (measurable_const.max (ms.neg.mul mz)).pow_const 2
  have i1 : Integrable (fun ω : (Unit → ℝ) × Row η κ => (max 0 (-(side1 i ω.2.2) * ω.1 ())) ^ 2) (base Unit ρ) := by
    refine z2.integrable_sq.mono' mq.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have : (ω.1 ()) ^ 2 = (-(side1 i ω.2.2) * ω.1 ()) ^ 2 := by rw [mul_pow, neg_sq, pow_two (side1 i ω.2.2), side_sq, one_mul]
    rw [this]
    rcases le_total 0 (-(side1 i ω.2.2) * ω.1 ()) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, zero_pow two_ne_zero]; exact sq_nonneg _
  have half : ∫ ω, (max 0 (-(side1 i ω.2.2) * ω.1 ())) ^ 2 ∂(base Unit ρ) = 1 / 2 := by
    unfold base at i1 ⊢
    rw [integral_prod_symm _ i1]
    simp only [hz]
    rw [integral_const, probReal_univ, one_smul]
  have i2 : Integrable (fun ω : (Unit → ℝ) × Row η κ => (1 + u) * (max 0 (-(side1 i ω.2.2) * ω.1 ())) ^ 2 + (1 + 1 / u) * t ^ 2) (base Unit ρ) := (i1.const_mul _).add (integrable_const _)
  have r2 : MemLp (fun ω => r (seen (1 : Matrix Unit Unit ℝ) ω)) 2 (base Unit ρ) := by
    simp only [se]
    refine memLp_pi_iff.2 fun _ => (memLp_two_iff_integrable_sq ((measurable_pi_apply ()).comp mr).aestronglyMeasurable).2 ?_
    refine i2.mono' (((measurable_pi_apply ()).comp mr).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pt ω
  have f : Fits ρ δ (1 : Matrix Unit Unit ℝ) (base Unit ρ) (fun ω => root 1 *ᵥ ω.1) Prod.snd (fun ω => r (seen 1 ω)) := by
    refine ⟨PosSemidef.one, (mulVec_cont _).measurable.comp measurable_fst, measurable_snd, mr.comp (MNL.seen_law ρ 1).measurable, (MNL.seen_law ρ 1).map_eq, r2, fun v => ?_⟩
    have e : ∀ ω : (Unit → ℝ) × Row η κ, (v ⬝ᵥ r (seen 1 ω)) ^ 2 = (v ()) ^ 2 * (r ω ()) ^ 2 := fun ω => by
      rw [se, ← mul_pow]; simp [dotProduct]
    simp only [e]
    rw [integral_const_mul, one_mulVec]
    have b := integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg (r ω ())) i2 (Eventually.of_forall pt)
    rw [integral_add (i1.const_mul _) (integrable_const _), integral_const_mul, half, integral_const, probReal_univ, one_smul] at b
    have := mul_le_mul_of_nonneg_left (b.trans ht) (sq_nonneg (v ()))
    refine this.trans (le_of_eq ?_)
    simp [dotProduct]; ring
  obtain ⟨M, hM⟩ : ∃ M : Matrix κ Unit ℝ, M = Matrix.of fun k _ => side1 i k := ⟨_, rfl⟩
  refine splits_of (m := 2 * t) (by linarith) ((f.push M).meets (L := 0) (glue_closed _ _) (glue_convex _ _) (Eventually.of_forall fun ω => ?_))
  have val : ∀ k, (M *ᵥ (root 1 *ᵥ ω.1) + (0 : Matrix η κ ℝ)ᵀ *ᵥ ω.2.1 + M *ᵥ r (seen 1 ω)) k = side1 i k * (ω.1 () + r ω ()) := fun k => by
    rw [transpose_zero, zero_mulVec, add_zero, ← mulVec_add, root_one', one_mulVec, se, hM]
    simp [mulVec, dotProduct]
  have big : t ≤ side1 i ω.2.2 * (ω.1 () + r ω ()) := by
    change t ≤ side1 i ω.2.2 * (ω.1 () + side1 i ω.2.2 * max 0 (t - side1 i ω.2.2 * ω.1 ()))
    have : side1 i ω.2.2 * (ω.1 () + side1 i ω.2.2 * max 0 (t - side1 i ω.2.2 * ω.1 ())) = side1 i ω.2.2 * ω.1 () + max 0 (t - side1 i ω.2.2 * ω.1 ()) := by
      rw [mul_add, ← mul_assoc, side_sq, one_mul]
    rw [this]
    linarith [le_max_right 0 (t - side1 i ω.2.2 * ω.1 ())]
  intro k
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · have hk : side1 i k = side1 i ω.2.2 := hk
    rw [val, val, hk]
  · have hk : ¬side1 i k = side1 i ω.2.2 := hk
    have : side1 i k = -side1 i ω.2.2 := by
      rcases side_or i k with h | h <;> rcases side_or i ω.2.2 with h' | h' <;> rw [h, h'] at hk ⊢ <;> simp_all
    rw [val, val, this]
    linarith

/-- **The threshold for all classes is at most one half.** -/
theorem allThr_half (hρ : Model ρ o) (hκ : 2 ≤ Fintype.card κ) : allThr ρ ≤ 1 / 2 := by
  obtain ⟨-, i, j, hij, e⟩ := allThr_max hρ hκ
  rw [← e]
  refine (pairThr_le hρ (π := Setoid.ker (side1 i)) (i := i) (j := j) fun hc => ?_).trans (splitThr_le (fun μ hμ => splits_half i hμ) (by norm_num))
  have hc : side1 i i = side1 i j := hc
  unfold side1 at hc
  rw [if_pos rfl, if_neg (Ne.symm hij)] at hc
  norm_num at hc

/-- The partition into groups that cannot be separated at ratio `δ`: the common refinement of the partitions below `δ`. -/
def finest (ρ : Measure (Row η κ)) (δ : ℝ) : Setoid κ := sInf {π | splitThr ρ π < δ}

/-- **The finest partition below a ratio has a threshold below the ratio.** -/
theorem finest_thr (δ0 : 0 < δ) : splitThr ρ (finest ρ δ) < δ :=
  (splits_above δ0).1 (splits_all δ0 fun _ h => (splits_above δ0).2 h)

/-- **The groups are given by the pair thresholds**, when the ratio is none of them. -/
theorem finest_iff (hρ : Model ρ o) (δ0 : 0 < δ) (off : ∀ i j : κ, i ≠ j → pairThr ρ i j ≠ δ) {i j : κ} : finest ρ δ i j ↔ i = j ∨ δ < pairThr ρ i j := by
  constructor
  · intro h
    by_cases hij : i = j
    · exact Or.inl hij
    refine Or.inr (lt_of_le_of_ne (not_lt.1 fun hc => ?_) (Ne.symm (off i j hij)))
    obtain ⟨π, p1, p2⟩ := pairThr_min hρ hij
    exact p1 ((sInf_le (show π ∈ {π | splitThr ρ π < δ} from p2.trans_lt hc) : finest ρ δ ≤ π) h)
  · rintro (h | h)
    · rw [h]
    · by_contra hc
      exact absurd ((pairThr_le hρ hc).trans_lt (finest_thr δ0)) (not_lt.2 h.le)

variable {G : Type} [Fintype G] [DecidableEq G] [Nonempty G] [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **A group of the finest partition is strictly below its own weak threshold.** -/
theorem group_below (hρ : Model ρ o) (δ0 : 0 < δ) (off : ∀ i j : κ, i ≠ j → pairThr ρ i j ≠ δ) {f : G → κ} (hf : Function.Injective f)
    (grp : ∀ i j, i ∈ range f → (finest ρ δ i j ↔ j ∈ range f)) (hG : 2 ≤ Fintype.card G) : δ / mass ρ f < weakThr (part ρ f) := by
  have pr := part_prob (hρ.mass_pos f)
  have hm : Model (part ρ f) o := hρ.part hf
  by_contra hn
  rw [not_lt] at hn
  obtain ⟨-, a, b, hab, e⟩ := weakThr_min hm hG
  obtain ⟨θ, t1, t2⟩ := pairThr_min hm hab
  have s := refine_split hρ δ0.le hf grp (finest_thr δ0).le (θ := θ) (by rw [t2, e]; exact hn)
  have rel : finest ρ δ (f a) (f b) := (grp _ _ ⟨a, rfl⟩).2 ⟨b, rfl⟩
  have nrel : ¬refined (finest ρ δ) f θ (f a) (f b) := fun hc => by
    have := (refined_iff.1 hc).2.2 ⟨a, rfl⟩
    rw [Function.leftInverse_invFun hf, Function.leftInverse_invFun hf] at this
    exact t1 this
  have big := ((finest_iff hρ δ0 off).1 rel).resolve_left fun hc => hab (hf hc)
  exact absurd ((pairThr_le hρ nrel).trans s) (not_le.2 big)

end MNL
