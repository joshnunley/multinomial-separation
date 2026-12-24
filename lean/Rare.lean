import Halves
import Lowest

/-! **A rare third class.** With labels that are independent of the features and an intercept, a rare class splits off early while the full
separation stays late. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {o : Option η} {δ ε : ℝ}

/-- `E (Z - b)₊²` for a standard normal `Z`. -/
def tailSq (b : ℝ) : ℝ := ∫ z, max (z - b) 0 ^ 2 ∂(gaussianReal 0 1)

theorem tail_int (b : ℝ) : Integrable (fun z : ℝ => max (z - b) 0 ^ 2) (gaussianReal 0 1) := by
  have h2 : MemLp (fun z : ℝ => z - b) 2 (gaussianReal 0 1) := (memLp_id_gaussianReal' 2 (by norm_num)).sub (memLp_const b)
  refine h2.integrable_sq.mono' ((by fun_prop : Continuous fun z : ℝ => max (z - b) 0 ^ 2).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (z - b)]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) 2

theorem tail_nonneg (b : ℝ) : 0 ≤ tailSq b := integral_nonneg fun _ => sq_nonneg _

theorem real_neg : MeasurePreserving (fun z : ℝ => -z) (gaussianReal 0 1) (gaussianReal 0 1) := ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩

/-- `E (Z + b)₊²` with the sign of `Z` reversed. -/
theorem tail_flip (b : ℝ) : Integrable (fun z : ℝ => max (b - z) 0 ^ 2) (gaussianReal 0 1) ∧ ∫ z, max (b - z) 0 ^ 2 ∂(gaussianReal 0 1) = tailSq (-b) := by
  have e : ∀ z : ℝ, max (-z - -b) 0 ^ 2 = max (b - z) 0 ^ 2 := fun z => by rw [show -z - -b = b - z by ring]
  have i := real_neg.integrable_comp_of_integrable (tail_int (-b))
  have v := expect (f := fun z : ℝ => max (z - -b) 0 ^ 2) real_neg (tail_int (-b)).aestronglyMeasurable
  simp only [e] at v
  exact ⟨i.congr (Eventually.of_forall e), v⟩

/-- The displacement at margin zero for the split of `i` when the scores are moved by `b` toward the other labels. -/
def lag (i : κ) (b : ℝ) (l : κ) (z : ℝ) : ℝ := max (-(side1 i l) * (z - b)) 0

theorem lag_mean (i : κ) (b : ℝ) (l : κ) : Integrable (fun z => lag i b l z ^ 2) (gaussianReal 0 1) ∧ ∫ z, lag i b l z ^ 2 ∂(gaussianReal 0 1) = if l = i then tailSq (-b) else tailSq b := by
  unfold lag side1
  by_cases h : l = i
  · simp only [if_pos h]
    have e : ∀ z : ℝ, max (-1 * (z - b)) 0 ^ 2 = max (b - z) 0 ^ 2 := fun z => by rw [show -1 * (z - b) = b - z by ring]
    simp only [e]
    exact tail_flip b
  · simp only [if_neg h]
    have e : ∀ z : ℝ, max (- -1 * (z - b)) 0 ^ 2 = max (z - b) 0 ^ 2 := fun z => by rw [show - -1 * (z - b) = z - b by ring]
    simp only [e]
    exact ⟨tail_int b, rfl⟩

theorem lag_total (ρ : Measure (Row η κ)) [IsProbabilityMeasure ρ] (i : κ) (b : ℝ) : Integrable (fun ω : (Unit → ℝ) × Row η κ => lag i b ω.2.2 (ω.1 ()) ^ 2) (base Unit ρ) ∧
    ∫ ω, lag i b ω.2.2 (ω.1 ()) ^ 2 ∂(base Unit ρ) = ρ.real {b | b.2 = i} * tailSq (-b) + (1 - ρ.real {b | b.2 = i}) * tailSq b := by
  have ev : MeasurePreserving (fun z : Unit → ℝ => z ()) (gv Unit) (gaussianReal 0 1) := measurePreserving_eval (fun _ : Unit => gaussianReal 0 1) ()
  have ml : Measurable fun ω : (Unit → ℝ) × Row η κ => side1 i ω.2.2 := (measurable_of_finite (side1 i)).comp (measurable_snd.comp measurable_snd)
  have mz : Measurable fun ω : (Unit → ℝ) × Row η κ => ω.1 () := (measurable_pi_apply ()).comp measurable_fst
  have m : Measurable fun ω : (Unit → ℝ) × Row η κ => lag i b ω.2.2 (ω.1 ()) ^ 2 := ((ml.neg.mul (mz.sub_const b)).max measurable_const).pow_const 2
  have i0 : Integrable (fun ω : (Unit → ℝ) × Row η κ => lag i b ω.2.2 (ω.1 ()) ^ 2) (base Unit ρ) := by
    have h2 : MemLp (fun ω : (Unit → ℝ) × Row η κ => ω.1 () - b) 2 (base Unit ρ) := ((memLp_pi_iff.1 gv_two ()).comp_measurePreserving measurePreserving_fst).sub (memLp_const b)
    refine h2.integrable_sq.mono' m.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have s : (ω.1 () - b) ^ 2 = |-(side1 i ω.2.2) * (ω.1 () - b)| ^ 2 := by rw [sq_abs, mul_pow, neg_sq, pow_two (side1 i ω.2.2), side_sq, one_mul]
    rw [s]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) 2
  refine ⟨i0, ?_⟩
  have mi : MeasurableSet {b : Row η κ | b.2 = i} := measurable_snd (measurableSet_singleton i)
  have inner : ∀ r : Row η κ, ∫ z : Unit → ℝ, lag i b r.2 (z ()) ^ 2 ∂(gv Unit) = tailSq b + {b : Row η κ | b.2 = i}.indicator (fun _ => tailSq (-b) - tailSq b) r := fun r => by
    have h := lag_mean i b r.2
    refine ((expect (f := fun z => lag i b r.2 z ^ 2) ev h.1.aestronglyMeasurable).trans h.2).trans ?_
    by_cases hr : r.2 = i
    · rw [if_pos hr, indicator_of_mem (show r ∈ {b : Row η κ | b.2 = i} from hr)]; ring
    · rw [if_neg hr, indicator_of_notMem (show r ∉ {b : Row η κ | b.2 = i} from hr), add_zero]
  unfold base at i0 ⊢
  rw [integral_prod_symm _ i0]
  simp only [inner]
  rw [integral_add (integrable_const _) ((integrable_const _).indicator mi), integral_indicator_const _ mi, integral_const, probReal_univ, one_smul, smul_eq_mul]
  ring

/-- **One label against the others with an intercept.** For every shift `b` the split is possible above `P(l = i) E (Z + b)₊² + P(l ≠ i) E (Z - b)₊²`. -/
theorem splits_shift (hρ : Model ρ o) {i₀ : η} (ho : o = some i₀) (i : κ) (b : ℝ) (hδ : ρ.real {b | b.2 = i} * tailSq (-b) + (1 - ρ.real {b | b.2 = i}) * tailSq b < δ) :
    Parted ρ δ (Setoid.ker (side1 i)) := by
  obtain ⟨V, hV⟩ : ∃ V, V = ρ.real {b | b.2 = i} * tailSq (-b) + (1 - ρ.real {b | b.2 = i}) * tailSq b := ⟨_, rfl⟩
  obtain ⟨iq, eq⟩ := lag_total ρ i b
  rw [← hV] at eq hδ
  have V0 : 0 ≤ V := by rw [← eq]; exact integral_nonneg fun _ => sq_nonneg _
  obtain ⟨u, u0, hu⟩ : ∃ u : ℝ, 0 < u ∧ (1 + u) * V < δ := by
    have c : Tendsto (fun u : ℝ => (1 + u) * V) (𝓝[>] 0) (𝓝 ((1 + 0) * V)) := ((by fun_prop : Continuous fun u : ℝ => (1 + u) * V).tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨u, h1, h2⟩ := ((c.eventually_lt_const (show (1 + 0) * V < δ by linarith)).and self_mem_nhdsWithin).exists
    exact ⟨u, h2, h1⟩
  obtain ⟨t, t0, ht⟩ : ∃ t : ℝ, 0 < t ∧ (1 + u) * V + (1 + 1 / u) * t ^ 2 ≤ δ := by
    have ct : Tendsto (fun t : ℝ => (1 + 1 / u) * t ^ 2) (𝓝[>] 0) (𝓝 ((1 + 1 / u) * 0 ^ 2)) := ((by fun_prop : Continuous fun t : ℝ => (1 + 1 / u) * t ^ 2).tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, h1, h2⟩ := ((ct.eventually_lt_const (show (1 + 1 / u) * 0 ^ 2 < δ - (1 + u) * V by rw [zero_pow two_ne_zero, mul_zero]; linarith)).and self_mem_nhdsWithin).exists
    exact ⟨t, h2, by linarith⟩
  let r : (Unit → ℝ) × Row η κ → Unit → ℝ := fun x _ => side1 i x.2.2 * max 0 (t - side1 i x.2.2 * (x.1 () - b))
  have ms : Measurable fun x : (Unit → ℝ) × Row η κ => side1 i x.2.2 := (measurable_of_finite (side1 i)).comp (measurable_snd.comp measurable_snd)
  have mz : Measurable fun x : (Unit → ℝ) × Row η κ => x.1 () := (measurable_pi_apply ()).comp measurable_fst
  have mr : Measurable r := measurable_pi_lambda _ fun _ => ms.mul (measurable_const.max (measurable_const.sub (ms.mul (mz.sub_const b))))
  have se : ∀ ω : (Unit → ℝ) × Row η κ, seen (1 : Matrix Unit Unit ℝ) ω = ω := fun ω => by unfold seen; rw [root_one', one_mulVec]
  have pt : ∀ ω : (Unit → ℝ) × Row η κ, (r ω ()) ^ 2 ≤ (1 + u) * lag i b ω.2.2 (ω.1 ()) ^ 2 + (1 + 1 / u) * t ^ 2 := fun ω => by
    have e : (r ω ()) ^ 2 = (max 0 (t - side1 i ω.2.2 * (ω.1 () - b))) ^ 2 := by
      change (side1 i ω.2.2 * _) ^ 2 = _
      rw [mul_pow, pow_two (side1 i ω.2.2), side_sq, one_mul]
    rw [e]
    obtain ⟨x, hx⟩ : ∃ x, x = lag i b ω.2.2 (ω.1 ()) := ⟨_, rfl⟩
    have x0 : 0 ≤ x := hx ▸ le_max_right _ _
    have x1 : -(side1 i ω.2.2) * (ω.1 () - b) ≤ x := hx ▸ le_max_left _ _
    have bd : max 0 (t - side1 i ω.2.2 * (ω.1 () - b)) ≤ x + t := max_le (by linarith) (by linarith)
    rw [← hx]
    refine (pow_le_pow_left₀ (le_max_left _ _) bd 2).trans ?_
    have e5 : (u * x - t) ^ 2 / u = u * x ^ 2 - 2 * x * t + 1 / u * t ^ 2 := by field_simp; ring
    have : 0 ≤ (u * x - t) ^ 2 / u := by positivity
    nlinarith
  have i2 : Integrable (fun ω : (Unit → ℝ) × Row η κ => (1 + u) * lag i b ω.2.2 (ω.1 ()) ^ 2 + (1 + 1 / u) * t ^ 2) (base Unit ρ) := (iq.const_mul _).add (integrable_const _)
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
    have bd := integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg (r ω ())) i2 (Eventually.of_forall pt)
    rw [integral_add (iq.const_mul _) (integrable_const _), integral_const_mul, eq, integral_const, probReal_univ, one_smul] at bd
    have := mul_le_mul_of_nonneg_left (bd.trans ht) (sq_nonneg (v ()))
    refine this.trans (le_of_eq ?_)
    simp [dotProduct]; ring
  obtain ⟨M, hM⟩ : ∃ M : Matrix κ Unit ℝ, M = Matrix.of fun k _ => side1 i k := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Matrix η κ ℝ, L = Matrix.of fun j k => if j = i₀ then -b * side1 i k else 0 := ⟨_, rfl⟩
  have one : ∀ᵐ ω ∂(base Unit ρ), ω.2.1 i₀ = 1 := (measurePreserving_snd (μ := gv Unit) (ν := ρ)).quasiMeasurePreserving.ae (hρ.free i₀ ho)
  refine splits_of (m := 2 * t) (by linarith) ((f.push M).meets (L := L) (glue_closed _ _) (glue_convex _ _) (one.mono fun ω h1 => ?_))
  have lv : ∀ k, (Lᵀ *ᵥ ω.2.1) k = -b * side1 i k := fun k => by
    rw [hL]
    simp [mulVec, dotProduct, h1]
  have val : ∀ k, (M *ᵥ (root 1 *ᵥ ω.1) + Lᵀ *ᵥ ω.2.1 + M *ᵥ r (seen 1 ω)) k = side1 i k * (ω.1 () - b + r ω ()) := fun k => by
    rw [Pi.add_apply, Pi.add_apply, lv, root_one', one_mulVec, se, hM]
    simp [mulVec, dotProduct]; ring
  have big : t ≤ side1 i ω.2.2 * (ω.1 () - b + r ω ()) := by
    change t ≤ side1 i ω.2.2 * (ω.1 () - b + side1 i ω.2.2 * max 0 (t - side1 i ω.2.2 * (ω.1 () - b)))
    have : side1 i ω.2.2 * (ω.1 () - b + side1 i ω.2.2 * max 0 (t - side1 i ω.2.2 * (ω.1 () - b))) = side1 i ω.2.2 * (ω.1 () - b) + max 0 (t - side1 i ω.2.2 * (ω.1 () - b)) := by
      rw [mul_add, ← mul_assoc, side_sq, one_mul]
    rw [this]
    linarith [le_max_right 0 (t - side1 i ω.2.2 * (ω.1 () - b))]
  intro k
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · have hk : side1 i k = side1 i ω.2.2 := hk
    rw [val, val, hk]
  · have hk : ¬side1 i k = side1 i ω.2.2 := hk
    have : side1 i k = -side1 i ω.2.2 := by
      rcases side_or i k with h | h <;> rcases side_or i ω.2.2 with h' | h' <;> rw [h, h'] at hk ⊢ <;> simp_all
    rw [val, val, this]
    linarith

theorem split_at_shift (hρ : Model ρ o) {i₀ : η} (ho : o = some i₀) (i : κ) (b : ℝ) :
    splitThr ρ (Setoid.ker (side1 i)) ≤ ρ.real {b | b.2 = i} * tailSq (-b) + (1 - ρ.real {b | b.2 = i}) * tailSq b := by
  refine splitThr_le (fun μ hμ => splits_shift hρ ho i b hμ) (add_nonneg (mul_nonneg measureReal_nonneg (tail_nonneg _)) (mul_nonneg ?_ (tail_nonneg _)))
  linarith [measureReal_le_one (μ := ρ) (s := {b | b.2 = i})]

/-- The two displacements at margin one leave at least `u² + 1`. -/
theorem two_sides (u : ℝ) : u ^ 2 + 1 ≤ max (1 - u) 0 ^ 2 + max (1 + u) 0 ^ 2 := by
  rcases le_total (1 - u) 0 with h1 | h1
  · rw [max_eq_right h1, max_eq_left (by linarith)]; nlinarith
  · rcases le_total (1 + u) 0 with h2 | h2
    · rw [max_eq_left h1, max_eq_right h2]; nlinarith
    · rw [max_eq_left h1, max_eq_left h2]; nlinarith [sq_nonneg u]

theorem all_nonempty (hρ : Model ρ o) (hκ : 2 ≤ Fintype.card κ) : {δ | 0 < δ ∧ ∃ A L, Flat A ∧ Flat L ∧ Passes ρ δ (even κ 1) A L}.Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have z : allThr ρ = 0 := by unfold allThr; rw [h, Real.sInf_empty]
  obtain ⟨i, j, hij, e⟩ := (weakThr_min hρ hκ).2
  have h1 := weakThr_pos hρ hκ
  have h2 := (allThr_max hρ hκ).1 i j hij
  linarith

/-- **Full separation needs a ratio of at least the size of the second largest class** when the marks are constant. -/
theorem full_late {x₀ : η → ℝ} (hx : ∀ᵐ b ∂ρ, b.1 = x₀) (hne : {δ | 0 < δ ∧ ∃ A L, Flat A ∧ Flat L ∧ Passes ρ δ (even κ 1) A L}.Nonempty) {i j : κ} (hij : i ≠ j) {p : ℝ} (p0 : 0 < p)
    (hi : p ≤ ρ.real {b | b.2 = i}) (hj : p ≤ ρ.real {b | b.2 = j}) : p ≤ allThr ρ := by
  refine le_csInf hne ?_
  rintro δ ⟨δ0, A, L, -, -, r, ⟨mr, f⟩, keep⟩
  have psd := f.psd
  obtain ⟨w, hw⟩ : ∃ w : κ → ℝ, w = Pi.single i 1 - Pi.single j 1 := ⟨_, rfl⟩
  have wy : ∀ y : κ → ℝ, w ⬝ᵥ y = y i - y j := fun y => by rw [hw, sub_dotProduct, single_one_dotProduct, single_one_dotProduct]
  obtain ⟨v, hv⟩ : ∃ v, v = root A *ᵥ w := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = w ⬝ᵥ Lᵀ *ᵥ x₀ := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = w ⬝ᵥ A *ᵥ w := ⟨_, rfl⟩
  have vz : ∀ z : κ → ℝ, w ⬝ᵥ root A *ᵥ z = v ⬝ᵥ z := fun z => by rw [hv, root_dot]
  have vv : v ⬝ᵥ v = τ := by rw [hv, hτ]; exact root_len psd w
  let u : (κ → ℝ) → ℝ := fun z => v ⬝ᵥ z + s
  have cu : Continuous u := by unfold u dotProduct; fun_prop
  have u2 : MemLp u 2 (gv κ) := (dot_memLp gv_two v).add (memLp_const s)
  have um : ∫ z, (u z ^ 2 + 1) ∂(gv κ) = τ + s ^ 2 + 1 := by
    have q := gv_dot_sq v
    simp only [dotProduct_comm _ v] at q
    have m := gv_mean v
    have i1 : Integrable (fun z : κ → ℝ => v ⬝ᵥ z) (gv κ) := (dot_memLp gv_two v).integrable (by norm_num)
    have e : ∀ z : κ → ℝ, u z ^ 2 + 1 = (v ⬝ᵥ z) ^ 2 + (2 * s) * (v ⬝ᵥ z) + (s ^ 2 + 1) := fun z => by change (v ⬝ᵥ z + s) ^ 2 + 1 = _; ring
    simp only [e]
    have i2 : Integrable (fun z : κ → ℝ => (v ⬝ᵥ z) ^ 2 + (2 * s) * (v ⬝ᵥ z)) (gv κ) := q.1.add (i1.const_mul _)
    rw [integral_add i2 (integrable_const _), integral_add q.1 (i1.const_mul _), integral_const_mul, q.2, vv, m, integral_const, probReal_univ, one_smul]
    ring
  let a : (κ → ℝ) → ℝ := fun z => max (1 - u z) 0 ^ 2
  let c : (κ → ℝ) → ℝ := fun z => max (1 + u z) 0 ^ 2
  have ia : Integrable a (gv κ) := by
    refine ((memLp_const (1 : ℝ)).sub u2).integrable_sq.mono' (by fun_prop : Continuous a).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs ((_ : (κ → ℝ) → ℝ) z)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) 2
  have ic : Integrable c (gv κ) := by
    refine ((memLp_const (1 : ℝ)).add u2).integrable_sq.mono' (by fun_prop : Continuous c).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs ((_ : (κ → ℝ) → ℝ) z)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) 2
  have ac : τ + s ^ 2 + 1 ≤ ∫ z, a z ∂(gv κ) + ∫ z, c z ∂(gv κ) := by
    rw [← um, ← integral_add ia ic]
    exact integral_mono (u2.integrable_sq.add (integrable_const _)) (ia.add ic) fun z => two_sides (u z)
  let I : κ → Row η κ → ℝ := fun l => {b : Row η κ | b.2 = l}.indicator fun _ => 1
  have ml : ∀ l : κ, MeasurableSet {b : Row η κ | b.2 = l} := fun l => measurable_snd (measurableSet_singleton l)
  have iI : ∀ l, Integrable (I l) ρ := fun l => (integrable_const _).indicator (ml l)
  have eI : ∀ l, ∫ b, I l b ∂ρ = ρ.real {b | b.2 = l} := fun l => by rw [integral_indicator_const _ (ml l), smul_eq_mul, mul_one]
  have total : ∫ ω : (κ → ℝ) × Row η κ, (a ω.1 * I i ω.2 + c ω.1 * I j ω.2) ∂(base κ ρ) = (∫ z, a z ∂(gv κ)) * ρ.real {b | b.2 = i} + (∫ z, c z ∂(gv κ)) * ρ.real {b | b.2 = j} := by
    unfold base
    rw [integral_add (ia.mul_prod (iI i)) (ic.mul_prod (iI j)), integral_prod_mul, integral_prod_mul, eI, eI]
  have one : ∀ᵐ ω ∂(base κ ρ), ω.2.1 = x₀ := (measurePreserving_snd (μ := gv κ) (ν := ρ)).quasiMeasurePreserving.ae hx
  have low : ∀ᵐ ω ∂(base κ ρ), a ω.1 * I i ω.2 + c ω.1 * I j ω.2 ≤ (w ⬝ᵥ r (seen A ω)) ^ 2 := by
    filter_upwards [one, keep] with ω h1 h2
    have sc : w ⬝ᵥ (root A *ᵥ ω.1 + Lᵀ *ᵥ ω.2.1 + r (seen A ω)) = u ω.1 + w ⬝ᵥ r (seen A ω) := by
      rw [dotProduct_add, dotProduct_add, vz, h1, ← hs]
    obtain ⟨g, hg⟩ : ∃ g, g = w ⬝ᵥ r (seen A ω) := ⟨_, rfl⟩
    rw [← hg] at sc ⊢
    have sq : ∀ {x y : ℝ}, x ≤ |y| → max x 0 ^ 2 ≤ y ^ 2 := fun {x y} h => by
      rw [← sq_abs y]; exact pow_le_pow_left₀ (le_max_right _ _) (max_le h (abs_nonneg _)) 2
    by_cases li : ω.2.2 = i
    · have k : 1 ≤ w ⬝ᵥ (root A *ᵥ ω.1 + Lᵀ *ᵥ ω.2.1 + r (seen A ω)) := by
        have := h2 j (by rw [li]; exact hij.symm)
        rw [li] at this
        rw [wy]; exact this
      have z1 : I i ω.2 = 1 := indicator_of_mem (show ω.2 ∈ {b : Row η κ | b.2 = i} from li) _
      have z2 : I j ω.2 = 0 := indicator_of_notMem (show ω.2 ∉ {b : Row η κ | b.2 = j} from fun h => hij (li.symm.trans h)) _
      rw [z1, z2, mul_one, mul_zero, add_zero]
      exact sq ((by linarith : 1 - u ω.1 ≤ g).trans (le_abs_self _))
    · have z1 : I i ω.2 = 0 := indicator_of_notMem (show ω.2 ∉ {b : Row η κ | b.2 = i} from li) _
      by_cases lj : ω.2.2 = j
      · have k : w ⬝ᵥ (root A *ᵥ ω.1 + Lᵀ *ᵥ ω.2.1 + r (seen A ω)) ≤ -1 := by
          have := h2 i (by rw [lj]; exact hij)
          rw [lj] at this
          have this : (1 : ℝ) ≤ _ - _ := this
          rw [wy]; linarith
        have z2 : I j ω.2 = 1 := indicator_of_mem (show ω.2 ∈ {b : Row η κ | b.2 = j} from lj) _
        rw [z1, z2, mul_one, mul_zero, zero_add]
        refine sq ((by linarith : 1 + u ω.1 ≤ -g).trans (neg_le_abs _))
      · have z2 : I j ω.2 = 0 := indicator_of_notMem (show ω.2 ∉ {b : Row η κ | b.2 = j} from lj) _
        rw [z1, z2, mul_zero, mul_zero, add_zero]
        exact sq_nonneg _
  have il : Integrable (fun ω : (κ → ℝ) × Row η κ => a ω.1 * I i ω.2 + c ω.1 * I j ω.2) (base κ ρ) := (ia.mul_prod (iI i)).add (ic.mul_prod (iI j))
  have ir : Integrable (fun ω => (w ⬝ᵥ r (seen A ω)) ^ 2) (base κ ρ) := by
    have := (dot_memLp f.sq w).integrable_sq
    simpa only [dotProduct_comm] using this
  have b1 := integral_mono_ae il ir low
  rw [total] at b1
  have b2 := f.budget w
  rw [← hτ] at b2
  have a0 : 0 ≤ ∫ z, a z ∂(gv κ) := integral_nonneg fun _ => sq_nonneg _
  have c0 : 0 ≤ ∫ z, c z ∂(gv κ) := integral_nonneg fun _ => sq_nonneg _
  have τ0 : 0 ≤ τ := by rw [← vv]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have b3 := mul_le_mul_of_nonneg_left hi a0
  have b4 := mul_le_mul_of_nonneg_left hj c0
  have b5 := mul_le_mul_of_nonneg_left ac p0.le
  by_contra hlt
  push Not at hlt
  have b6 := mul_le_mul_of_nonneg_right hlt.le τ0
  nlinarith [mul_nonneg p0.le (sq_nonneg s)]

/-! The law with given label probabilities and a constant one as the only mark -/

/-- Labels with probabilities `p`. -/
def labelLaw (p : κ → ℝ) : Measure κ := Measure.count.withDensity fun i => ENNReal.ofReal (p i)

theorem labelLaw_single (p : κ → ℝ) (i : κ) : labelLaw p {i} = ENNReal.ofReal (p i) := by
  unfold labelLaw
  rw [withDensity_apply _ (measurableSet_singleton i), Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, Measure.count_singleton, one_smul]

theorem labelLaw_prob {p : κ → ℝ} (p0 : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i = 1) : IsProbabilityMeasure (labelLaw p) := by
  refine ⟨?_⟩
  unfold labelLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun i _ => p0 i, p1, ENNReal.ofReal_one]

/-- A row whose label is independent of the features, with an intercept as the only mark. -/
def oneMark (p : κ → ℝ) : Measure (Row Unit κ) := (labelLaw p).map fun l => (1, l)

theorem oneMark_apply (p : κ → ℝ) {E : Set (Row Unit κ)} (mE : MeasurableSet E) : oneMark p E = labelLaw p {l | ((1 : Unit → ℝ), l) ∈ E} := Measure.map_apply (measurable_const.prodMk measurable_id) mE

theorem oneMark_prob {p : κ → ℝ} (p0 : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i = 1) : IsProbabilityMeasure (oneMark p) := by
  have := labelLaw_prob p0 p1
  exact Measure.isProbabilityMeasure_map (measurable_const.prodMk measurable_id).aemeasurable

theorem oneMark_ae (p : κ → ℝ) : ∀ᵐ b ∂(oneMark p), b.1 = 1 :=
  (ae_map_iff (measurable_const.prodMk measurable_id).aemeasurable (measurableSet_eq_fun measurable_fst measurable_const)).2 (Eventually.of_forall fun _ => rfl)

theorem oneMark_label {p : κ → ℝ} (p0 : ∀ i, 0 ≤ p i) (i : κ) : (oneMark p).real {b | b.2 = i} = p i := by
  have mE : MeasurableSet {b : Row Unit κ | b.2 = i} := measurable_snd (measurableSet_singleton i)
  rw [measureReal_def, oneMark_apply p mE]
  have : {l : κ | ((1 : Unit → ℝ), l) ∈ {b : Row Unit κ | b.2 = i}} = {i} := rfl
  rw [this, labelLaw_single, ENNReal.toReal_ofReal (p0 i)]

theorem oneMark_model {p : κ → ℝ} (p0 : ∀ i, 0 < p i) (p1 : ∑ i, p i = 1) : Model (oneMark p) (some ()) := by
  have pr := oneMark_prob (fun i => (p0 i).le) p1
  have ae := oneMark_ae p
  refine ⟨(memLp_const (1 : Unit → ℝ)).ae_eq (ae.mono fun b hb => hb.symm), fun v hv => ?_, fun j S hS h => ?_, Or.inl ⟨1, ae.mono fun b hb => ?_⟩, fun i _ => ae.mono fun b hb => by rw [hb]; rfl⟩
  · have v0 : v () ≠ 0 := fun h => hv (funext fun _ => h)
    have e : ∫ b, (v ⬝ᵥ b.1) ^ 2 ∂(oneMark p) = v () ^ 2 := by
      rw [integral_congr_ae (ae.mono fun b hb => show (v ⬝ᵥ b.1) ^ 2 = v () ^ 2 by rw [hb]; simp [dotProduct]), integral_const, probReal_univ, one_smul]
    rw [e]; positivity
  · by_cases h1 : (1 : Unit → ℝ) ∈ S
    · have mE : MeasurableSet {b : Row Unit κ | b.1 ∈ S ∧ b.2 = j} := (measurable_fst hS).inter (measurable_snd (measurableSet_singleton j))
      rw [oneMark_apply p mE] at h
      have : {l : κ | ((1 : Unit → ℝ), l) ∈ {b : Row Unit κ | b.1 ∈ S ∧ b.2 = j}} = {j} := Set.ext fun l => ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩
      have h : labelLaw p {j} = 0 := this ▸ h
      rw [labelLaw_single] at h
      exact absurd (ENNReal.ofReal_eq_zero.1 h) (not_le.2 (p0 j))
    · exact measure_mono_null (fun b (hb : b.1 ∈ S) (hc : b.1 = 1) => h1 (by rw [← hc]; exact hb)) ae
  · rw [hb]; simp [dotProduct]

/-! The rare class -/

/-- The probabilities `ε, (1 - ε)/2, (1 - ε)/2`. -/
def rare (ε : ℝ) : Fin 3 → ℝ := ![ε, (1 - ε) / 2, (1 - ε) / 2]

theorem rare_sum (ε : ℝ) : ∑ i, rare ε i = 1 := by rw [Fin.sum_univ_three]; simp only [rare, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

theorem rare_pos (h0 : 0 < ε) (h1 : ε < 1) (i : Fin 3) : 0 < rare ε i := by
  have : 0 < (1 - ε) / 2 := by linarith
  fin_cases i
  · exact h0
  · exact this
  · exact this

/-- **A rare third class.** The rare class splits off at or before `(1 - ε) E (Z - b)₊² + ε E (Z + b)₊²` for every `b`, and full separation needs a ratio of at
least `(1 - ε) / 2`. -/
theorem rare_class (h0 : 0 < ε) (h1 : ε < 1) :
    (∀ b : ℝ, splitThr (oneMark (rare ε)) (Setoid.ker (side1 0)) ≤ (1 - ε) * tailSq b + ε * tailSq (-b)) ∧
      weakThr (oneMark (rare ε)) ≤ splitThr (oneMark (rare ε)) (Setoid.ker (side1 0)) ∧ (1 - ε) / 2 ≤ allThr (oneMark (rare ε)) := by
  have p0 := rare_pos h0 h1
  have pr := oneMark_prob (fun i => (p0 i).le) (rare_sum ε)
  have hρ := oneMark_model p0 (rare_sum ε)
  have hκ : 2 ≤ Fintype.card (Fin 3) := by simp
  refine ⟨fun b => ?_, ?_, ?_⟩
  · have := split_at_shift hρ rfl 0 b
    rw [oneMark_label (fun i => (p0 i).le) 0] at this
    have this : _ ≤ ε * tailSq (-b) + (1 - ε) * tailSq b := this
    linarith
  · refine ((weakThr_min hρ hκ).1 0 1 (by decide)).trans (pairThr_le hρ fun hc => ?_)
    have hc : side1 (0 : Fin 3) 0 = side1 0 1 := hc
    unfold side1 at hc
    rw [if_pos rfl, if_neg (by decide)] at hc
    norm_num at hc
  · refine full_late (oneMark_ae _) (all_nonempty hρ hκ) (show (1 : Fin 3) ≠ 2 by decide) (by linarith) ?_ ?_
    · rw [oneMark_label fun i => (p0 i).le]; exact le_rfl
    · rw [oneMark_label fun i => (p0 i).le]; exact le_rfl

/-- `E (Z - b)₊²` is small for large `b`. -/
theorem tail_far : Tendsto tailSq atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := gaussianReal 0 1) (l := atTop) (F := fun (b : ℝ) (z : ℝ) => max (z - b) 0 ^ 2) (f := fun _ => (0 : ℝ)) (fun z => max (z - 0) 0 ^ 2)
    (Eventually.of_forall fun b => (tail_int b).aestronglyMeasurable) ((eventually_ge_atTop 0).mono fun b hb => Eventually.of_forall fun z => ?_) (tail_int 0) (Eventually.of_forall fun z => ?_)
  · rw [integral_zero] at h; exact h
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) 2
  · refine tendsto_const_nhds.congr' ((eventually_ge_atTop z).mono fun b hb => ?_)
    change 0 = max (z - b) 0 ^ 2
    rw [max_eq_right (by linarith), zero_pow two_ne_zero]

/-- **The first split of a rare class is at a vanishing ratio** as `ε` decreases to zero. -/
theorem rare_early : Tendsto (fun ε => splitThr (oneMark (rare ε)) (Setoid.ker (side1 0))) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (fun ε => weakThr (oneMark (rare ε))) (𝓝[>] 0) (𝓝 0) := by
  have win : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1 := (eventually_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds one_pos))
  have key : ∀ e : ℝ, 0 < e → ∀ᶠ ε : ℝ in 𝓝[>] 0, splitThr (oneMark (rare ε)) (Setoid.ker (side1 0)) < e := fun e e0 => by
    obtain ⟨b, hb⟩ := (tail_far.eventually_lt_const e0).exists
    have c : Tendsto (fun ε : ℝ => (1 - ε) * tailSq b + ε * tailSq (-b)) (𝓝[>] 0) (𝓝 ((1 - 0) * tailSq b + 0 * tailSq (-b))) :=
      ((by fun_prop : Continuous fun ε : ℝ => (1 - ε) * tailSq b + ε * tailSq (-b)).tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [win, c.eventually_lt_const (show (1 - 0) * tailSq b + 0 * tailSq (-b) < e by linarith)] with ε h1 h2
    exact ((rare_class h1.1 h1.2).1 b).trans_lt h2
  have one : Tendsto (fun ε => splitThr (oneMark (rare ε)) (Setoid.ker (side1 0))) (𝓝[>] 0) (𝓝 0) :=
    tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun ε => ha.trans_le (by unfold splitThr allThr; exact Real.sInf_nonneg fun _ h => h.1.le), fun a ha => key a ha⟩
  refine ⟨one, squeeze_zero' ?_ (win.mono fun ε h => (rare_class h.1 h.2).2.1) one⟩
  exact Eventually.of_forall fun ε => Real.sInf_nonneg fun _ h => h.1.le

/-- **For a rare class the two transitions differ**: the first tends to zero and the last stays above any number below one half. -/
theorem rare_apart {c : ℝ} (hc : c < 1 / 2) : ∀ᶠ ε : ℝ in 𝓝[>] 0, weakThr (oneMark (rare ε)) < allThr (oneMark (rare ε)) ∧ c < allThr (oneMark (rare ε)) := by
  have win : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1 := (eventually_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds one_pos))
  have t : Tendsto (fun ε : ℝ => (1 - ε) / 2) (𝓝[>] 0) (𝓝 ((1 - 0) / 2)) := ((by fun_prop : Continuous fun ε : ℝ => (1 - ε) / 2).tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [win, t.eventually_const_lt (show max c (1 / 4) < (1 - 0) / 2 by rw [sub_zero]; exact max_lt hc (by norm_num)), rare_early.2.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)] with ε h1 h2 h3
  have h4 := (rare_class h1.1 h1.2).2.2
  exact ⟨h3.trans ((le_max_right c (1 / 4)).trans_lt (h2.trans_le h4)), (le_max_left c (1 / 4)).trans_lt (h2.trans_le h4)⟩

end MNL
