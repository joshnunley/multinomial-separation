import Retraction

/-! **Brouwer's fixed point theorem** for compact convex sets in Euclidean space. -/

open MeasureTheory Set Metric Real
open scoped Topology NNReal RealInnerProductSpace

noncomputable section
namespace Ball

variable {ι : Type*} [Fintype ι]

local notation "V" => EuclideanSpace ℝ ι

/-- A smooth map of the ball into itself has a fixed point. -/
theorem smooth_fixed {f : V → V} (hf : ContDiff ℝ 1 f) (hB : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1) :
    ∃ x, ‖x‖ ≤ 1 ∧ f x = x := by
  by_contra hno
  push Not at hno
  let v : V → V := fun x => x - f x
  let q : V → ℝ := fun x => ⟪x, v x⟫ ^ 2 + ‖v x‖ ^ 2 * (1 - ‖x‖ ^ 2)
  have cv : ContDiff ℝ 1 v := contDiff_id.sub hf
  have cn : ContDiff ℝ 1 fun x => ‖v x‖ ^ 2 := cv.norm_sq ℝ
  have cq : ContDiff ℝ 1 q := ((contDiff_id.inner ℝ cv).pow 2).add (cn.mul (contDiff_const.sub (contDiff_id.norm_sq ℝ)))
  let U : Set V := {x | 0 < ‖v x‖ ^ 2} ∩ {x | 0 < q x}
  have hU : IsOpen U := (isOpen_lt continuous_const cn.continuous).inter (isOpen_lt continuous_const cq.continuous)
  have v0 : ∀ x, ‖x‖ ≤ 1 → 0 < ‖v x‖ ^ 2 := fun x hx => by
    have : v x ≠ 0 := sub_ne_zero.2 fun e => hno x hx e.symm
    have := norm_pos_iff.2 this
    positivity
  have edge : ∀ x, ‖x‖ = 1 → 0 < ⟪x, v x⟫ := fun x hx => by
    have h1 : ⟪x, v x⟫ = 1 - ⟪x, f x⟫ := by
      simp only [v]; rw [inner_sub_right, real_inner_self_eq_norm_sq, hx]; norm_num
    have h2 : ⟪x, f x⟫ < 1 := by
      have h3 := norm_sub_sq_real x (f x)
      have h4 := v0 x hx.le
      have h5 := hB x hx.le
      simp only [v] at h4
      rw [h3, hx] at h4
      nlinarith [norm_nonneg (f x)]
    linarith
  have q0 : ∀ x, ‖x‖ ≤ 1 → 0 < q x := fun x hx => by
    rcases hx.lt_or_eq with h | h
    · have : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      have := v0 x hx
      positivity
    · have := edge x h
      have h2 : 1 - ‖x‖ ^ 2 = 0 := by rw [h]; norm_num
      simp only [q, h2]
      positivity
  let a : V → ℝ := fun x => (√(q x) - ⟪x, v x⟫) / ‖v x‖ ^ 2
  let r : V → V := fun x => x + a x • v x
  refine no_retraction (r := r) hU (fun x hx => ?_) ?_ (fun x hx => ?_) fun x hx => ?_
  · have hx : ‖x‖ ≤ 1 := by simpa using hx
    exact ⟨v0 x hx, q0 x hx⟩
  · have h1 : ContDiffOn ℝ 1 (fun x => √(q x)) U := cq.contDiffOn.sqrt fun x hx => (ne_of_gt hx.2)
    have h2 : ContDiffOn ℝ 1 a U := (h1.sub (contDiff_id.inner ℝ cv).contDiffOn).div cn.contDiffOn fun x hx => (ne_of_gt hx.1)
    exact contDiffOn_id.add (h2.smul cv.contDiffOn)
  · have hx : ‖x‖ ≤ 1 := by simpa using hx
    have h1 : ‖r x‖ ^ 2 = 1 := by
      have e : ‖r x‖ ^ 2 = ‖x‖ ^ 2 + 2 * (a x * ⟪x, v x⟫) + a x ^ 2 * ‖v x‖ ^ 2 := by
        simp only [r]
        rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have p := v0 x hx
      have ea : a x * ‖v x‖ ^ 2 = √(q x) - ⟪x, v x⟫ := div_mul_cancel₀ _ p.ne'
      have s := sq_sqrt (q0 x hx).le
      have h2 : ‖v x‖ ^ 2 * (‖x‖ ^ 2 + 2 * (a x * ⟪x, v x⟫) + a x ^ 2 * ‖v x‖ ^ 2) = ‖v x‖ ^ 2 * 1 := by
        have : ‖v x‖ ^ 2 * (‖x‖ ^ 2 + 2 * (a x * ⟪x, v x⟫) + a x ^ 2 * ‖v x‖ ^ 2) =
          ‖v x‖ ^ 2 * ‖x‖ ^ 2 + 2 * (a x * ‖v x‖ ^ 2) * ⟪x, v x⟫ + (a x * ‖v x‖ ^ 2) ^ 2 := by ring
        rw [this, ea]
        have hq : q x = ⟪x, v x⟫ ^ 2 + ‖v x‖ ^ 2 * (1 - ‖x‖ ^ 2) := rfl
        nlinarith
      rw [e]
      exact mul_left_cancel₀ p.ne' h2
    nlinarith [norm_nonneg (r x)]
  · have h1 : √(q x) = ⟪x, v x⟫ := by
      have : q x = ⟪x, v x⟫ ^ 2 := by simp only [q]; rw [hx]; ring
      rw [this, sqrt_sq (edge x hx).le]
    have : a x = 0 := by simp only [a]; rw [h1, sub_self, zero_div]
    simp only [r, this, zero_smul, add_zero]

/-- A continuous map of the unit ball into itself has a fixed point. -/
theorem ball_fixed {f : V → V} (hf : Continuous f) (hB : ∀ x, ‖f x‖ ≤ 1) : ∃ x, ‖x‖ ≤ 1 ∧ f x = x := by
  by_contra hno
  push Not at hno
  obtain ⟨z, hz, hmin⟩ := (isCompact_closedBall (0 : V) 1).exists_isMinOn ⟨0, by simp⟩
    (continuous_norm.comp (hf.sub continuous_id)).continuousOn
  have hz : ‖z‖ ≤ 1 := by simpa using hz
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = ‖f z - z‖ / 3 := ⟨_, rfl⟩
  have ε0 : 0 < ε := by
    have := norm_pos_iff.2 (sub_ne_zero.2 (hno z hz))
    rw [hε]; positivity
  have low : ∀ x, ‖x‖ ≤ 1 → 3 * ε ≤ ‖f x - x‖ := fun x hx => by
    have h : ‖f z - z‖ ≤ ‖f x - x‖ := hmin (show x ∈ closedBall (0 : V) 1 by simpa using hx)
    rw [hε]; linarith
  obtain ⟨g, g1, g2, -⟩ := hf.exists_contDiff_approx 1 (ε := fun _ => ε) continuous_const fun _ => ε0
  have near : ∀ x, ‖g x - f x‖ ≤ ε := fun x => by
    have := g2 x
    rw [dist_eq_norm] at this
    exact this.le
  have big : ∀ x, ‖g x‖ ≤ 1 + ε := fun x => by
    have h1 := norm_add_le (g x - f x) (f x)
    rw [sub_add_cancel] at h1
    linarith [near x, hB x]
  have e0 : 0 < 1 + ε := by linarith
  have g3 : ContDiff ℝ 1 g := by exact_mod_cast g1
  obtain ⟨x, hx, e⟩ := smooth_fixed (f := fun x => (1 + ε)⁻¹ • g x) (g3.const_smul _) fun x _ => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ e0, mul_one]
    exact big x
  have h1 : g x = (1 + ε) • x := by
    have e : (1 + ε)⁻¹ • g x = x := e
    conv_rhs => rw [← e]
    rw [smul_smul, mul_inv_cancel₀ e0.ne', one_smul]
  have h2 : ‖g x - x‖ ≤ ε := by
    rw [h1, add_smul, one_smul, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ε0.le]
    nlinarith
  have h3 : ‖f x - x‖ ≤ ‖g x - x‖ + ‖g x - f x‖ := by
    have : f x - x = (g x - x) - (g x - f x) := by abel
    rw [this]; exact norm_sub_le _ _
  linarith [low x hx, near x]

/-- **Brouwer's fixed point theorem.** -/
theorem brouwer {K : Set V} (kK : IsCompact K) (cK : Convex ℝ K) (nK : K.Nonempty) {f : V → V}
    (hf : ContinuousOn f K) (hK : MapsTo f K K) : ∃ x ∈ K, f x = x := by
  -- the nearest point projection
  have ex : ∀ u : V, ∃ p ∈ K, ∀ w ∈ K, ⟪u - p, w - p⟫ ≤ 0 := fun u => by
    obtain ⟨p, hp, h⟩ := exists_norm_eq_iInf_of_complete_convex nK kK.isComplete cK u
    exact ⟨p, hp, (norm_eq_iInf_iff_real_inner_le_zero cK hp).1 h⟩
  choose P PK hP using ex
  have lip : LipschitzWith 1 P := LipschitzWith.of_dist_le_mul fun u w => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have h1 := hP u _ (PK w)
    have h2 := hP w _ (PK u)
    have h3 : ‖P u - P w‖ ^ 2 ≤ ⟪u - w, P u - P w⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right] at h1 h2 ⊢
      linarith
    have h4 := (le_abs_self _).trans (abs_real_inner_le_norm (u - w) (P u - P w))
    by_contra hlt
    nlinarith [norm_nonneg (u - w), norm_nonneg (P u - P w)]
  have Pid : ∀ u ∈ K, P u = u := fun u hu => by
    have h := hP u u hu
    rw [real_inner_self_eq_norm_sq] at h
    have : ‖u - P u‖ = 0 := by nlinarith [norm_nonneg (u - P u)]
    exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm
  obtain ⟨R, hR⟩ := kK.isBounded.exists_norm_le
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = |R| + 1 := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; positivity
  have c1 : Continuous fun x : V => P (S • x) := lip.continuous.comp (by fun_prop)
  have cF : Continuous fun x : V => S⁻¹ • f (P (S • x)) :=
    Continuous.const_smul (g := fun x : V => f (P (S • x))) (hf.comp_continuous c1 fun x => PK _) S⁻¹
  obtain ⟨x, -, e⟩ := ball_fixed cF fun x => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ S0, mul_one]
    exact (hR _ (hK (PK _))).trans ((le_abs_self R).trans (by linarith))
  have h1 : f (P (S • x)) = S • x := by
    conv_rhs => rw [← e]
    rw [smul_smul, mul_inv_cancel₀ S0.ne', one_smul]
  have h2 : S • x ∈ K := h1 ▸ hK (PK _)
  refine ⟨S • x, h2, ?_⟩
  rw [Pid _ h2] at h1
  exact h1

end Ball
