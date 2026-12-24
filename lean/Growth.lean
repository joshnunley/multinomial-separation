import Crowd

/-! **The null curve for many classes** is asymptotic to `2 log k / k`. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

/-- The level `√(2 log k)` for `k = n + 2` classes. -/
def height (n : ℕ) : ℝ := √(2 * Real.log (n + 2))

theorem height_sq (n : ℕ) : height n ^ 2 = 2 * Real.log (n + 2) := Real.sq_sqrt (by
  have : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  linarith)

theorem height_exp (n : ℕ) : Real.exp (height n ^ 2 / 2) = n + 2 := by
  rw [height_sq, mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log (by positivity)]

theorem height_top : Tendsto height atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact Real.tendsto_sqrt_atTop.comp ((Real.tendsto_log_atTop.comp h1).const_mul_atTop two_pos)

theorem height_inv : Tendsto (fun n => (height n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp height_top

/-- The expected number of rivals above `(1 - ε/2) √(2 log k)` grows without bound. -/
theorem rivals_top {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε < 1) : Tendsto (fun n : ℕ => (gaussianReal 0 1).real (Ici ((1 - ε / 2) * height n)) * ((n : ℝ) + 1)) atTop atTop := by
  have t1 : Tendsto (fun n => ε / 2 * height n + -1) atTop atTop := tendsto_atTop_add_const_right _ _ (height_top.const_mul_atTop (by linarith))
  have t2 : Tendsto (fun n => (2 - ε / 2) * height n + 1) atTop atTop := tendsto_atTop_add_const_right _ _ (height_top.const_mul_atTop (by linarith))
  have t3 := (Real.tendsto_exp_atTop.comp ((t1.atTop_mul_atTop₀ t2).const_mul_atTop (show (0 : ℝ) < 1 / 2 by norm_num))).const_mul_atTop (show 0 < (√(2 * Real.pi))⁻¹ / 2 by positivity)
  refine tendsto_atTop_mono' _ ((height_top.eventually_ge_atTop 0).mono fun n hn => ?_) t3
  have g := tail_ge (a := (1 - ε / 2) * height n) (mul_nonneg (by linarith) hn)
  have k1 : Real.exp (height n ^ 2 / 2) / 2 ≤ (n : ℝ) + 1 := by rw [height_exp]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  have e : Real.exp (1 / 2 * ((ε / 2 * height n + -1) * ((2 - ε / 2) * height n + 1))) = Real.exp (-(((1 - ε / 2) * height n + 1) ^ 2 / 2)) * Real.exp (height n ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  change (√(2 * Real.pi))⁻¹ / 2 * Real.exp (1 / 2 * ((ε / 2 * height n + -1) * ((2 - ε / 2) * height n + 1))) ≤ _
  rw [e]
  calc _ = (√(2 * Real.pi))⁻¹ * Real.exp (-(((1 - ε / 2) * height n + 1) ^ 2 / 2)) * (Real.exp (height n ^ 2 / 2) / 2) := by ring
    _ ≤ _ := mul_le_mul g k1 (by positivity) measureReal_nonneg

/-- The chance of few rivals above that level vanishes. -/
theorem rivals_few {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε < 1) : Tendsto (fun n : ℕ => (1 - (gaussianReal 0 1).real (Ici ((1 - ε / 2) * height n)) / 2) ^ (n + 1)) atTop (𝓝 0) := by
  have t := Real.tendsto_exp_neg_atTop_nhds_zero.comp ((rivals_top ε0 ε1).const_mul_atTop (show (0 : ℝ) < 1 / 2 by norm_num))
  have b : ∀ n : ℕ, 0 ≤ 1 - (gaussianReal 0 1).real (Ici ((1 - ε / 2) * height n)) / 2 := fun n => by
    have := measureReal_le_one (μ := gaussianReal 0 1) (s := Ici ((1 - ε / 2) * height n))
    linarith
  refine squeeze_zero (fun n => pow_nonneg (b n) _) (fun n => ?_) t
  have h := Real.add_one_le_exp (-((gaussianReal 0 1).real (Ici ((1 - ε / 2) * height n)) / 2))
  refine (pow_le_pow_left₀ (b n) (by linarith : _ ≤ Real.exp (-((gaussianReal 0 1).real (Ici ((1 - ε / 2) * height n)) / 2))) (n + 1)).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]
  change _ = Real.exp (-(1 / 2 * ((gaussianReal 0 1).real (Ici ((1 - ε / 2) * height n)) * ((n : ℝ) + 1))))
  congr 1
  push_cast
  ring

/-- The mean squared distance of the noise from `K_l(t)` for `n + 2` classes. -/
def crowdMean (t : ℝ) (n : ℕ) : ℝ := ∫ z, near t 0 (cent (Fin (n + 2)) *ᵥ z) ∂(gv (Fin (n + 2)))

theorem crowd_mean (t : ℝ) : Tendsto (fun n => crowdMean t n / height n ^ 2) atTop (𝓝 1) := by
  have pos : ∀ᶠ n in atTop, 0 < height n := height_top.eventually_gt_atTop 0
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · -- the lower bound
    obtain ⟨ε, ε0, ε1, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ a < (1 - 2 * ε) ^ 2 := by
      have c : Tendsto (fun ε : ℝ => (1 - 2 * ε) ^ 2) (𝓝[>] 0) (𝓝 ((1 - 2 * 0) ^ 2)) := ((by fun_prop : Continuous fun ε : ℝ => (1 - 2 * ε) ^ 2).tendsto 0).mono_left nhdsWithin_le_nhds
      obtain ⟨ε, ⟨h1, h2⟩, h3⟩ := ((c.eventually_const_lt (show a < (1 - 2 * 0) ^ 2 by norm_num; exact ha)).and (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))).and eventually_mem_nhdsWithin |>.exists
      exact ⟨ε, h3, h2, h1⟩
    obtain ⟨R, hR⟩ := exists_nat_ge (4 / ε ^ 2)
    have hR : 4 ≤ ε ^ 2 * R := by rw [div_le_iff₀ (by positivity)] at hR; linarith
    have lim : Tendsto (fun n => ((1 - 2 * ε) + t * (height n)⁻¹) ^ 2 * (1 - 1 / ε ^ 2 * (height n)⁻¹ ^ 2 - 2 ^ R * (1 - (gaussianReal 0 1).real (Ici ((1 - ε / 2) * height n)) / 2) ^ (n + 1))) atTop
        (𝓝 (((1 - 2 * ε) + t * 0) ^ 2 * (1 - 1 / ε ^ 2 * 0 ^ 2 - 2 ^ R * 0))) :=
      ((tendsto_const_nhds.add (height_inv.const_mul t)).pow 2).mul ((tendsto_const_nhds.sub ((height_inv.pow 2).const_mul _)).sub ((rivals_few ε0 (by linarith)).const_mul _))
    have q0 : Tendsto (fun n => (1 - 2 * ε) * height n + t) atTop atTop := tendsto_atTop_add_const_right _ _ (height_top.const_mul_atTop (by linarith))
    have q1 : Tendsto (fun n => 2 * ε * height n) atTop atTop := height_top.const_mul_atTop (by linarith)
    filter_upwards [pos, q0.eventually_ge_atTop 0, q1.eventually_ge_atTop t, lim.eventually_const_lt (show a < _ by simpa using hε)] with n h1 h2 h3 h4
    have low := crowd_lower (κ := Fin (n + 2)) (t := t) 0 h1 ε0 hR h2 (by linarith)
    rw [Fintype.card_fin, show n + 2 - 1 = n + 1 from rfl] at low
    refine h4.trans_le ((le_div_iff₀ (by positivity)).2 (le_trans (le_of_eq ?_) low))
    field_simp
  · -- the upper bound
    have lim : Tendsto (fun n => (1 + t * (height n)⁻¹) ^ 2 + 2 * (height n)⁻¹ ^ 2) atTop (𝓝 ((1 + t * 0) ^ 2 + 2 * 0 ^ 2)) :=
      ((tendsto_const_nhds.add (height_inv.const_mul t)).pow 2).add ((height_inv.pow 2).const_mul _)
    filter_upwards [pos, lim.eventually_lt_const (show _ < a by simpa using ha)] with n h1 h2
    have up := crowd_upper (κ := Fin (n + 2)) 0 t h1.le
    have small : ((Fintype.card (Fin (n + 2)) : ℝ) - 1) * (Real.exp (-(height n ^ 2 / 2)) / 2) ≤ 1 := by
      rw [Real.exp_neg, height_exp, Fintype.card_fin]
      push_cast
      have n0 := Nat.cast_nonneg (α := ℝ) n
      rw [← mul_div_assoc, div_le_one two_pos, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
      linarith
    refine lt_of_le_of_lt ((div_le_iff₀ (by positivity)).2 ?_) h2
    refine (up.trans (by linarith : _ ≤ (height n + t) ^ 2 + 2)).trans (le_of_eq ?_)
    field_simp

/-- **Many classes without signal**: `c(t) ~ 2 log k / k` for every fixed `t`, with `k = n + 2` classes. -/
theorem nullCurve_growth (t : ℝ) : Tendsto (fun n : ℕ => nullCurve (0 : Fin (n + 2)) t / (2 * Real.log (n + 2) / (n + 2))) atTop (𝓝 1) := by
  have r : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  have h := (crowd_mean t).mul r
  rw [add_zero, mul_one] at h
  refine h.congr fun n => ?_
  have n0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have n2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have l0 : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
  unfold nullCurve crowdMean
  rw [height_sq, Fintype.card_fin]
  push_cast
  rw [show (n : ℝ) + 2 - 1 = n + 1 by ring]
  field_simp
  ring

end MNL
