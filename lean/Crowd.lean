import Null
import Rare

/-! **Many classes without signal**: `c(t) ~ 2 log k / k`. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

/-! Two bounds for Gaussian tails -/

/-- `E (Z - a)₊² ≤ exp (- a² / 2) / 2` for `a ≥ 0`. -/
theorem tailSq_le {a : ℝ} (a0 : 0 ≤ a) : tailSq a ≤ Real.exp (-(a ^ 2 / 2)) / 2 := by
  have h0 := half_square (e := 1) (Or.inl rfl)
  have e0 : ∀ z : ℝ, max 0 (1 * z) ^ 2 = max z 0 ^ 2 := fun z => by rw [one_mul, max_comm]
  simp only [e0] at h0
  have i0 : Integrable (fun z : ℝ => max z 0 ^ 2) (gaussianReal 0 1) := by simpa only [sub_zero] using tail_int 0
  -- compare the densities of `Z` and `Z + a`
  have d : tailSq a = ∫ z, gaussianPDFReal 0 1 (z + a) * max z 0 ^ 2 := by
    unfold tailSq
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_add_right_eq_self _ a]
    simp only [add_sub_cancel_right, smul_eq_mul]
  have d0 : ∫ z, gaussianPDFReal 0 1 z * max z 0 ^ 2 = 1 / 2 := by
    rw [← h0, integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul]
  have i1 : Integrable (fun z : ℝ => gaussianPDFReal 0 1 z * max z 0 ^ 2) := by
    by_contra hc
    rw [integral_undef hc] at d0
    norm_num at d0
  have pt : ∀ z : ℝ, gaussianPDFReal 0 1 (z + a) * max z 0 ^ 2 ≤ Real.exp (-(a ^ 2 / 2)) * (gaussianPDFReal 0 1 z * max z 0 ^ 2) := fun z => by
    rcases le_total z 0 with hz | hz
    · rw [max_eq_right hz]; simp
    · rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      unfold gaussianPDFReal
      rw [mul_left_comm, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have := mul_nonneg hz a0
      simp only [sub_zero, NNReal.coe_one, mul_one]
      nlinarith
  rw [d]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun z => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (sq_nonneg _)) (i1.const_mul _) (Eventually.of_forall pt)).trans (le_of_eq ?_)
  rw [integral_const_mul, d0]
  ring

/-- `P (Z ≥ a) ≥ exp (- (a + 1)² / 2) / √(2 π)` for `a ≥ 0`. -/
theorem tail_ge {a : ℝ} (a0 : 0 ≤ a) : (√(2 * Real.pi))⁻¹ * Real.exp (-((a + 1) ^ 2 / 2)) ≤ (gaussianReal 0 1).real (Ici a) := by
  have h1 : (gaussianReal 0 1).real (Icc a (a + 1)) ≤ (gaussianReal 0 1).real (Ici a) := measureReal_mono Icc_subset_Ici_self
  refine le_trans ?_ h1
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal (integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _)]
  have c := setIntegral_ge_of_const_le_real (μ := volume) (s := Icc a (a + 1)) (f := gaussianPDFReal 0 1) (c := (√(2 * Real.pi))⁻¹ * Real.exp (-((a + 1) ^ 2 / 2))) measurableSet_Icc (by simp) (fun x hx => by
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, mul_one, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have := pow_le_pow_left₀ (a0.trans hx.1) hx.2 2
    linarith) (integrable_gaussianPDFReal 0 1).integrableOn
  refine le_trans (le_of_eq ?_) c
  simp [measureReal_def]

variable {κ : Type} [Fintype κ] [DecidableEq κ] [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ] {t α ε : ℝ}

/-- **The upper bound** from the level `α`. -/
theorem crowd_upper (l : κ) (t : ℝ) (α0 : 0 ≤ α) : ∫ z, near t l (cent κ *ᵥ z) ∂(gv κ) ≤ (α + t) ^ 2 + 1 + (Fintype.card κ - 1) * (Real.exp (-(α ^ 2 / 2)) / 2) := by
  have ne : Nonempty κ := ⟨l⟩
  obtain ⟨c1, c2, c3, c4⟩ := gv_coord (ι := κ) l
  have ev : ∀ j : κ, MeasurePreserving (fun z : κ → ℝ => z j) (gv κ) (gaussianReal 0 1) := fun j => measurePreserving_eval (fun _ : κ => gaussianReal 0 1) j
  have tj : ∀ j : κ, Integrable (fun z : κ → ℝ => max (z j - α) 0 ^ 2) (gv κ) ∧ ∫ z : κ → ℝ, max (z j - α) 0 ^ 2 ∂(gv κ) = tailSq α := fun j =>
    ⟨(ev j).integrable_comp_of_integrable (tail_int α), expect (f := fun x : ℝ => max (x - α) 0 ^ 2) (ev j) (tail_int α).aestronglyMeasurable⟩
  have e : ∀ z : κ → ℝ, (α + t - z l) ^ 2 = (α + t) ^ 2 + (-(2 * (α + t)) * z l + z l ^ 2) := fun z => by ring
  have i1 : Integrable (fun z : κ → ℝ => -(2 * (α + t)) * z l + z l ^ 2) (gv κ) := (c1.const_mul _).add c2
  have i2 : Integrable (fun z : κ → ℝ => (α + t - z l) ^ 2) (gv κ) := by simp only [e]; exact (integrable_const _).add i1
  have v2 : ∫ z : κ → ℝ, (α + t - z l) ^ 2 ∂(gv κ) = (α + t) ^ 2 + 1 := by
    simp only [e]
    rw [integral_add (integrable_const _) i1, integral_add (c1.const_mul _) c2, integral_const_mul, c3, c4, integral_const, probReal_univ, one_smul]
    ring
  have i3 : Integrable (fun z : κ → ℝ => ∑ j ∈ Finset.univ.erase l, max (z j - α) 0 ^ 2) (gv κ) := integrable_finsetSum _ fun j _ => (tj j).1
  have m := integral_mono (null_int t l) (i2.add i3) fun z => (near_level t l z).2 ⟨α, rfl⟩
  have v : ∫ z : κ → ℝ, ((α + t - z l) ^ 2 + ∑ j ∈ Finset.univ.erase l, max (z j - α) 0 ^ 2) ∂(gv κ) = (α + t) ^ 2 + 1 + (Fintype.card κ - 1) * tailSq α := by
    rw [integral_add i2 i3, v2, integral_finsetSum _ fun j _ => (tj j).1, Finset.sum_congr rfl fun j _ => (tj j).2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have c0 : (0 : ℝ) ≤ Fintype.card κ - 1 := by
    have : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos (α := κ)
    linarith
  calc _ ≤ _ := m
    _ = _ := v
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (tailSq_le α0) c0]

/-- The weight one half for each rival above the level `h`. -/
def halve (l : κ) (h : ℝ) (j : κ) (y : ℝ) : ℝ := if j = l then 1 else if h ≤ y then 1 / 2 else 1

theorem halve_pos (l : κ) (h : ℝ) (j : κ) (y : ℝ) : 0 < halve l h j y := by unfold halve; split_ifs <;> norm_num

theorem halve_prod (l : κ) (h : ℝ) (z : κ → ℝ) : ∏ j, halve l h j (z j) = (1 / 2) ^ ((Finset.univ.erase l).filter fun j => h ≤ z j).card := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), show halve l h l (z l) = 1 from if_pos rfl, one_mul, Finset.prod_congr rfl fun j hj => show halve l h j (z j) = if h ≤ z j then 1 / 2 else 1 from if_neg (Finset.ne_of_mem_erase hj),
    Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

theorem halve_mean (l : κ) (h : ℝ) : Integrable (fun z : κ → ℝ => ∏ j, halve l h j (z j)) (gv κ) ∧ ∫ z : κ → ℝ, ∏ j, halve l h j (z j) ∂(gv κ) = (1 - (gaussianReal 0 1).real (Ici h) / 2) ^ (Fintype.card κ - 1) := by
  have m : ∀ j, Measurable (halve l h j) := fun j => by
    unfold halve
    by_cases hj : j = l
    · simp only [if_pos hj]; exact measurable_const
    · simp only [if_neg hj]; exact Measurable.ite measurableSet_Ici measurable_const measurable_const
  have le1 : ∀ j y, halve l h j y ≤ 1 := fun j y => by unfold halve; split_ifs <;> norm_num
  constructor
  · refine (integrable_const (1 : ℝ)).mono' (Finset.measurable_prod _ fun j _ => (m j).comp (measurable_pi_apply j)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ => (halve_pos _ _ _ _).le)]
    exact Finset.prod_le_one (fun j _ => (halve_pos _ _ _ _).le) fun j _ => le1 j _
  · have one : ∀ j, j ≠ l → ∫ y, halve l h j y ∂(gaussianReal 0 1) = 1 - (gaussianReal 0 1).real (Ici h) / 2 := fun j hj => by
      have e : ∀ y, halve l h j y = 1 - (Ici h).indicator (fun _ => (1 / 2 : ℝ)) y := fun y => by
        unfold halve
        rw [if_neg hj]
        by_cases hy : h ≤ y
        · rw [if_pos hy, indicator_of_mem (mem_Ici.2 hy)]; norm_num
        · rw [if_neg hy, indicator_of_notMem fun hc => hy (mem_Ici.1 hc), sub_zero]
      simp only [e]
      rw [integral_sub (integrable_const _) ((integrable_const _).indicator measurableSet_Ici), integral_indicator_const _ measurableSet_Ici, integral_const, probReal_univ, one_smul, smul_eq_mul]
      ring
    have self : ∫ y, halve l h l y ∂(gaussianReal 0 1) = 1 := by
      have : ∀ y, halve l h l y = 1 := fun y => if_pos rfl
      simp only [this]
      rw [integral_const, probReal_univ, one_smul]
    refine (integral_fintype_prod_eq_prod (μ := fun _ : κ => gaussianReal 0 1) fun j => halve l h j).trans ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), self, one_mul, Finset.prod_congr rfl fun j hj => one j (Finset.ne_of_mem_erase hj), Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ]

/-- **The lower bound on one sample.** Many rivals above `(1 - ε/2) α` make a low level costly, and a high level is costly for the label itself. -/
theorem crowd_point (l : κ) (z : κ → ℝ) (α0 : 0 < α) (ε0 : 0 < ε) {R : ℕ} (hR : 4 ≤ ε ^ 2 * R) (q0 : 0 ≤ (1 - 2 * ε) * α + t) (q1 : (1 - 2 * ε) * α + t ≤ α) :
    ((1 - 2 * ε) * α + t) ^ 2 * (1 - z l ^ 2 / (ε * α) ^ 2 - 2 ^ R * ∏ j, halve l ((1 - ε / 2) * α) j (z j)) ≤ near t l (cent κ *ᵥ z) := by
  obtain ⟨q, hq⟩ : ∃ q, q = (1 - 2 * ε) * α + t := ⟨_, rfl⟩
  rw [← hq] at q0 q1 ⊢
  have e0 : 0 < (ε * α) ^ 2 := by positivity
  obtain ⟨P, hP⟩ : ∃ P, P = ∏ j, halve l ((1 - ε / 2) * α) j (z j) := ⟨_, rfl⟩
  have P0 : 0 < P := hP ▸ Finset.prod_pos fun j _ => halve_pos _ _ _ _
  have P1 := hP.trans (halve_prod l ((1 - ε / 2) * α) z)
  rw [← hP]
  obtain ⟨S, hS⟩ : ∃ S, S = (Finset.univ.erase l).filter fun j => (1 - ε / 2) * α ≤ z j := ⟨_, rfl⟩
  rw [← hS] at P1
  have n0 := near_nonneg t l (cent κ *ᵥ z)
  have d0 : 0 ≤ z l ^ 2 / (ε * α) ^ 2 := by positivity
  have f0 : (0 : ℝ) < 2 ^ R * P := by positivity
  by_cases h1 : (ε * α) ^ 2 ≤ z l ^ 2
  · have : 1 ≤ z l ^ 2 / (ε * α) ^ 2 := (one_le_div e0).2 h1
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg q) (by linarith)).trans n0
  · by_cases h2 : S.card ≤ R
    · have : 1 ≤ 2 ^ R * P := by
        rw [P1]
        have a1 : (1 / 2 : ℝ) ^ R ≤ (1 / 2) ^ S.card := pow_le_pow_of_le_one (by norm_num) (by norm_num) h2
        have a2 : (2 : ℝ) ^ R * (1 / 2) ^ R = 1 := by rw [← mul_pow]; norm_num
        calc (1 : ℝ) = 2 ^ R * (1 / 2) ^ R := a2.symm
          _ ≤ _ := mul_le_mul_of_nonneg_left a1 (by positivity)
      exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg q) (by linarith)).trans n0
    · push Not at h1 h2
      have zl : |z l| < ε * α := by
        have := Real.sqrt_lt_sqrt (sq_nonneg _) h1
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at this
      have big : q ^ 2 ≤ near t l (cent κ *ᵥ z) := by
        obtain ⟨a, ha⟩ := (near_level t l z).1
        rw [← ha]
        unfold level
        have s0 : 0 ≤ ∑ j ∈ Finset.univ.erase l, max (z j - a) 0 ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        rcases le_total ((1 - ε) * α) a with h | h
        · have : q ≤ a + t - z l := by rw [hq]; linarith [(abs_lt.1 zl).2]
          linarith [pow_le_pow_left₀ q0 this 2]
        · have low : ∑ j ∈ S, (ε * α / 2) ^ 2 ≤ ∑ j ∈ Finset.univ.erase l, max (z j - a) 0 ^ 2 := by
            refine (Finset.sum_le_sum fun j hj => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (hS ▸ Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _)
            have hj : (1 - ε / 2) * α ≤ z j := by rw [hS] at hj; exact (Finset.mem_filter.1 hj).2
            exact pow_le_pow_left₀ (by positivity) ((by linarith : ε * α / 2 ≤ z j - a).trans (le_max_left _ _)) 2
          rw [Finset.sum_const, nsmul_eq_mul] at low
          have c1 : (R : ℝ) ≤ S.card := by exact_mod_cast h2.le
          have c2 : α ^ 2 ≤ S.card * (ε * α / 2) ^ 2 := by
            have := mul_le_mul_of_nonneg_right c1 (sq_nonneg (ε * α / 2))
            have := mul_le_mul_of_nonneg_right hR (sq_nonneg α)
            nlinarith
          linarith [pow_le_pow_left₀ q0 q1 2, sq_nonneg (a + t - z l)]
      refine le_trans ?_ big
      exact mul_le_of_le_one_right (sq_nonneg q) (by linarith)

/-- **The lower bound.** -/
theorem crowd_lower (l : κ) (α0 : 0 < α) (ε0 : 0 < ε) {R : ℕ} (hR : 4 ≤ ε ^ 2 * R) (q0 : 0 ≤ (1 - 2 * ε) * α + t) (q1 : (1 - 2 * ε) * α + t ≤ α) :
    ((1 - 2 * ε) * α + t) ^ 2 * (1 - 1 / (ε * α) ^ 2 - 2 ^ R * (1 - (gaussianReal 0 1).real (Ici ((1 - ε / 2) * α)) / 2) ^ (Fintype.card κ - 1)) ≤ ∫ z, near t l (cent κ *ᵥ z) ∂(gv κ) := by
  obtain ⟨c1, c2, c3, c4⟩ := gv_coord (ι := κ) l
  obtain ⟨h1, h2⟩ := halve_mean l ((1 - ε / 2) * α)
  have i1 : Integrable (fun z : κ → ℝ => 1 - z l ^ 2 / (ε * α) ^ 2) (gv κ) := (integrable_const _).sub (c2.div_const _)
  have i2 : Integrable (fun z : κ → ℝ => 1 - z l ^ 2 / (ε * α) ^ 2 - 2 ^ R * ∏ j, halve l ((1 - ε / 2) * α) j (z j)) (gv κ) := i1.sub (h1.const_mul _)
  have m := integral_mono (i2.const_mul (((1 - 2 * ε) * α + t) ^ 2)) (null_int t l) fun z => crowd_point l z α0 ε0 hR q0 q1
  rw [integral_const_mul, integral_sub i1 (h1.const_mul _), integral_sub (integrable_const _) (c2.div_const _), integral_div, c4, integral_const_mul, h2, integral_const, probReal_univ, one_smul] at m
  exact m

end MNL
