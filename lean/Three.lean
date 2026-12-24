import Null

/-! **Three classes without signal**: `c(0) = 5 / 12`. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

/-- A nonzero linear function of a standard normal vector has no atoms. -/
theorem dot_ne {ι : Type} [Fintype ι] {a : ι → ℝ} (ha : a ≠ 0) (c : ℝ) : ∀ᵐ z ∂(gv ι), a ⬝ᵥ z ≠ c := by
  have p0 : 0 < a ⬝ᵥ a := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) fun h => ha (dotProduct_self_eq_zero.1 h.symm)
  obtain ⟨s, hs⟩ : ∃ s, s = √(a ⬝ᵥ a) := ⟨_, rfl⟩
  have s0 : 0 < s := hs ▸ Real.sqrt_pos.2 p0
  have ss : s * s = a ⬝ᵥ a := hs ▸ Real.mul_self_sqrt p0.le
  have hw : (s⁻¹ • a) ⬝ᵥ (s⁻¹ • a) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← ss]; field_simp
  have mw : Measurable fun z : ι → ℝ => (s⁻¹ • a) ⬝ᵥ z := by
    have : Continuous fun z : ι → ℝ => (s⁻¹ • a) ⬝ᵥ z := by unfold dotProduct; fun_prop
    exact this.measurable
  have n : ∀ᵐ x ∂((gv ι).map fun z => (s⁻¹ • a) ⬝ᵥ z), x ≠ s⁻¹ * c := by
    rw [dot_law hw]
    have na := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measure_eq_zero_iff_ae_notMem.1 (measure_singleton (s⁻¹ * c)) |>.mono fun x hx hc => hx hc
  refine (ae_of_ae_map mw.aemeasurable n).mono fun z hz hc => hz ?_
  rw [smul_dotProduct, smul_eq_mul, hc]

theorem neg_gv {ι : Type} [Fintype ι] [DecidableEq ι] : MeasurePreserving (fun z : ι → ℝ => -z) (gv ι) (gv ι) := by
  have p1 : (1 : Matrix ι ι ℝ).PosSemidef := PosSemidef.one
  have e1 := image_normal p1 (-1 : Matrix ι ι ℝ) (by rw [transpose_neg, transpose_one, neg_mul_neg, Matrix.mul_one])
  have e2 := image_normal p1 (1 : Matrix ι ι ℝ) (by rw [transpose_one, Matrix.mul_one])
  simp only [one_mulVec] at e2
  simp only [neg_mulVec, one_mulVec] at e1
  exact ⟨measurable_neg, by rw [e1, ← e2]; exact Measure.map_id⟩

/-- The two sectors in which one rival counts. -/
def flankA (x : Fin 3 → ℝ) : ℝ := if x 2 < 0 ∧ x 0 < x 1 then (x 1 - x 0) ^ 2 else 0
def flankB (x : Fin 3 → ℝ) : ℝ := if x 1 < 0 ∧ x 0 < x 2 then (x 2 - x 0) ^ 2 else 0
/-- The sector that projects to the vertex. -/
def apexPart (x : Fin 3 → ℝ) : ℝ := if 0 < x 1 ∧ 0 < x 2 then x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 else 0

theorem erase_three : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide

theorem plus_sq {c : ℝ} (c0 : 0 ≤ c) (u : ℝ) : 2 * c * u - c ^ 2 ≤ max u 0 ^ 2 := by
  have h := le_max_left u 0
  have := sq_nonneg (max u 0 - c)
  have := mul_le_mul_of_nonneg_left h c0
  linarith

/-- The squared distance in the four kinds of sectors. -/
theorem near_three {x : Fin 3 → ℝ} (s : x 0 + x 1 + x 2 = 0) (h1 : x 1 ≠ 0) (h2 : x 2 ≠ 0) : near 0 0 x = flankA x / 2 + flankB x / 2 + apexPart x := by
  have fx : cent (Fin 3) *ᵥ x = x := by
    rw [cent_sub_mean, Fin.sum_univ_three, s, zero_mul]; simp only [sub_zero]
  have lv : ∀ a, level 0 0 x a = (a - x 0) ^ 2 + (max (x 1 - a) 0 ^ 2 + max (x 2 - a) 0 ^ 2) := fun a => by
    unfold level; rw [erase_three, Finset.sum_pair (by decide), add_zero]
  have key := near_level (κ := Fin 3) 0 0 x
  rw [fx] at key
  refine IsLeast.unique key ⟨?_, ?_⟩
  · unfold flankA flankB apexPart
    rcases lt_or_gt_of_ne h2 with a2 | a2
    · rcases lt_or_ge (x 0) (x 1) with b | b
      · refine ⟨(x 0 + x 1) / 2, ?_⟩
        rw [lv, max_eq_left (by linarith), max_eq_right (by linarith), if_pos ⟨a2, b⟩, if_neg (by intro h; linarith [h.1]), if_neg (by intro h; linarith [h.2])]
        ring
      · refine ⟨x 0, ?_⟩
        rw [lv, max_eq_right (by linarith), max_eq_right (by linarith), if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.2])]
        ring
    · rcases lt_or_gt_of_ne h1 with a1 | a1
      · rcases lt_or_ge (x 0) (x 2) with b | b
        · refine ⟨(x 0 + x 2) / 2, ?_⟩
          rw [lv, max_eq_right (by linarith), max_eq_left (by linarith), if_neg (by intro h; linarith [h.1]), if_pos ⟨a1, b⟩, if_neg (by intro h; linarith [h.1])]
          ring
        · refine ⟨x 0, ?_⟩
          rw [lv, max_eq_right (by linarith), max_eq_right (by linarith), if_neg (by intro h; linarith [h.1]), if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.1])]
          ring
      · refine ⟨0, ?_⟩
        rw [lv, max_eq_left (by linarith), max_eq_left (by linarith), if_neg (by intro h; linarith [h.1]), if_neg (by intro h; linarith [h.1]), if_pos ⟨a1, a2⟩]
        ring
  · rintro _ ⟨a, rfl⟩
    rw [lv]
    have n1 := sq_nonneg (max (x 1 - a) 0)
    have n2 := sq_nonneg (max (x 2 - a) 0)
    have n0 := sq_nonneg (a - x 0)
    unfold flankA flankB apexPart
    by_cases c1 : x 2 < 0 ∧ x 0 < x 1
    · rw [if_pos c1, if_neg (by intro h; linarith [h.1, c1.1, c1.2]), if_neg (by intro h; linarith [h.2, c1.1])]
      have := plus_sq (show 0 ≤ (x 1 - x 0) / 2 by linarith [c1.2]) (x 1 - a)
      nlinarith [sq_nonneg (a - x 0 - (x 1 - x 0) / 2)]
    · rw [if_neg c1]
      by_cases c2 : x 1 < 0 ∧ x 0 < x 2
      · rw [if_pos c2, if_neg (by intro h; linarith [h.1, c2.1])]
        have := plus_sq (show 0 ≤ (x 2 - x 0) / 2 by linarith [c2.2]) (x 2 - a)
        nlinarith [sq_nonneg (a - x 0 - (x 2 - x 0) / 2)]
      · rw [if_neg c2]
        by_cases c3 : 0 < x 1 ∧ 0 < x 2
        · rw [if_pos c3]
          have p1 := plus_sq c3.1.le (x 1 - a)
          have p2 := plus_sq c3.2.le (x 2 - a)
          have e : 2 * a * (x 0 + x 1 + x 2) = 0 := by rw [s, mul_zero]
          nlinarith [sq_nonneg a]
        · rw [if_neg c3]; linarith

/-- The centered standard normal vector for three classes. -/
def tri (z : Fin 3 → ℝ) : Fin 3 → ℝ := cent (Fin 3) *ᵥ z

theorem tri_cont : Continuous tri := mulVec_cont _

theorem tri_perm (σ : Equiv.Perm (Fin 3)) {G : (Fin 3 → ℝ) → ℝ} (hG : Measurable G) : ∫ z, G (tri z ∘ σ) ∂(gv (Fin 3)) = ∫ z, G (tri z) ∂(gv (Fin 3)) := by
  refine Eq.trans ?_ (expect (f := fun z => G (tri z)) (perm_gv σ) (hG.comp tri_cont.measurable).aestronglyMeasurable)
  exact integral_congr_ae (Eventually.of_forall fun z => by change G _ = G (cent (Fin 3) *ᵥ (z ∘ σ)); rw [cent_comp]; rfl)

theorem tri_neg {G : (Fin 3 → ℝ) → ℝ} (hG : Measurable G) : ∫ z, G (-tri z) ∂(gv (Fin 3)) = ∫ z, G (tri z) ∂(gv (Fin 3)) := by
  refine Eq.trans ?_ (expect (f := fun z => G (tri z)) neg_gv (hG.comp tri_cont.measurable).aestronglyMeasurable)
  exact integral_congr_ae (Eventually.of_forall fun z => by change G _ = G (cent (Fin 3) *ᵥ (-z)); rw [mulVec_neg]; rfl)

theorem tri_sum (z : Fin 3 → ℝ) : tri z 0 + tri z 1 + tri z 2 = 0 := by
  have := sum_cent (κ := Fin 3) z
  rwa [Fin.sum_univ_three] at this

theorem tri_apply (z : Fin 3 → ℝ) (i : Fin 3) : tri z i = z i - (z 0 + z 1 + z 2) / 3 := by
  unfold tri
  rw [cent_sub_mean, Fin.sum_univ_three, Fintype.card_fin]
  norm_num [div_eq_mul_inv]

theorem tri_ne (i : Fin 3) : ∀ᵐ z ∂(gv (Fin 3)), tri z i ≠ 0 := by
  have h : ∀ᵐ z ∂(gv (Fin 3)), (fun j => cent (Fin 3) i j) ⬝ᵥ z ≠ 0 := dot_ne (fun hc => by
    have := congrFun hc i
    simp only [Pi.zero_apply] at this
    unfold cent at this
    rw [Matrix.sub_apply, Matrix.one_apply_eq, of_apply, Fintype.card_fin] at this
    norm_num at this) 0
  exact h

theorem gap_sq {i j : Fin 3} (hij : i ≠ j) : Integrable (fun z => (tri z i - tri z j) ^ 2) (gv (Fin 3)) ∧ ∫ z, (tri z i - tri z j) ^ 2 ∂(gv (Fin 3)) = 2 := by
  have h := gv_dot_sq (Pi.single i 1 - Pi.single j 1 : Fin 3 → ℝ)
  have e : ∀ z : Fin 3 → ℝ, (z ⬝ᵥ (Pi.single i 1 - Pi.single j 1)) ^ 2 = (tri z i - tri z j) ^ 2 := fun z => by
    rw [dotProduct_sub, dotProduct_single_one, dotProduct_single_one, tri_apply, tri_apply]; ring
  simp only [e] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_single_one, dotProduct_single_one, dotProduct_single_one, dotProduct_single_one, Pi.single_eq_same, Pi.single_eq_same,
    Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm]
  norm_num

theorem tri_len (z : Fin 3 → ℝ) : tri z 0 ^ 2 + tri z 1 ^ 2 + tri z 2 ^ 2 = 3⁻¹ * ((tri z 0 - tri z 1) ^ 2 + (tri z 1 - tri z 2) ^ 2 + (tri z 0 - tri z 2) ^ 2) := by
  have s := tri_sum z
  have e : tri z 2 = -(tri z 0 + tri z 1) := by linarith
  rw [e]; ring

theorem len_sq : Integrable (fun z => tri z 0 ^ 2 + tri z 1 ^ 2 + tri z 2 ^ 2) (gv (Fin 3)) ∧ ∫ z, (tri z 0 ^ 2 + tri z 1 ^ 2 + tri z 2 ^ 2) ∂(gv (Fin 3)) = 2 := by
  have h1 := gap_sq (show (0 : Fin 3) ≠ 1 by decide)
  have h2 := gap_sq (show (1 : Fin 3) ≠ 2 by decide)
  have h3 := gap_sq (show (0 : Fin 3) ≠ 2 by decide)
  have i12 : Integrable (fun z => (tri z 0 - tri z 1) ^ 2 + (tri z 1 - tri z 2) ^ 2) (gv (Fin 3)) := h1.1.add h2.1
  have i123 : Integrable (fun z => (tri z 0 - tri z 1) ^ 2 + (tri z 1 - tri z 2) ^ 2 + (tri z 0 - tri z 2) ^ 2) (gv (Fin 3)) := i12.add h3.1
  simp only [tri_len]
  refine ⟨i123.const_mul _, ?_⟩
  rw [integral_const_mul, integral_add i12 h3.1, integral_add h1.1 h2.1, h1.2, h2.2, h3.2]
  norm_num

theorem flankA_meas : Measurable flankA := by
  unfold flankA
  refine Measurable.ite ((measurableSet_lt (measurable_pi_apply 2) measurable_const).inter (measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 1))) ?_ measurable_const
  exact ((measurable_pi_apply 1).sub (measurable_pi_apply 0)).pow_const 2

theorem flankB_eq (x : Fin 3 → ℝ) : flankB x = flankA (x ∘ Equiv.swap 1 2) := by
  have e0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  unfold flankB flankA
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, e0]

theorem apexPart_meas : Measurable apexPart := by
  unfold apexPart
  refine Measurable.ite ((measurableSet_lt measurable_const (measurable_pi_apply 1)).inter (measurableSet_lt measurable_const (measurable_pi_apply 2))) ?_ measurable_const
  exact (((measurable_pi_apply 0).pow_const 2).add ((measurable_pi_apply 1).pow_const 2)).add ((measurable_pi_apply 2).pow_const 2)

theorem flankA_int : Integrable (fun z => flankA (tri z)) (gv (Fin 3)) := by
  refine (gap_sq (show (1 : Fin 3) ≠ 0 by decide)).1.mono' (flankA_meas.comp tri_cont.measurable).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  unfold flankA
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  · rw [norm_zero]; exact sq_nonneg _

theorem apexPart_int : Integrable (fun z => apexPart (tri z)) (gv (Fin 3)) := by
  refine len_sq.1.mono' (apexPart_meas.comp tri_cont.measurable).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  unfold apexPart
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  · rw [norm_zero]; positivity

theorem moved_int {G : (Fin 3 → ℝ) → ℝ} (hG : Measurable G) (iG : Integrable (fun z => G (tri z)) (gv (Fin 3))) (σ : Equiv.Perm (Fin 3)) :
    Integrable (fun z => G (tri z ∘ σ)) (gv (Fin 3)) ∧ Integrable (fun z => G (-(tri z ∘ σ))) (gv (Fin 3)) ∧ ∫ z, G (-(tri z ∘ σ)) ∂(gv (Fin 3)) = ∫ z, G (tri z) ∂(gv (Fin 3)) := by
  have e1 : ∀ z, tri (z ∘ σ) = tri z ∘ σ := fun z => cent_comp σ z
  have e2 : ∀ z, tri (-z) = -tri z := fun z => mulVec_neg _ _
  have a1 : Integrable (fun z => G (tri z ∘ σ)) (gv (Fin 3)) := by
    have := (perm_gv σ).integrable_comp_of_integrable iG
    exact this.congr (Eventually.of_forall fun z => by change G (tri (z ∘ σ)) = _; rw [e1])
  have a2 : Integrable (fun z => G (-(tri z ∘ σ))) (gv (Fin 3)) := by
    have := (neg_gv (ι := Fin 3)).integrable_comp_of_integrable a1
    exact this.congr (Eventually.of_forall fun z => by change G (tri (-z) ∘ σ) = _; rw [e2]; rfl)
  refine ⟨a1, a2, ?_⟩
  have hG' : Measurable fun y : Fin 3 → ℝ => G (y ∘ σ) := hG.comp (measurable_pi_iff.2 fun i => measurable_pi_apply (σ i))
  exact (tri_neg hG').trans (tri_perm σ hG)

/-- Four copies of the sector give the whole plane. -/
theorem flankA_mean : ∫ z, flankA (tri z) ∂(gv (Fin 3)) = 1 / 2 := by
  obtain ⟨-, b1, b2⟩ := moved_int flankA_meas flankA_int 1
  obtain ⟨c0, c1, c2⟩ := moved_int flankA_meas flankA_int (Equiv.swap 0 1)
  have c3 := tri_perm (Equiv.swap 0 1) flankA_meas
  have e2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  have part : ∀ᵐ z ∂(gv (Fin 3)), flankA (tri z) + flankA (-(tri z ∘ (1 : Equiv.Perm (Fin 3)))) + (flankA (tri z ∘ Equiv.swap 0 1) + flankA (-(tri z ∘ Equiv.swap 0 1))) = (tri z 1 - tri z 0) ^ 2 := by
    filter_upwards [tri_ne 2] with z h2
    obtain ⟨x, hx⟩ : ∃ x, x = tri z := ⟨_, rfl⟩
    rw [← hx] at h2 ⊢
    unfold flankA
    simp only [Pi.neg_apply, Function.comp_apply, Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, e2, neg_lt_zero, neg_lt_neg_iff]
    rcases lt_or_gt_of_ne h2 with a | a <;> rcases lt_trichotomy (x 0) (x 1) with b | b | b
    · rw [if_pos ⟨a, b⟩, if_neg (by intro h; linarith [h.1]), if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.1])]; ring
    · rw [if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.2]), b]; ring
    · rw [if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.1]), if_pos ⟨a, b⟩, if_neg (by intro h; linarith [h.1])]; ring
    · rw [if_neg (by intro h; linarith [h.1]), if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.1]), if_pos ⟨a, b⟩]; ring
    · rw [if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.2]), b]; ring
    · rw [if_neg (by intro h; linarith [h.1]), if_pos ⟨a, b⟩, if_neg (by intro h; linarith [h.1]), if_neg (by intro h; linarith [h.2])]; ring
  have tot := integral_congr_ae part
  rw [(gap_sq (show (1 : Fin 3) ≠ 0 by decide)).2] at tot
  have i1 : Integrable (fun z => flankA (tri z) + flankA (-(tri z ∘ (1 : Equiv.Perm (Fin 3))))) (gv (Fin 3)) := flankA_int.add b1
  have i2 : Integrable (fun z => flankA (tri z ∘ Equiv.swap 0 1) + flankA (-(tri z ∘ Equiv.swap 0 1))) (gv (Fin 3)) := c0.add c1
  rw [integral_add i1 i2, integral_add flankA_int b1, integral_add c0 c1, b2, c2, c3] at tot
  linarith

/-- Six copies of the sector give the whole plane. -/
theorem apexPart_mean : ∫ z, apexPart (tri z) ∂(gv (Fin 3)) = 1 / 3 := by
  obtain ⟨-, b1, b2⟩ := moved_int apexPart_meas apexPart_int 1
  obtain ⟨c0, c1, c2⟩ := moved_int apexPart_meas apexPart_int (Equiv.swap 0 1)
  obtain ⟨d0, d1, d2⟩ := moved_int apexPart_meas apexPart_int (Equiv.swap 0 2)
  have c3 := tri_perm (Equiv.swap 0 1) apexPart_meas
  have d3 := tri_perm (Equiv.swap 0 2) apexPart_meas
  have e2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  have e1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
  have part : ∀ᵐ z ∂(gv (Fin 3)), (apexPart (tri z) + apexPart (-(tri z ∘ (1 : Equiv.Perm (Fin 3))))) + (apexPart (tri z ∘ Equiv.swap 0 1) + apexPart (-(tri z ∘ Equiv.swap 0 1))) +
      (apexPart (tri z ∘ Equiv.swap 0 2) + apexPart (-(tri z ∘ Equiv.swap 0 2))) = tri z 0 ^ 2 + tri z 1 ^ 2 + tri z 2 ^ 2 := by
    filter_upwards [tri_ne 0, tri_ne 1, tri_ne 2] with z h0 h1 h2
    have s := tri_sum z
    obtain ⟨x, hx⟩ : ∃ x, x = tri z := ⟨_, rfl⟩
    rw [← hx] at h0 h1 h2 s ⊢
    unfold apexPart
    simp only [Pi.neg_apply, Function.comp_apply, Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, e1, e2, neg_pos]
    rcases lt_or_gt_of_ne h0 with a0 | a0 <;> rcases lt_or_gt_of_ne h1 with a1 | a1 <;> rcases lt_or_gt_of_ne h2 with a2 | a2
    · linarith
    · rw [if_neg (by intro h; linarith [h.1]), if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.1]), if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.1]), if_pos ⟨a1, a0⟩]; ring
    · rw [if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.1]), if_neg (by intro h; linarith [h.1]), if_pos ⟨a0, a2⟩, if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.1])]; ring
    · rw [if_pos ⟨a1, a2⟩, if_neg (by intro h; linarith [h.1]), if_neg (by intro h; linarith [h.1]), if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.1])]; ring
    · rw [if_neg (by intro h; linarith [h.1]), if_pos ⟨a1, a2⟩, if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.1]), if_neg (by intro h; linarith [h.1]), if_neg (by intro h; linarith [h.2])]; ring
    · rw [if_neg (by intro h; linarith [h.1]), if_neg (by intro h; linarith [h.2]), if_pos ⟨a0, a2⟩, if_neg (by intro h; linarith [h.1]), if_neg (by intro h; linarith [h.1]), if_neg (by intro h; linarith [h.2])]; ring
    · rw [if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.1]), if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.1]), if_pos ⟨a1, a0⟩, if_neg (by intro h; linarith [h.1])]; ring
    · linarith
  have tot := integral_congr_ae part
  rw [len_sq.2] at tot
  have i1 : Integrable (fun z => apexPart (tri z) + apexPart (-(tri z ∘ (1 : Equiv.Perm (Fin 3))))) (gv (Fin 3)) := apexPart_int.add b1
  have i2 : Integrable (fun z => apexPart (tri z ∘ Equiv.swap 0 1) + apexPart (-(tri z ∘ Equiv.swap 0 1))) (gv (Fin 3)) := c0.add c1
  have i3 : Integrable (fun z => apexPart (tri z ∘ Equiv.swap 0 2) + apexPart (-(tri z ∘ Equiv.swap 0 2))) (gv (Fin 3)) := d0.add d1
  have i12 : Integrable (fun z => (apexPart (tri z) + apexPart (-(tri z ∘ (1 : Equiv.Perm (Fin 3))))) + (apexPart (tri z ∘ Equiv.swap 0 1) + apexPart (-(tri z ∘ Equiv.swap 0 1)))) (gv (Fin 3)) := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2, integral_add apexPart_int b1, integral_add c0 c1, integral_add d0 d1, b2, c2, c3, d2, d3] at tot
  linarith

/-- **Three classes**: `c(0) = 5 / 12`. -/
theorem nullCurve_three (l : Fin 3) : nullCurve l 0 = 5 / 12 := by
  rw [nullCurve_same l 0]
  have e : ∀ᵐ z ∂(gv (Fin 3)), near 0 0 (cent (Fin 3) *ᵥ z) = flankA (tri z) / 2 + flankA (tri z ∘ Equiv.swap 1 2) / 2 + apexPart (tri z) := by
    filter_upwards [tri_ne 1, tri_ne 2] with z h1 h2
    rw [← flankB_eq]
    exact near_three (tri_sum z) h1 h2
  obtain ⟨c0, -, -⟩ := moved_int flankA_meas flankA_int (Equiv.swap 1 2)
  have c3 := tri_perm (Equiv.swap 1 2) flankA_meas
  have i1 : Integrable (fun z => flankA (tri z) / 2 + flankA (tri z ∘ Equiv.swap 1 2) / 2) (gv (Fin 3)) := (flankA_int.div_const 2).add (c0.div_const 2)
  unfold nullCurve
  rw [integral_congr_ae e, integral_add i1 apexPart_int, integral_add (flankA_int.div_const 2) (c0.div_const 2), integral_div, integral_div, c3, flankA_mean, apexPart_mean, Fintype.card_fin]
  norm_num

end MNL
