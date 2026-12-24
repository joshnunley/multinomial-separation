import Shape

/-! **Labels without signal.** The mean squared distance `c(t)` as a one-dimensional minimum, and its values for two and three classes. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {o : Option η} {B : Matrix κ η ℝ} {δ t b : ℝ}

/-- `(a + t - z_l)² + ∑_{j ≠ l} (z_j - a)₊²`. -/
def level (t : ℝ) (l : κ) (z : κ → ℝ) (a : ℝ) : ℝ := (a + t - z l) ^ 2 + ∑ j ∈ Finset.univ.erase l, max (z j - a) 0 ^ 2

theorem level_nonneg (t : ℝ) (l : κ) (z : κ → ℝ) (a : ℝ) : 0 ≤ level t l z a := add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem cent_sub_mean (z : κ → ℝ) : cent κ *ᵥ z = fun i => z i - (∑ j, z j) * (Fintype.card κ : ℝ)⁻¹ := by
  funext i
  have e : ∑ j, (Fintype.card κ : ℝ)⁻¹ * z j = (∑ j, z j) * (Fintype.card κ : ℝ)⁻¹ := by rw [← Finset.mul_sum, mul_comm]
  unfold cent
  rw [sub_mulVec, one_mulVec, Pi.sub_apply]
  exact congrArg (z i - ·) e

/-- **The squared distance as a one-dimensional minimum**, which is attained. -/
theorem near_level (t : ℝ) (l : κ) (z : κ → ℝ) : IsLeast (range (level t l z)) (near t l (cent κ *ᵥ z)) := by
  have ne : Nonempty κ := ⟨l⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (∑ j, z j) * (Fintype.card κ : ℝ)⁻¹ := ⟨_, rfl⟩
  have cz : cent κ *ᵥ z = fun i => z i - c := by rw [hc]; exact cent_sub_mean z
  have low : ∀ a, near t l (cent κ *ᵥ z) ≤ level t l z a := fun a => by
    refine (near_keeps (sum_cent z) (y := fun j => (if j = l then a + t else min (z j) a) - c) fun j hj => ?_).trans (le_of_eq ?_)
    · change t ≤ ((if l = l then a + t else min (z l) a) - c) - ((if j = l then a + t else min (z j) a) - c)
      rw [if_pos rfl, if_neg hj]
      linarith [min_le_right (z j) a]
    · unfold len dotProduct level
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), cz]
      congr 1
      · simp only [Pi.sub_apply, if_true]; ring
      · refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Pi.sub_apply, if_neg (Finset.ne_of_mem_erase hj)]
        rcases le_total (z j) a with h | h
        · rw [min_eq_left h, max_eq_right (by linarith)]; ring
        · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  refine ⟨?_, by rintro _ ⟨a, rfl⟩; exact low a⟩
  obtain ⟨p, hp⟩ : ∃ p, p = foot t l (cent κ *ᵥ z) := ⟨_, rfl⟩
  have mem := (foot_mem t l (cent κ *ᵥ z)).2
  rw [← hp] at mem
  refine ⟨p l + c - t, le_antisymm ?_ (low _)⟩
  rw [near_eq, ← hp]
  unfold len dotProduct level
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), cz]
  refine add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun j hj => ?_)
  · simp only [Pi.sub_apply]; ring
  · have := mem j (Finset.ne_of_mem_erase hj)
    simp only [Pi.sub_apply]
    rw [← sq, ← sq_abs (p j - (z j - c))]
    refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (abs_nonneg _)) 2
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)

/-- **The null curve** `c(t) = (1/r) E dist²(Z, K_l(t))`. It does not depend on `l`. -/
def nullCurve (l : κ) (t : ℝ) : ℝ := (∫ z, near t l (cent κ *ᵥ z) ∂(gv κ)) / (Fintype.card κ - 1)

theorem perm_gv (σ : Equiv.Perm κ) : MeasurePreserving (fun z : κ → ℝ => z ∘ σ) (gv κ) (gv κ) := by
  have p1 : (1 : Matrix κ κ ℝ).PosSemidef := PosSemidef.one
  have e1 := image_normal p1 (reads σ : Matrix κ κ ℝ) (mul_eq_one_comm.1 (reads_gram σ))
  have e2 := image_normal p1 (1 : Matrix κ κ ℝ) (by rw [transpose_one, Matrix.mul_one])
  simp only [one_mulVec] at e2
  simp only [reads_comp] at e1
  refine ⟨measurable_pi_iff.2 fun i => measurable_pi_apply (σ i), ?_⟩
  rw [e1, ← e2]
  exact Measure.map_id

theorem cent_comp (σ : Equiv.Perm κ) (z : κ → ℝ) : cent κ *ᵥ (z ∘ σ) = (cent κ *ᵥ z) ∘ σ := by
  rw [cent_sub_mean, cent_sub_mean]
  funext i
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ z]

theorem near_perm (σ : Equiv.Perm κ) (t : ℝ) (l : κ) (s : κ → ℝ) : near t (σ.symm l) (s ∘ σ) = near t l s := by
  rw [near_eq, near_eq, foot_perm]
  exact Equiv.sum_comp σ fun i => (foot t l s - s) i * (foot t l s - s) i

theorem near_cent_cont (t : ℝ) (l : κ) : Continuous fun z : κ → ℝ => near t l (cent κ *ᵥ z) := by
  have : (fun z : κ → ℝ => near t l (cent κ *ᵥ z)) = fun z => len (foot t l (cent κ *ᵥ z) - cent κ *ᵥ z) := funext fun z => near_eq _ _ _
  rw [this]
  have c := ((foot_cont t l).comp (mulVec_cont (cent κ))).sub (mulVec_cont (cent κ))
  have cl : Continuous fun y : κ → ℝ => len y := by unfold len dotProduct; fun_prop
  exact cl.comp c

theorem near_null (t : ℝ) (l l' : κ) : ∫ z, near t l (cent κ *ᵥ z) ∂(gv κ) = ∫ z, near t l' (cent κ *ᵥ z) ∂(gv κ) := by
  rw [← expect (perm_gv (Equiv.swap l l')) (near_cent_cont t l').aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [cent_comp]
  have := near_perm (Equiv.swap l l') t l (cent κ *ᵥ z)
  rw [Equiv.symm_swap, Equiv.swap_apply_left] at this
  exact this.symm

theorem nullCurve_same (l l' : κ) (t : ℝ) : nullCurve l t = nullCurve l' t := by unfold nullCurve; rw [near_null t l l']

theorem null_two (t : ℝ) (l : κ) : MemLp (fun z : κ → ℝ => foot t l (cent κ *ᵥ z) - cent κ *ᵥ z) 2 (gv κ) := by
  have ne : Nonempty κ := ⟨l⟩
  have c2 : MemLp (fun z : κ → ℝ => cent κ *ᵥ z) 2 (gv κ) := memLp_mulVec _ gv_two
  have cc : Continuous fun z : κ → ℝ => foot t l (cent κ *ᵥ z) := (foot_cont t l).comp (mulVec_cont (cent κ))
  have j := (len_int c2).1
  refine memLp_pi_iff.2 fun i => ?_
  have m : Continuous fun z : κ → ℝ => (foot t l (cent κ *ᵥ z) - cent κ *ᵥ z) i := (continuous_apply i).comp (cc.sub (mulVec_cont (cent κ)))
  refine (memLp_two_iff_integrable_sq m.aestronglyMeasurable).2 ?_
  refine (((integrable_const (2 * len (tip' t l))).add (j.const_mul 2)) : Integrable (fun z => 2 * len (tip' t l) + 2 * len (cent κ *ᵥ z)) (gv κ)).mono' (m.pow 2).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have a1 : (foot t l (cent κ *ᵥ z) - cent κ *ᵥ z) i ^ 2 ≤ len (foot t l (cent κ *ᵥ z) - cent κ *ᵥ z) := by
    unfold len dotProduct
    refine le_trans (le_of_eq (sq _)) (Finset.single_le_sum (f := fun i => (foot t l (cent κ *ᵥ z) - cent κ *ᵥ z) i * (foot t l (cent κ *ᵥ z) - cent κ *ᵥ z) i) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))
  have a2 := foot_le (cent κ *ᵥ z) (tip_mem t l)
  have a4 : len (tip' t l - cent κ *ᵥ z) ≤ 2 * len (tip' t l) + 2 * len (cent κ *ᵥ z) := by
    have := len_nonneg (tip' t l + cent κ *ᵥ z)
    unfold len at this ⊢
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add] at this ⊢
    linarith
  exact a1.trans (a2.trans a4)

theorem null_int (t : ℝ) (l : κ) : Integrable (fun z : κ → ℝ => near t l (cent κ *ᵥ z)) (gv κ) := by
  simp only [near_eq]; exact (len_int (null_two t l)).1

theorem null_base (ρ : Measure (Row η κ)) [IsProbabilityMeasure ρ] (t : ℝ) : Integrable (fun ω : (κ → ℝ) × Row η κ => near t ω.2.2 (cent κ *ᵥ ω.1)) ((gv κ).prod ρ) := by
  obtain ⟨H, hH⟩ : ∃ H : κ × (κ → ℝ) → ℝ, H = fun p => near t p.1 (cent κ *ᵥ p.2) := ⟨_, rfl⟩
  have cj : Continuous H := by rw [hH]; exact continuous_prod_of_discrete_left.2 fun l => near_cent_cont t l
  have mp : Measurable fun ω : (κ → ℝ) × Row η κ => (ω.2.2, ω.1) := (measurable_snd.comp measurable_snd).prodMk measurable_fst
  have m' : Measurable fun ω : (κ → ℝ) × Row η κ => H (ω.2.2, ω.1) := cj.measurable.comp mp
  have m : Measurable fun ω : (κ → ℝ) × Row η κ => near t ω.2.2 (cent κ *ᵥ ω.1) := by rw [hH] at m'; exact m'
  obtain ⟨F, hF⟩ : ∃ F : (κ → ℝ) → ℝ, F = fun z => ∑ j, near t j (cent κ *ᵥ z) := ⟨_, rfl⟩
  have s0 : Integrable F (gv κ) := by rw [hF]; exact integrable_finsetSum _ fun j _ => null_int t j
  have s1 : Integrable (fun ω : (κ → ℝ) × Row η κ => F ω.1) ((gv κ).prod ρ) := (measurePreserving_fst (μ := gv κ) (ν := ρ)).integrable_comp_of_integrable s0
  refine s1.mono' m.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (near_nonneg _ _ _), hF]
  exact Finset.single_le_sum (f := fun j => near t j (cent κ *ᵥ ω.1)) (fun _ _ => near_nonneg _ _ _) (Finset.mem_univ ω.2.2)

theorem null_average (ρ : Measure (Row η κ)) [IsProbabilityMeasure ρ] (l : κ) (t : ℝ) :
    ∫ ω : (κ → ℝ) × Row η κ, near t ω.2.2 (cent κ *ᵥ ω.1) ∂((gv κ).prod ρ) = ∫ z, near t l (cent κ *ᵥ z) ∂(gv κ) := by
  rw [integral_prod_symm _ (null_base ρ t)]
  have e : ∀ b : Row η κ, ∫ z, near t b.2 (cent κ *ᵥ z) ∂(gv κ) = ∫ z, near t l (cent κ *ᵥ z) ∂(gv κ) := fun b => near_null t _ l
  refine (integral_congr_ae (Eventually.of_forall e)).trans ?_
  rw [integral_const, probReal_univ, one_smul]

/-- `c(t)` in the general setting: the coefficient `b = 0`. -/
theorem meanDist_null (l : κ) (t : ℝ) : meanDist ρ B 0 t = nullCurve l t := by
  have e : ∀ ω : (κ → ℝ) × Row η κ, near t ω.2.2 (spot B 0 ω) = near t ω.2.2 (cent κ *ᵥ ω.1) := fun ω => by unfold spot; rw [zero_smul, add_zero]
  unfold meanDist nullCurve
  rw [integral_congr_ae (Eventually.of_forall e)]
  exact congrArg (· / ((Fintype.card κ : ℝ) - 1)) (null_average ρ l t)

/-- **The formula for the null curve**, `(k - 1) c(t) = E min_a [(a + t - N₁)² + ∑_{j ≥ 2} (N_j - a)₊²]`, with any class in place of the first. -/
theorem nullCurve_formula (hκ : 2 ≤ Fintype.card κ) (l : κ) (t : ℝ) :
    (Fintype.card κ - 1) * nullCurve l t = ∫ z, ⨅ a : ℝ, ((a + t - z l) ^ 2 + ∑ j ∈ Finset.univ.erase l, max (z j - a) 0 ^ 2) ∂(gv κ) := by
  unfold nullCurve
  rw [mul_div_cancel₀ _ (size_pos hκ).ne']
  exact integral_congr_ae (Eventually.of_forall fun z => (near_level t l z).csInf_eq.symm)

/-- With no charged marks `f = c`. -/
theorem curve_null (l : κ) (t : ℝ) : curve ρ (0 : Matrix κ η ℝ) t = nullCurve l t := by
  have ne' : Nonempty {b : ℝ // (0 : Matrix κ η ℝ) = 0 → b = 0} := ⟨⟨0, fun _ => rfl⟩⟩
  have e : ∀ b : {b : ℝ // (0 : Matrix κ η ℝ) = 0 → b = 0}, value ρ (0 : Matrix κ η ℝ) t b = nullCurve l t := fun b => by
    rw [b.2 rfl]
    unfold value
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_one, mul_one, meanDist_null l]
  unfold curve
  simp only [e]
  exact ciInf_const

/-- The law of a normalized linear function of a standard normal vector. -/
theorem dot_law {ι : Type} [Fintype ι] {w : ι → ℝ} (hw : w ⬝ᵥ w = 1) : (gv ι).map (fun z => w ⬝ᵥ z) = gaussianReal 0 1 := by
  have p1 : (1 : Matrix Unit Unit ℝ).PosSemidef := PosSemidef.one
  have e1 := image_normal p1 (Matrix.of fun (_ : Unit) i => w i) (by ext i j; simpa [Matrix.mul_apply, dotProduct] using hw)
  have e2 := image_normal p1 (1 : Matrix Unit Unit ℝ) (by rw [transpose_one, Matrix.mul_one])
  have m1 : Measurable fun z : ι → ℝ => (Matrix.of fun (_ : Unit) i => w i) *ᵥ z := (mulVec_cont _).measurable
  have m2 : Measurable fun y : Unit → ℝ => y () := measurable_pi_apply ()
  have h1 : (gv ι).map (fun z => w ⬝ᵥ z) = ((gv ι).map fun z => (Matrix.of fun (_ : Unit) i => w i) *ᵥ z).map fun y => y () := by
    rw [Measure.map_map m2 m1]; rfl
  rw [h1, e1, ← e2]
  simp only [one_mulVec]
  rw [Measure.map_id']
  exact (measurePreserving_eval (fun _ : Unit => gaussianReal 0 1) ()).map_eq

/-- The squared distance for two classes. -/
theorem near_two {l j : κ} (hj : j ≠ l) (all : ∀ i, i = l ∨ i = j) (t : ℝ) (z : κ → ℝ) : near t l (cent κ *ᵥ z) = max (t - (z l - z j)) 0 ^ 2 / 2 := by
  have es : Finset.univ.erase l = {j} := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
    exact ⟨fun h => (all i).resolve_left h, fun h => h ▸ hj⟩
  have lv : ∀ a, level t l z a = (a + t - z l) ^ 2 + max (z j - a) 0 ^ 2 := fun a => by unfold level; rw [es, Finset.sum_singleton]
  refine IsLeast.unique (near_level t l z) ⟨?_, ?_⟩
  · rcases le_total (t - (z l - z j)) 0 with h | h
    · refine ⟨z l - t, ?_⟩
      rw [lv, max_eq_right h, max_eq_right (by linarith)]; ring
    · refine ⟨(z l + z j - t) / 2, ?_⟩
      rw [lv, max_eq_left h, max_eq_left (by linarith)]; ring
  · rintro _ ⟨a, rfl⟩
    change _ ≤ level t l z a
    rw [lv]
    rcases le_total (t - (z l - z j)) 0 with h | h
    · rw [max_eq_right h]
      have := sq_nonneg (a + t - z l)
      have := sq_nonneg (max (z j - a) 0)
      linarith
    · rw [max_eq_left h]
      rcases le_total (z j - a) 0 with g | g
      · rw [max_eq_right g]
        nlinarith [sq_nonneg (a + t - z l), sq_nonneg (a - z j)]
      · rw [max_eq_left g]
        nlinarith [sq_nonneg ((a + t - z l) - (z j - a))]

/-- **Two classes**: `c(t) = E (t / √2 - N₁)₊²`. -/
theorem nullCurve_two (l : Fin 2) (t : ℝ) : nullCurve l t = ∫ x, max (t / √2 - x) 0 ^ 2 ∂(gaussianReal 0 1) := by
  rw [nullCurve_same l 0]
  have s2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have s0 : (√2 : ℝ) ≠ 0 := by positivity
  let w : Fin 2 → ℝ := ![(√2)⁻¹, -(√2)⁻¹]
  have hw : w ⬝ᵥ w = 1 := by
    simp only [w, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp; nlinarith
  have wz : ∀ z : Fin 2 → ℝ, w ⬝ᵥ z = (z 0 - z 1) / √2 := fun z => by
    simp only [w, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp; ring
  have c : Continuous fun x : ℝ => max (t / √2 - x) 0 ^ 2 := by fun_prop
  have mw : Measurable fun z : Fin 2 → ℝ => w ⬝ᵥ z := by
    have : Continuous fun z : Fin 2 → ℝ => w ⬝ᵥ z := by unfold dotProduct; fun_prop
    exact this.measurable
  rw [← dot_law hw, integral_map mw.aemeasurable c.aestronglyMeasurable]
  unfold nullCurve
  rw [Fintype.card_fin, show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, div_one]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change near t 0 (cent (Fin 2) *ᵥ z) = max (t / √2 - w ⬝ᵥ z) 0 ^ 2
  rw [near_two (j := (1 : Fin 2)) (by decide) (by decide), wz, ← sub_div]
  have e : max ((t - (z 0 - z 1)) / √2) 0 = max (t - (z 0 - z 1)) 0 / √2 := by
    rw [← max_div_div_right (by positivity), zero_div]
  rw [e, div_pow, sq √2, s2]

end MNL
