import Toll

/-! **The multinomial loss** as a convex Lipschitz loss with its gradient, and the largest gap as a homogeneous
lower bound. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {κ G : Type} [Fintype κ] [DecidableEq κ] [Fintype G] [DecidableEq G]

/-- The fitted probabilities. -/
def soft (y : κ → ℝ) (i : κ) : ℝ := Real.exp (y i) / ∑ j, Real.exp (y j)

/-- The gradient of the loss of label `l`. -/
def grad (l : κ) (y : κ → ℝ) : κ → ℝ := fun i => soft y i - if i = l then 1 else 0

theorem exp_sum_pos (y : κ → ℝ) (l : κ) : 0 < ∑ j, Real.exp (y j) := Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨l, Finset.mem_univ l⟩

theorem soft_pos (y : κ → ℝ) (i : κ) : 0 < soft y i := div_pos (Real.exp_pos _) (exp_sum_pos y i)

theorem soft_sum (y : κ → ℝ) (l : κ) : ∑ i, soft y i = 1 := by
  unfold soft; rw [← Finset.sum_div, div_self (exp_sum_pos y l).ne']

theorem soft_le (y : κ → ℝ) (i : κ) : soft y i ≤ 1 := by
  rw [← soft_sum y i]
  exact Finset.single_le_sum (f := soft y) (fun j _ => (soft_pos y j).le) (Finset.mem_univ i)

theorem grad_sum (l : κ) (y : κ → ℝ) : ∑ i, grad l y i = 0 := by
  unfold grad
  rw [Finset.sum_sub_distrib, soft_sum y l]
  simp

theorem loss_split (y : κ → ℝ) (l : κ) : loss y l = Real.log (∑ j, Real.exp (y j)) - y l := by
  unfold loss MNL.normal
  have : ∑ i, Real.exp (y i - y l) = (∑ i, Real.exp (y i)) * Real.exp (-y l) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [← Real.exp_add, sub_eq_add_neg]
  rw [this, Real.log_mul (exp_sum_pos y l).ne' (Real.exp_pos _).ne', Real.log_exp, sub_eq_add_neg]

theorem log_shift (l : κ) (y y' : κ → ℝ) : loss y' l - loss y l = Real.log (∑ i, soft y i * Real.exp (y' i - y i)) - (y' l - y l) := by
  have e : ∑ i, soft y i * Real.exp (y' i - y i) = (∑ i, Real.exp (y' i)) / ∑ i, Real.exp (y i) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold soft
    rw [Real.exp_sub]
    field_simp
  rw [e, Real.log_div (exp_sum_pos y' l).ne' (exp_sum_pos y l).ne', loss_split, loss_split]
  ring

theorem grad_dot (l : κ) (y d : κ → ℝ) : grad l y ⬝ᵥ d = ∑ i, soft y i * d i - d l := by
  unfold grad dotProduct
  simp [sub_mul, Finset.sum_sub_distrib]

/-- **The gradient inequality.** -/
theorem loss_tangent (l : κ) (y y' : κ → ℝ) : loss y l + grad l y ⬝ᵥ (y' - y) ≤ loss y' l := by
  have j := convexOn_exp.map_sum_le (t := Finset.univ) (w := soft y) (p := fun i => y' i - y i) (fun i _ => (soft_pos y i).le) (soft_sum y l) fun _ _ => mem_univ _
  simp only [smul_eq_mul] at j
  have k := Real.log_le_log (Real.exp_pos _) j
  rw [Real.log_exp] at k
  have s := log_shift l y y'
  rw [grad_dot]
  simp only [Pi.sub_apply]
  linarith

theorem abs_len (d : κ → ℝ) (i : κ) : |d i| ≤ √(len d) := by
  refine Real.abs_le_sqrt ?_
  unfold len dotProduct
  rw [sq]
  exact Finset.single_le_sum (f := fun i => d i * d i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem grad_dot_le (l : κ) (y d : κ → ℝ) : |grad l y ⬝ᵥ d| ≤ 2 * √(len d) := by
  rw [grad_dot]
  have h1 : |∑ i, soft y i * d i| ≤ √(len d) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |soft y i * d i| ≤ ∑ i, soft y i * √(len d) := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_of_pos (soft_pos y i)]
          exact mul_le_mul_of_nonneg_left (abs_len d i) (soft_pos y i).le
      _ = √(len d) := by rw [← Finset.sum_mul, soft_sum y l, one_mul]
  exact (abs_sub _ _).trans (by linarith [abs_len d l])

theorem len_neg (d : κ → ℝ) : len (-d) = len d := by unfold len; rw [neg_dotProduct_neg]

/-- **The multinomial loss is convex and Lipschitz.** -/
theorem loss_toll : Toll (fun (l : κ) (y : κ → ℝ) => loss y l) 2 := by
  refine ⟨fun l => ⟨convex_univ, fun y _ y' _ a b a0 b0 hab => ?_⟩, fun l y => ?_, fun l y y' => ?_⟩
  · obtain ⟨z, hz⟩ : ∃ z, z = a • y + b • y' := ⟨_, rfl⟩
    have h1 := loss_tangent l z y
    have h2 := loss_tangent l z y'
    have e : a * (grad l z ⬝ᵥ (y - z)) + b * (grad l z ⬝ᵥ (y' - z)) = 0 := by
      rw [← smul_eq_mul, ← smul_eq_mul, ← dotProduct_smul, ← dotProduct_smul, ← dotProduct_add]
      have : a • (y - z) + b • (y' - z) = 0 := by
        have : a • (y - z) + b • (y' - z) = (a • y + b • y') - (a + b) • z := by module
        rw [this, hab, one_smul, ← hz, sub_self]
      rw [this, dotProduct_zero]
    rw [← hz]
    simp only [smul_eq_mul]
    have k1 := mul_le_mul_of_nonneg_left h1 a0
    have k2 := mul_le_mul_of_nonneg_left h2 b0
    have : a * loss z l + b * loss z l = loss z l := by rw [← add_mul, hab, one_mul]
    linarith
  · have := true_gap y l l; rwa [sub_self] at this
  · have h1 := loss_tangent l y y'
    have h2 := loss_tangent l y' y
    have b1 := grad_dot_le l y (y' - y)
    have b2 := grad_dot_le l y' (y - y')
    have e : len (y' - y) = len (y - y') := by rw [← len_neg, neg_sub]
    rw [e] at b1
    rw [abs_le]
    constructor <;> linarith [(abs_le.1 b1).1, (abs_le.1 b2).1]

theorem grad_cont (l : κ) : Continuous (grad l) := by
  refine continuous_pi fun i => ?_
  unfold grad soft
  refine Continuous.sub (Continuous.div (by fun_prop) (by fun_prop) fun y => (exp_sum_pos y l).ne') continuous_const

/-- The largest gap to the true label. -/
def hinge (l : κ) (y : κ → ℝ) : ℝ := Finset.univ.sup' ⟨l, Finset.mem_univ l⟩ fun j => y j - y l

theorem gap_hinge (l j : κ) (y : κ → ℝ) : y j - y l ≤ hinge l y := Finset.le_sup' (fun j => y j - y l) (Finset.mem_univ j)

theorem hinge_le {l : κ} {y : κ → ℝ} {c : ℝ} (h : ∀ j, y j - y l ≤ c) : hinge l y ≤ c := Finset.sup'_le _ _ fun j _ => h j

theorem hinge_nonneg (l : κ) (y : κ → ℝ) : 0 ≤ hinge l y := by have := gap_hinge l l y; rwa [sub_self] at this

theorem hinge_loss (l : κ) (y : κ → ℝ) : hinge l y ≤ loss y l := hinge_le fun j => true_gap y l j

theorem hinge_smul (l : κ) (y : κ → ℝ) {c : ℝ} (c0 : 0 ≤ c) : hinge l (c • y) = c * hinge l y := by
  refine le_antisymm (hinge_le fun j => ?_) ?_
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (gap_hinge l j y) c0
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (⟨l, Finset.mem_univ l⟩ : (Finset.univ : Finset κ).Nonempty) fun j => y j - y l
    have h : hinge l y = y j - y l := hj
    have := gap_hinge l j (c • y)
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub] at this
    rwa [h]

theorem hinge_toll : Toll (hinge : κ → (κ → ℝ) → ℝ) 2 := by
  refine ⟨fun l => ⟨convex_univ, fun y _ y' _ a b a0 b0 _ => hinge_le fun j => ?_⟩, hinge_nonneg, fun l y y' => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (gap_hinge l j y) a0
    have h2 := mul_le_mul_of_nonneg_left (gap_hinge l j y') b0
    linarith
  · have key : ∀ y y' : κ → ℝ, hinge l y ≤ hinge l y' + 2 * √(len (y - y')) := fun y y' => hinge_le fun j => by
      have h1 := gap_hinge l j y'
      have h2 := (abs_le.1 (abs_len (y - y') j)).2
      have h3 := (abs_le.1 (abs_len (y - y') l)).1
      simp only [Pi.sub_apply] at h2 h3
      linarith
    have h1 := key y y'
    have h2 := key y' y
    have e : len (y' - y) = len (y - y') := by rw [← len_neg, neg_sub]
    rw [e] at h2
    rw [abs_le]; constructor <;> linarith

theorem hinge_zero {l : κ} {y : κ → ℝ} (h : hinge l y = 0) : Keeps (even κ 0) l y := fun j _ => by
  have := gap_hinge l j y
  rw [h] at this
  change (0 : ℝ) ≤ y l - y j
  linarith

open Classical in
/-- A loss of the group `f`, charged only for labels of the group. -/
def only (f : G → κ) (g : G → (G → ℝ) → ℝ) [Nonempty G] (l : κ) (y : G → ℝ) : ℝ := if l ∈ range f then g (Function.invFun f l) y else 0

theorem Toll.only [Nonempty G] {g : G → (G → ℝ) → ℝ} {C : ℝ} (T : Toll g C) (C0 : 0 ≤ C) (f : G → κ) : Toll (MNL.only f g) C := by
  refine ⟨fun l => ?_, fun l y => ?_, fun l y y' => ?_⟩
  · by_cases h : l ∈ range f
    · have : MNL.only f g l = g (Function.invFun f l) := by funext y; unfold MNL.only; rw [if_pos h]
      rw [this]; exact T.conv _
    · have : MNL.only f g l = fun _ => 0 := by funext y; unfold MNL.only; rw [if_neg h]
      rw [this]; exact convexOn_const _ convex_univ
  · unfold MNL.only; split_ifs
    · exact T.nonneg _ _
    · exact le_rfl
  · unfold MNL.only; split_ifs
    · exact T.lip _ _ _
    · rw [sub_self, abs_zero]; positivity

end MNL
