import Slacks
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring

/-! Worst rival at one row when extending a conditional split. -/
noncomputable section
open scoped RealInnerProductSpace
namespace MNL.Split

def cap (h e m : ℝ) := max (max (e-1) 0) (max (1+h+e-m) 0)

theorem bound (h e m : ℝ) :
    cap h e m ^ 2 ≤ (max (e-1) 0)^2+(max (1+h+e-m) 0)^2 := by
  unfold cap
  rcases le_total (max (e-1) 0) (max (1+h+e-m) 0) with g|g
  · rw [max_eq_right g]
    linarith [sq_nonneg (max (e-1) 0)]
  rw [max_eq_left g]
  linarith [sq_nonneg (max (1+h+e-m) 0)]

variable {I : Type*} [Fintype I] [Nonempty I]

def charge (D : I → ℝ) := max 0 (Finset.univ.sup' Finset.univ_nonempty (fun i => 1-D i))

theorem repaired (D : I → ℝ) (i : I) : 1 ≤ D i + charge D := by
  have h := Finset.le_sup' (s:=Finset.univ) (f:=fun i => 1-D i) (Finset.mem_univ i)
  exact sub_le_iff_le_add'.mp (le_trans h (le_max_right _ _))

theorem tails (D : I → ℝ) {h e m : ℝ}
    (cases : ∀ i, 2-e ≤ D i ∨ m-h-e ≤ D i) :
    charge D ^ 2 ≤ (max (e-1) 0)^2+(max (1+h+e-m) 0)^2 := by
  have c : 0 ≤ cap h e m := le_trans (le_max_right _ _) (le_max_left _ _)
  have g : charge D ≤ cap h e m := by
    apply max_le c
    apply Finset.sup'_le
    intro i _
    rcases cases i with a|a
    · exact le_trans (show 1-D i ≤ e-1 by linarith) ((le_max_left _ _).trans (le_max_left _ _))
    exact le_trans (show 1-D i ≤ 1+h+e-m by linarith) ((le_max_left _ _).trans (le_max_right _ _))
  exact (pow_le_pow_left₀ (le_max_left _ _) g 2).trans (bound h e m)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem perturb (v w x : E) (ε : ℝ) :
    (⟪v,x+(2*ε) • v⟫-ε*‖v‖^2) -
      (⟪w,x+(2*ε) • v⟫-ε*‖w‖^2) =
      (⟪v,x⟫-⟪w,x⟫)+ε*‖v-w‖^2 := by
  rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,norm_sub_sq_real,real_inner_comm w v]
  ring

end MNL.Split
#print axioms MNL.Split.bound
#print axioms MNL.Split.repaired
#print axioms MNL.Split.tails
#print axioms MNL.Split.perturb
