import Coupling
import Mathlib.Tactic.Ring

/-! Coordinates of equalities in the real Hilbert space of row variables.
The regression residual has zero pairing with every coordinate of R. -/
noncomputable section
open scoped RealInnerProductSpace
namespace MNL.Likelihood
variable {E ι η : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [Fintype ι] [Fintype η]

def lin (w : ι → ℝ) (x : ι → E) := ∑ i, w i • x i

theorem linear_zero {r : E} {x : ι → E} (h : ∀ i, ⟪r,x i⟫ = 0) (w : ι → ℝ) :
    ⟪r,lin w x⟫ = 0 := by simp [lin,inner_sum,real_inner_smul_right,h]

structure Equations (d : ℝ) (n r : ι → E) (T : η → E) : Prop where
  sat : ∀ i j, ⟪r i,r j⟫ = d * ⟪n i,n j⟫
  score : ∀ i j, ⟪r i,n j⟫ = -d * ⟪n i,n j⟫
  marks : ∀ i a, ⟪r i,T a⟫ = 0

structure Future (d : ℝ) (n r m s : ι → E) : Prop where
  coupled : ∀ i j, ⟪r i,s j⟫ = d * ⟪n i,m j⟫
  regress : ∀ j, ∃ w : ι → ℝ, ∀ i,
    ⟪r i,m j-lin w n⟫=0 ∧ ⟪n i,m j-lin w n⟫=0

variable {d : ℝ} {n r m s : ι → E} {T : η → E}

omit [Fintype η] in
theorem regression (e : Equations d n r T) (g : Future d n r m s) (i j : ι) :
    ⟪r i,m j⟫ = -d * ⟪n i,m j⟫ := by
  obtain ⟨w,h⟩ := g.regress j
  obtain ⟨a,b⟩ := h i
  rw [inner_sub_right,sub_eq_zero] at a b
  rw [a,b]
  simp only [lin,inner_sum,real_inner_smul_right,e.score,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem station (e : Equations d n r T) (g : Future d n r m s)
    (l u : ι → η → ℝ) (i j : ι) :
    ⟪r i,(m j+lin (u j) T+s j)-(n j+lin (l j) T+r j)⟫ = 0 := by
  rw [inner_sub_right,inner_add_right,inner_add_right,inner_add_right,inner_add_right,
    regression e g,g.coupled,e.score,e.sat,linear_zero (e.marks i),linear_zero (e.marks i)]
  ring

theorem optimum (e : Equations d n r T) (g : Future d n r m s)
    (l u : ι → η → ℝ) (P : ι → ι → ℝ) (G : ι → E)
    (grad : ∀ i, G i = -lin (P i) r)
    {cost cost' : ℝ}
    (convex : (∑ j, ⟪G j,(m j+lin (u j) T+s j)-(n j+lin (l j) T+r j)⟫) ≤ cost'-cost) :
    cost ≤ cost' := by
  have zero (j : ι) : ⟪G j,(m j+lin (u j) T+s j)-(n j+lin (l j) T+r j)⟫ = 0 := by
    rw [grad,inner_neg_left,lin,sum_inner]
    simp only [real_inner_smul_left,station e g l u,mul_zero,Finset.sum_const_zero,neg_zero]
  simpa only [zero,Finset.sum_const_zero,sub_nonneg] using convex

end MNL.Likelihood
#print axioms MNL.Likelihood.linear_zero
#print axioms MNL.Likelihood.regression
#print axioms MNL.Likelihood.station
#print axioms MNL.Likelihood.optimum
