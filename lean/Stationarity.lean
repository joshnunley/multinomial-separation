import Regression

/-! Recover residual stationarity from the first variations in the mark map
and simultaneous pushes of N and R. H encodes independence of multiplier rows. -/
noncomputable section
open scoped RealInnerProductSpace
namespace MNL.Likelihood
variable {E ι η : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [Fintype ι]
variable {n r G : ι → E} {T : η → E} {P : ι → ι → ℝ}

def Full (P : ι → ι → ℝ) := ∀ v : ι → ℝ, (∀ i, ∑ j, P i j*v j = 0) → ∀ j, v j = 0

theorem transfer (H : Full P) (grad : ∀ i, G i = -lin (P i) r)
    (x : E) (h : ∀ i, ⟪G i,x⟫ = 0) (i : ι) : ⟪r i,x⟫ = 0 := by
  apply H (fun j => ⟪r j,x⟫) _ i
  intro j
  have e := h j
  rw [grad,inner_neg_left,neg_eq_zero,lin,sum_inner] at e
  simpa only [real_inner_smul_left] using e

theorem from_push {d : ℝ} (H : Full P) (grad : ∀ i, G i = -lin (P i) r)
    (sat : ∀ i j, ⟪r i,r j⟫ = d*⟪n i,n j⟫)
    (push : ∀ i j, ⟪G i,n j+r j⟫=0) (mark : ∀ i a, ⟪G i,T a⟫=0) :
    Equations d n r T := by
  refine ⟨sat,?_,fun i a => transfer H grad _ (fun j => mark j a) i⟩
  intro i j
  have e := transfer H grad _ (fun k => push k j) i
  rw [inner_add_right,sat] at e
  linarith

theorem variational {d : ℝ} [Fintype η] (H : Full P) (grad : ∀ i, G i = -lin (P i) r)
    (sat : ∀ i j, ⟪r i,r j⟫ = d*⟪n i,n j⟫)
    (push : ∀ i j, ⟪G i,n j+r j⟫=0) (mark : ∀ i a, ⟪G i,T a⟫=0)
    {m s : ι → E} (f : Future d n r m s)
    (l u : ι → η → ℝ) {cost cost' : ℝ}
    (convex : (∑ j, ⟪G j,(m j+lin (u j) T+s j)-(n j+lin (l j) T+r j)⟫) ≤ cost'-cost) :
    cost ≤ cost' :=
  optimum (from_push H grad sat push mark) f l u P G grad convex

end MNL.Likelihood
#print axioms MNL.Likelihood.transfer
#print axioms MNL.Likelihood.from_push
#print axioms MNL.Likelihood.variational
