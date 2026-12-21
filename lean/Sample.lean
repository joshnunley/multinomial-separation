import Infimum

/-! A direct instantiation for a finite design. Coefficients may be
translated by a common vector, which does not change relative logits. -/
noncomputable section
open Real
namespace MNL
variable {R I H D : Type*} [Fintype R] [Fintype I] [Fintype H] [DecidableEq H]
variable [AddCommGroup D] [Module ℝ D]
variable (X : R → D →ₗ[ℝ] ℝ) (l : R → I) (π : I → H)
def fit (a : I → D) (i : R) (j : I) := X i (a j)

def sample : Groups R I where
  l := l
  s i := Finset.univ.filter (fun j => π j = π (l i))
  member _ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  feasible := Set.range (fit X)

def block (a : I → D) (g : H) :=
  ∑ i ∈ Finset.univ.filter (fun i => π (l i) = g),
    log (normal (fit X a i) (l i) ((sample X l π).s i))

omit [Fintype H] in
theorem inside (a b : I → D) (g : H)
    (eq : ∀ j, π j = g → a j = b j) :
    block X l π a g = block X l π b g := by
  apply Finset.sum_congr rfl
  intro i hi
  have e := (Finset.mem_filter.mp hi).2
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have ej : π j = π (l i) := (Finset.mem_filter.mp hj).2
  simp only [fit,eq j (ej.trans e),eq _ e]

theorem combine (a : H → I → D) (w : H → D)
    (opt : ∀ g b, block X l π (a g) g ≤ block X l π b g)
    (strict : ∀ i g, g ≠ π (l i) → X i (w g) < X i (w (π (l i)))) :
    (sample X l π).Witness (fit X (fun j => a (π j) j)) (fit X (w ∘ π)) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro _ ⟨b,rfl⟩
    have total (c : I → D) : ∑ g, block X l π c g = (sample X l π).part (fit X c) := by
      unfold block Groups.part
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      simp [sample]
    rw [← total,← total]
    apply Finset.sum_le_sum
    intro g _
    exact le_trans (inside X l π _ (a g) g (by intro j hj; simp [hj])).le (opt g b)
  · intro t
    refine ⟨fun j => a (π j) j + t • w (π j),?_⟩
    ext i j
    simp [fit]
  · intro i j hj
    have e : π j = π (l i) := (Finset.mem_filter.mp hj).2
    simp [fit,e,sample]
  intro i j hj
  exact strict i (π j) (fun e => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))


theorem partial_fit (a : H → I → D) (w : H → D)
    (opt : ∀ g b, block X l π (a g) g ≤ block X l π b g)
    (strict : ∀ i g, g ≠ π (l i) → X i (w g) < X i (w (π (l i))))
    (split : ∃ i j, π j ≠ π (l i)) :
    let G := sample X l π
    let V := G.part (fit X (fun j => a (π j) j))
    IsGLB (G.full '' G.feasible) V ∧
      ∀ z ∈ G.feasible, V < G.full z ∧ G.missed z ≤ G.full z - V := by
  obtain ⟨i,j,h⟩ := split
  apply Groups.unattained (combine X l π a w opt strict)
  refine ⟨i,?_⟩
  intro e
  have m : j ∈ (sample X l π).s i := e.symm ▸ Finset.mem_univ j
  exact h (Finset.mem_filter.mp m).2

end MNL
#print axioms MNL.inside
#print axioms MNL.combine
#print axioms MNL.partial_fit
