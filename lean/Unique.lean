import Midpoint

noncomputable section
namespace MNL.Block
variable {R I D : Type*} [Fintype R] [Fintype I] [Nonempty R] [Nonempty I]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
variable (X : R → I → D →ₗ[ℝ] ℝ) (l : R → I)

omit [Nonempty I] [Nonempty R] [FiniteDimensional ℝ D] in
theorem strict (h : NoWeak X l) {x y : D} (ne : x ≠ y) :
    2*risk X l ((2:ℝ)⁻¹ • (x+y)) < risk X l x + risk X l y := by
  let z := (2:ℝ)⁻¹ • (x+y)
  let Y := fun u j i => X j i u
  have hz (j i) : Y z j i = (Y x j i + Y y j i)/2 := by
    simp only [Y,z,map_smul,map_add,smul_eq_mul]
    ring
  unfold risk
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · exact fun j _ => (mid _ _ _ (l j) (hz j)).1
  obtain ⟨⟨j,i⟩,hg⟩ := h _ (sub_ne_zero.mpr ne)
  refine ⟨j, Finset.mem_univ _,lt_of_le_of_ne (mid _ _ _ (l j) (hz j)).1 ?_⟩
  intro he
  have e := (mid _ _ _ (l j) (hz j)).2 he i
  simp only [Y] at e
  simp only [gap,map_sub] at hg
  linarith

theorem unique (h : NoWeak X l) : ∃! x, ∀ z, risk X l x ≤ risk X l z := by
  obtain ⟨x,hx⟩ := attained X l h
  refine ⟨x,hx,fun y hy => ?_⟩
  by_contra ne
  have e := strict X l h ne
  linarith [hy ((2:ℝ)⁻¹ • (y+x)),hx ((2:ℝ)⁻¹ • (y+x))]

end MNL.Block
#print axioms MNL.Block.strict
#print axioms MNL.Block.unique
