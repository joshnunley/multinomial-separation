import Weights

noncomputable section
namespace MNL.Split
open Finset
variable {V I : Type*} [Fintype V]

theorem distinct (u v : Mix V) {a : V → ℝ} (h : u.mean a ≠ v.mean a) :
    ∃ i j, 0 < u.w i ∧ 0 < v.w j ∧ i ≠ j := by
  by_contra! g
  obtain ⟨i,hi⟩ := u.support
  obtain ⟨j,hj⟩ := v.support
  apply h
  rw [u.only (fun k hk => g k j hk hj),v.only (fun k hk => (g i k hi hk).symm),g i j hi hj]

theorem choose_groups (p : I → Mix V) {i j : I} {a : V → ℝ}
    (h : (p i).mean a ≠ (p j).mean a) :
    ∃ f : I → V, f i ≠ f j ∧ ∀ k, 0 < (p k).w (f k) := by
  classical
  obtain ⟨v,w,hv,hw,ne⟩ := distinct _ _ h
  choose g hg using (fun k => (p k).support)
  have diff : j ≠ i := by rintro rfl; exact h rfl
  refine ⟨fun k => if k=i then v else if k=j then w else g k,by simpa [diff] using ne,?_⟩
  intro k
  dsimp only
  split
  · subst k; exact hv
  split
  · subst k; exact hw
  exact hg k

/-- T indexes a common full-measure set carrying every conditional label.
An admissible displacement for label k yields vertex noise scores z.
Actual winners use the same inequality as those possible displacements. -/
structure Marks (V I T : Type*) [Fintype V] where
  p : I → Mix V
  m : T → V → ℝ
  y : T → I → ℝ
  overlap : ∀ k t, ∃ z : V → ℝ, ∀ i, z i + m t i ≤ (p k).mean z + y t k
  sign : ∀ k, (∀ t, (p k).mean (m t) ≤ y t k) → ∀ t, (p k).mean (m t) = y t k

namespace Marks
variable {T : Type*} (M : Marks V I T)

theorem equality (k : I) (t : T) : (M.p k).mean (M.m t) = M.y t k := by
  apply M.sign k _ t
  intro u
  obtain ⟨z,h⟩ := M.overlap k u
  have ht := (M.p k).le (a:=z+M.m u) h
  rw [Mix.add] at ht
  exact le_of_add_le_add_left ht

theorem retained {v : V} {k : I} (hv : 0 < (M.p k).w v)
    {t : T} {z : V → ℝ} (h : ∀ i, z i + M.m t i ≤ (M.p k).mean z + M.y t k) :
    ∀ i, z i + M.m t i ≤ z v + M.m t v := by
  have e := (M.p k).tie (a:=z+M.m t) h (by rw [Mix.add,M.equality]) hv
  exact fun i => (h i).trans e.symm.le

theorem separate {i j : I} {a : V → ℝ} (h : (M.p i).mean a ≠ (M.p j).mean a)
    (u : V → V → ℝ) (expose : ∀ v w, w ≠ v → 1 ≤ u v v-u v w) :
    ∃ f : I → V, f i ≠ f j ∧ (∀ k, 0 < (M.p k).w (f k)) ∧
    ∀ (k : I) (t : T) (z : V → ℝ), (∀ v, z v + M.m t v ≤ (M.p k).mean z + M.y t k) →
      ∀ w, w ≠ f k → ∀ ε : ℝ, 0 < ε →
        ε ≤ (z (f k) + M.m t (f k) + ε*u (f k) (f k)) - (z w + M.m t w + ε*u (f k) w) := by
  obtain ⟨f,ne,s⟩ := choose_groups _ h
  refine ⟨f,ne,s,?_⟩
  intro k t z hw w hn ε hε
  linarith [(M.retained (s k) hw w),mul_le_mul_of_nonneg_left (expose _ _ hn) hε.le]

end Marks
end MNL.Split
#print axioms MNL.Split.distinct
#print axioms MNL.Split.choose_groups
#print axioms MNL.Split.Marks.equality
#print axioms MNL.Split.Marks.retained
#print axioms MNL.Split.Marks.separate
