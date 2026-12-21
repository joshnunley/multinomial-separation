import Mathlib.Data.Setoid.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-! A partition is ordered by refinement. A smaller setoid keeps
strictly fewer ties. -/
noncomputable section
namespace MNL
variable {I : Type*}

def Splits (p : Setoid I) (i j : I) : Prop := ¬ p.r i j

/-- Weak d i j means existence of a normalized zero-margin population
witness at d with positive noise variance on the specified contrast. -/
structure Threshold (I : Type*) where
  price : Setoid I → ℝ
  weak : ℝ → I → I → Prop
  whole : price ⊤ = 0
  lower : ∀ p, 0 ≤ price p
  binary : ∀ i j : I, i ≠ j → ∃ p, Splits p i j ∧ price p ≤ 1/2
  refine : ∀ p q, price (p ⊓ q) ≤ max (price p) (price q)
  repeat_scores : ∀ p d i j, price p < d → Splits p i j → weak d i j
  retain : ∀ d i j, weak d i j → ∃ p, Splits p i j ∧ price p ≤ d

namespace Threshold
variable (T : Threshold I)

def tau (i j : I) := sInf {d | T.weak d i j}

theorem le_split {p : Setoid I} {i j} (s : Splits p i j) :
    T.tau i j ≤ T.price p := by
  have lower : BddBelow {d | T.weak d i j} := by
    refine ⟨0,?_⟩
    intro d h
    obtain ⟨q,_,g⟩ := T.retain d i j h
    exact (T.lower q).trans g
  by_contra! gt
  obtain ⟨d,h,g⟩ := exists_between gt
  exact (not_lt_of_ge (csInf_le lower (show d ∈ {u | T.weak u i j} from T.repeat_scores p d i j h s))) g

theorem tau_le {i j} (ne : i ≠ j) : T.tau i j ≤ 1/2 := by
  obtain ⟨_,a,b⟩ := T.binary i j ne
  exact (T.le_split a).trans b

theorem above {i j} (ne : i ≠ j) {d} (h : T.tau i j < d) :
    ∃ p, Splits p i j ∧ T.price p < d := by
  obtain ⟨p,a,b⟩ := T.binary i j ne
  have e : {u | T.weak u i j}.Nonempty :=
    ⟨1,T.repeat_scores p 1 i j (by linarith) a⟩
  by_contra! hn
  apply (not_lt_of_ge _ h)
  apply le_csInf e
  intro u hu
  obtain ⟨q,f,g⟩ := T.retain u i j hu
  exact (hn q f).trans g

theorem collect {d} (hd : 0 < d) (s : Finset (I × I)) :
    ∃ p, T.price p < d ∧ ∀ a ∈ s, a.1 ≠ a.2 → T.tau a.1 a.2 < d → Splits p a.1 a.2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤, by rwa [T.whole], by simp⟩
  | @insert a s _ ih =>
    obtain ⟨p,hp,h⟩ := ih
    by_cases g : a.1 ≠ a.2 ∧ T.tau a.1 a.2 < d
    · obtain ⟨q,hq,hq'⟩ := T.above g.1 g.2
      refine ⟨p ⊓ q,lt_of_le_of_lt (T.refine p q) (max_lt hp hq'),?_⟩
      intro b hb n u r
      rcases Finset.mem_insert.mp hb with rfl|t
      · exact hq r.2
      exact h b t n u r.1
    refine ⟨p,hp,?_⟩
    intro b hb n u
    rcases Finset.mem_insert.mp hb with rfl|t
    · exact (g ⟨n,u⟩).elim
    exact h b t n u

end Threshold
end MNL
#print axioms MNL.Threshold.le_split
#print axioms MNL.Threshold.tau_le
#print axioms MNL.Threshold.above
#print axioms MNL.Threshold.collect
