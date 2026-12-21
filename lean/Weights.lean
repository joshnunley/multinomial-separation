import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Weighted tied winners. The scalar aᵢ is a noise score with
an arbitrary displacement fixed. mᵢ is the mark score. -/
noncomputable section
namespace MNL.Split
open Finset
variable {V : Type*} [Fintype V]

structure Mix (V : Type*) [Fintype V] where
  w : V → ℝ
  pos : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1

namespace Mix
variable (p : Mix V)
def mean (a : V → ℝ) := ∑ i, p.w i*a i

theorem support : ∃ i, 0 < p.w i := by
  by_contra! h
  have := Finset.sum_nonpos (s:=Finset.univ) (fun i _ => h i)
  rw [p.mass] at this
  linarith

theorem le {a : V → ℝ} {c : ℝ} (h : ∀ i, a i ≤ c) : p.mean a ≤ c := by
  calc
    p.mean a ≤ ∑ i, p.w i*c := Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (h i) (p.pos i))
    _ = c := by rw [← sum_mul,p.mass,one_mul]

theorem tie {a : V → ℝ} {c : ℝ} (h : ∀ i, a i ≤ c) (e : p.mean a = c)
    {j : V} (hj : 0 < p.w j) : a j = c := by
  by_contra ne
  have small : p.mean a < ∑ i, p.w i*c :=
    Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (p.pos i))
      ⟨j,mem_univ _,mul_lt_mul_of_pos_left (lt_of_le_of_ne (h j) ne) hj⟩
  rw [e,← sum_mul,p.mass,one_mul] at small
  exact (lt_irrefl _) small

theorem add (a b : V → ℝ) : p.mean (a+b) = p.mean a + p.mean b := by
  simp [mean,mul_add,sum_add_distrib]

theorem only {a : V → ℝ} {j : V} (h : ∀ i, 0 < p.w i → i = j) :
    p.mean a = a j := by
  have e (i : V) : p.w i*a i = p.w i*a j := by
    rcases (p.pos i).eq_or_lt with hi|hi
    · simp [← hi]
    rw [h i hi]
  simp only [mean,e,← sum_mul,p.mass,one_mul]

end Mix
end MNL.Split
#print axioms MNL.Split.Mix.support
#print axioms MNL.Split.Mix.le
#print axioms MNL.Split.Mix.tie
#print axioms MNL.Split.Mix.add
#print axioms MNL.Split.Mix.only
