import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! Scalar prediction prices. All control variables here are real numbers.
The split identity is pointwise in the orthogonal innovation. -/
noncomputable section
namespace Band
open Finset

/-- Share one innovation across a nonempty set of future dates. -/
theorem split_identity {ι : Type*} (s : Finset ι) (c v : ι → ℝ) (p x : ℝ)
    (hc : ∀ i ∈ s, 0 < c i) (h : p * ∑ i ∈ s, c i = 1)
    (hx : ∑ i ∈ s, v i = x) :
    (∑ i ∈ s, v i ^ 2 / c i) - p * x ^ 2 =
     ∑ i ∈ s, (v i - p * c i * x) ^ 2 / c i := by
  have step (i : ι) (hi : i ∈ s) :
      (v i - p * c i * x) ^ 2 / c i =
       v i ^ 2 / c i - 2 * p * x * v i + p ^ 2 * x ^ 2 * c i := by
    have := (hc i hi).ne'
    field_simp
    ring
  rw [sum_congr rfl step, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, ← mul_sum, hx]
  linear_combination -p * x ^ 2 * h

theorem split_minimum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (p x : ℝ)
    (hc : ∀ i ∈ s, 0 < c i) (h : p * ∑ i ∈ s, c i = 1) :
    IsLeast {y : ℝ | ∃ v : ι → ℝ, ∑ i ∈ s, v i = x ∧
                    y = ∑ i ∈ s, v i ^ 2 / c i} (p * x ^ 2) := by
  constructor
  · refine ⟨fun i => p * c i * x, ?_, ?_⟩
    · rw [← sum_mul, ← mul_sum, h, one_mul]
    · have hx : ∑ i ∈ s, p * c i * x = x := by
        rw [← sum_mul, ← mul_sum, h, one_mul]
      have e := split_identity s c (fun i => p * c i * x) p x hc h hx
      simp at e
      linarith
  · rintro _ ⟨v,hv,rfl⟩
    apply sub_nonneg.mp
    rw [split_identity s c v p x hc h hv]
    exact sum_nonneg fun i hi => div_nonneg (sq_nonneg _) (hc i hi).le

/-- Variational form of the weighted harmonic mean, including attainment. -/
theorem harmonic {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) (ht' : t < 1) :
    IsLeast (Set.range (fun v : ℝ => a * v^2 / t + b * (1-v)^2 / (1-t)))
      (1 / (t/a + (1-t)/b)) := by
  let d := t/a + (1-t)/b
  have hu : 0 < 1 - t := by linarith
  have hd : 0 < d := by dsimp [d]; positivity
  have e (v : ℝ) :
      a * v^2 / t + b * (1-v)^2 / (1-t) - 1/d =
      (a/t + b/(1-t)) * (v - t/a/d)^2 := by
    dsimp [d]
    have hn : t/a + (1-t)/b ≠ 0 := hd.ne'
    field_simp
    ring
  constructor
  · refine ⟨t/a/d, sub_eq_zero.mp ?_⟩
    rw [e, sub_self, sq, zero_mul, mul_zero]
  · rintro _ ⟨v,rfl⟩
    apply sub_nonneg.mp
    rw [e]
    positivity
end Band
