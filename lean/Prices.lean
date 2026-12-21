import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith

/-! The cone is the PSD cone, and tr is the trace on symmetric matrices.
Convexity belongs to the set of upper bounds, not to the displacement moments.
This uses the same separation method as the author's multiclass margins companion. -/
noncomputable section
namespace MNL
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Upper (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  feasible : Set E
  cone : Set E
  tr : E →L[ℝ] ℝ
  bounded : feasible ⊆ cone
  strict : ∀ y ∈ cone, y ≠ 0 → 0 < tr y
  witness : feasible.Nonempty
  convex : Convex ℝ feasible
  closed : IsClosed feasible
  monotone : ∀ x ∈ feasible, ∀ y ∈ cone, ∀ t : ℝ, 0 ≤ t → x + t • y ∈ feasible

namespace Upper
variable (A : Upper E)
def tests (B : E) := ∀ g : E →L[ℝ] ℝ, (∀ y ∈ A.cone, y ≠ 0 → 0 < g y) →
    ∃ x ∈ A.feasible, g x ≤ g B

theorem dual {f : E →L[ℝ] ℝ} {u : ℝ}
    (sep : ∀ z ∈ A.feasible, u < f z) : ∀ y ∈ A.cone, 0 ≤ f y := by
  intro y hy
  obtain ⟨x,hx⟩ := A.witness
  have aux (a : ℝ) (ha : 0 ≤ a) : u < f x + a*f y := by
    simpa using sep _ (A.monotone _ hx _ hy _ ha)
  by_contra! h
  have hn := neg_pos.mpr h
  have hs := aux _ (div_nonneg (sub_nonneg.mpr (sep _ hx).le) hn.le)
  linarith [div_mul_cancel₀ (f x-u) hn.ne']

theorem perturb {B : E} {f : E →L[ℝ] ℝ} {u : ℝ}
    (h : f B < u) (sep : ∀ z ∈ A.feasible, u < f z) :
    ¬ A.tests B := by
  intro ht
  let a := (u - f B) / (|A.tr B|+1)
  have ha : 0 < a := div_pos (sub_pos.mpr h) (by positivity)
  have he : a * (|A.tr B|+1) = u - f B := div_mul_cancel₀ _ (by positivity)
  obtain ⟨x,hx,e⟩ := ht (f + a • A.tr) (by
    intro y hy hn
    exact add_pos_of_nonneg_of_pos (A.dual sep _ hy) (mul_pos ha (A.strict _ hy hn)))
  change f x + a * A.tr x ≤ f B + a * A.tr B at e
  have hx' : 0 ≤ A.tr x := by
    by_cases zero : x = 0
    · simp [zero]
    exact (A.strict _ (A.bounded hx) zero).le
  have hc := mul_le_mul_of_nonneg_left (le_abs_self (A.tr B)) ha.le
  linarith [mul_nonneg ha.le hx',sep _ hx]

theorem joint {B : E} : B ∈ A.feasible ↔ A.tests B := by
  refine ⟨fun h _ _ => ⟨_,h,le_rfl⟩,fun tests => ?_⟩
  by_contra bad
  obtain ⟨f,u,h,sep⟩ :=
    geometric_hahn_banach_point_closed A.convex A.closed bad
  exact A.perturb h sep tests

end Upper
end MNL

#print axioms MNL.Upper.dual
#print axioms MNL.Upper.perturb
#print axioms MNL.Upper.joint
