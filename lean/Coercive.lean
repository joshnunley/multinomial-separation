import Softmax
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fintype.Prod

/-! A finite block of observed rows. D is the space of centered
coefficients. The use of relative logits avoids a choice of basis. -/
noncomputable section
namespace MNL.Block
open Metric
variable {R I D : Type*} [Fintype R] [Fintype I] [Nonempty R] [Nonempty I]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
variable (X : R → I → D →ₗ[ℝ] ℝ) (l : R → I)
def gap (a : R × I) (x : D) := X a.1 a.2 x - X a.1 (l a.1) x
def worst (x : D) := Finset.univ.sup' Finset.univ_nonempty (fun a => gap X l a x)
def risk (x : D) := ∑ j, loss (fun i => X j i x) (l j)

omit [Nonempty I] [Nonempty R] [Fintype R] [FiniteDimensional ℝ D] in
theorem positive (x : D) (j : R) : 0 ≤ loss (fun i => X j i x) (l j) := by
  simpa only [sub_self] using true_gap (fun i => X j i x) (l j) (l j)

omit [Nonempty I] [Nonempty R] [FiniteDimensional ℝ D] in
theorem below (x : D) (a : R × I) : gap X l a x ≤ risk X l x :=
  (true_gap (fun i => X a.1 i x) (l a.1) a.2).trans
    (Finset.single_le_sum (f:=fun j => loss (fun i => X j i x) (l j))
      (fun j _ => positive X l x j) (Finset.mem_univ _))

theorem cont_worst : Continuous (worst X l) := by
  have c : Continuous (Finset.univ.sup' Finset.univ_nonempty (gap X l)) :=
    Continuous.finset_sup' _ (fun _ _ =>
      (LinearMap.continuous_of_finiteDimensional _).sub
        (LinearMap.continuous_of_finiteDimensional _))
  have eq : worst X l = Finset.univ.sup' Finset.univ_nonempty (gap X l) := by
    ext x
    simp only [worst, Finset.sup'_apply]
  rwa [eq]

omit [Nonempty I] [Nonempty R] in
theorem cont_risk : Continuous (risk X l) := by
  apply continuous_finsetSum
  intro j _
  apply Continuous.log _ (fun x => (normal_pos (fun i => X j i x) (l j) (Finset.mem_univ _)).ne')
  apply continuous_finsetSum
  intro i _
  exact ((X j i).continuous_of_finiteDimensional.sub
    (X j (l j)).continuous_of_finiteDimensional).rexp

def NoWeak := ∀ x : D, x ≠ 0 → ∃ a, 0 < gap X l a x

theorem coercive (h : NoWeak X l) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c*‖x‖ ≤ risk X l x := by
  rcases subsingleton_or_nontrivial D with z|z
  · exact ⟨1,one_pos,fun x => by
      rw [Subsingleton.elim x 0,norm_zero,mul_zero]
      exact Finset.sum_nonneg (fun i _ => positive X l 0 i)⟩
  obtain ⟨w,hw,hw'⟩ := (isCompact_sphere (0 : D) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) (cont_worst X l).continuousOn
  have wn : w ≠ 0 := by rintro rfl; simp at hw
  obtain ⟨a,ha⟩ := h _ wn
  refine ⟨_,ha,fun x => ?_⟩
  by_cases hx : x = 0
  · rw [hx,norm_zero,mul_zero]
    exact Finset.sum_nonneg (fun i _ => positive X l 0 i)
  let y := ‖x‖⁻¹ • x
  have hn := norm_pos_iff.mpr hx
  have hy : y ∈ sphere (0 : D) 1 := by
    rw [mem_sphere,dist_zero_right]
    simp [y,norm_smul,hn.ne']
  obtain ⟨b,_,hb⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => gap X l i y)
  have hc : gap X l a w ≤ gap X l b y := by
    rw [← hb]
    exact le_trans (Finset.le_sup' (fun i => gap X l i w) (Finset.mem_univ a)) (hw' hy)
  refine le_trans (mul_le_mul_of_nonneg_right hc hn.le) ?_
  have he : gap X l b y * ‖x‖ = gap X l b x := by
    simp only [gap,y,map_smul,smul_eq_mul]
    field_simp
  rw [he]
  exact below X l x b

theorem attained (h : NoWeak X l) : ∃ x, ∀ z, risk X l x ≤ risk X l z := by
  obtain ⟨c,hc,g⟩ := coercive X l h
  let a := risk X l 0 / c
  have ha : 0 ≤ a := div_nonneg (Finset.sum_nonneg fun i _ => positive X l 0 i) hc.le
  obtain ⟨x,_,minx⟩ := (isCompact_closedBall (0 : D) a).exists_isMinOn
    (Metric.nonempty_closedBall.mpr ha) (cont_risk X l).continuousOn
  refine ⟨x,fun z => ?_⟩
  by_cases h : z ∈ closedBall (0 : D) a
  · exact minx h
  rw [mem_closedBall,dist_zero_right,not_le] at h
  apply le_trans (minx (Metric.mem_closedBall_self ha))
  exact ((div_lt_iff₀' hc).mp h).le.trans (g z)

end MNL.Block
#print axioms MNL.Block.positive
#print axioms MNL.Block.below
#print axioms MNL.Block.cont_worst
#print axioms MNL.Block.cont_risk
#print axioms MNL.Block.coercive
#print axioms MNL.Block.attained
