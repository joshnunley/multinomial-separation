import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.SmoothApprox

/-! **There is no smooth retraction of a ball onto its sphere.** The volume argument of Milnor and
Rogers: the maps `x + t h x` are bijections of the ball for small `t`, so the integral of their
Jacobian is constant there. It is a polynomial in `t`, hence constant, but at `t = 1` it vanishes. -/

open MeasureTheory Set Metric Real
open scoped Topology NNReal RealInnerProductSpace

noncomputable section
namespace Ball

variable {ι : Type*} [Fintype ι]

local notation "V" => EuclideanSpace ℝ ι

/-- The determinant of `1 + t A` at any `t` is a fixed combination of its values at finitely many nodes. -/
theorem det_nodes (T : Finset ℝ) (hT : Fintype.card ι < T.card) (A : V →L[ℝ] V) :
    (ContinuousLinearMap.id ℝ V + A).det =
      ∑ t ∈ T, (Lagrange.basis T id t).eval 1 * (ContinuousLinearMap.id ℝ V + t • A).det := by
  classical
  let b := (EuclideanSpace.basisFun ι ℝ).toBasis
  let M := LinearMap.toMatrix b b (A : V →ₗ[ℝ] V)
  let p : Polynomial ℝ := Matrix.det ((Polynomial.X : Polynomial ℝ) • M.map Polynomial.C + (1 : Matrix ι ι ℝ).map Polynomial.C)
  have hp : ∀ t : ℝ, p.eval t = (ContinuousLinearMap.id ℝ V + t • A).det := fun t => by
    change (Polynomial.evalRingHom t) (Matrix.det _) = LinearMap.det ((ContinuousLinearMap.id ℝ V + t • A : V →L[ℝ] V) : V →ₗ[ℝ] V)
    rw [← LinearMap.det_toMatrix b, RingHom.map_det]
    congr 1
    have e : ((ContinuousLinearMap.id ℝ V + t • A : V →L[ℝ] V) : V →ₗ[ℝ] V) = LinearMap.id + t • (A : V →ₗ[ℝ] V) := rfl
    have e2 : LinearMap.toMatrix b b (LinearMap.id + t • (A : V →ₗ[ℝ] V)) = 1 + t • M := by
      rw [map_add (LinearMap.toMatrix b b), map_smul (LinearMap.toMatrix b b), LinearMap.toMatrix_id]
    rw [e, e2]
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
      Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, M]
    ring
  have deg : p.degree < T.card := by
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    exact_mod_cast (Polynomial.natDegree_det_X_add_C_le M 1).trans_lt hT
  have key := Lagrange.eq_interpolate (s := T) (v := id) (Set.injOn_id _) deg
  have := congrArg (Polynomial.eval 1) key
  rw [hp 1, one_smul] at this
  rw [this, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
  simp only [id]
  rw [hp t]

theorem det_pos {A : V →L[ℝ] V} (h : ‖A‖ < 1) : 0 < (ContinuousLinearMap.id ℝ V + A).det := by
  have c : Continuous fun s : ℝ => (ContinuousLinearMap.id ℝ V + s • A).det :=
    ContinuousLinearMap.continuous_det.comp (by fun_prop)
  have ne : ∀ s ∈ Icc (0 : ℝ) 1, (ContinuousLinearMap.id ℝ V + s • A).det ≠ 0 := fun s hs h0 => by
    have : ¬Function.Injective (ContinuousLinearMap.id ℝ V + s • A : V →L[ℝ] V) := fun inj => by
      have := LinearMap.ker_eq_bot.2 inj
      exact (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne' this
    refine this ((injective_iff_map_eq_zero _).2 fun x hx => ?_)
    by_contra x0
    have hx : x + s • A x = 0 := hx
    have h1 : ‖x‖ = ‖s • A x‖ := (congrArg norm (eq_neg_of_add_eq_zero_left hx)).trans (norm_neg _)
    rw [norm_smul, Real.norm_of_nonneg hs.1] at h1
    have h2 := A.le_opNorm x
    have h3 : 0 < ‖x‖ := norm_pos_iff.2 x0
    have h4 : s * ‖A x‖ ≤ 1 * ‖A x‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
    nlinarith
  by_contra hneg
  have h1 : (ContinuousLinearMap.id ℝ V + (1 : ℝ) • A).det ≤ 0 := by rw [one_smul]; exact not_lt.1 hneg
  have h0 : (0 : ℝ) ≤ (ContinuousLinearMap.id ℝ V + (0 : ℝ) • A).det := by
    have e0 : ContinuousLinearMap.id ℝ V + (0 : ℝ) • A = ContinuousLinearMap.id ℝ V := by
      ext1 x; simp
    rw [e0]
    have : (ContinuousLinearMap.id ℝ V).det = 1 := LinearMap.det_id
    rw [this]; exact zero_le_one
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc' (zero_le_one' ℝ) c.continuousOn ⟨h1, h0⟩
  exact ne s hs e

/-- A smooth map near the ball that fixes the sphere takes some value inside the ball. -/
theorem no_retraction {r : V → V} {U : Set V} (hU : IsOpen U) (hB : closedBall 0 1 ⊆ U) (hr : ContDiffOn ℝ 1 r U)
    (one : ∀ x ∈ closedBall (0 : V) 1, ‖r x‖ = 1) (fix : ∀ x, ‖x‖ = 1 → r x = x) : False := by
  classical
  let B : Set V := closedBall 0 1
  have kB : IsCompact B := isCompact_closedBall 0 1
  have cB : Convex ℝ B := convex_closedBall 0 1
  let D : V → V →L[ℝ] V := fun x => fderiv ℝ r x - ContinuousLinearMap.id ℝ V
  let h : V → V := fun x => r x - x
  have dr : ∀ x ∈ B, HasFDerivAt r (fderiv ℝ r x) x := fun x hx =>
    ((hr.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hB hx))).hasFDerivAt
  have dh : ∀ x ∈ B, HasFDerivAt h (D x) x := fun x hx => (dr x hx).sub (hasFDerivAt_id x)
  have cD : ContinuousOn D B :=
    ((hr.continuousOn_fderiv_of_isOpen hU le_rfl).mono hB).sub continuousOn_const
  obtain ⟨C, hC⟩ := kB.exists_bound_of_continuousOn cD
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp [B]))
  have lipB : ∀ x ∈ B, ∀ y ∈ B, ‖h y - h x‖ ≤ C * ‖y - x‖ := fun x hx y hy =>
    cB.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun z hz => (dh z hz).hasFDerivWithinAt) hC hx hy
  have h0 : ∀ x, ‖x‖ = 1 → h x = 0 := fun x hx => by simp only [h, fix x hx, sub_self]
  -- the extension by zero
  let e : V → V := fun x => if ‖x‖ ≤ 1 then h x else 0
  have mem : ∀ x : V, x ∈ B ↔ ‖x‖ ≤ 1 := fun x => by simp [B]
  have cross : ∀ x y : V, ‖x‖ ≤ 1 → ¬‖y‖ ≤ 1 → ‖h x‖ ≤ C * ‖x - y‖ := fun x y hx hy => by
    have c : Continuous fun s : ℝ => ‖x + s • (y - x)‖ := by fun_prop
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc (zero_le_one' ℝ) c.continuousOn
      (show (1 : ℝ) ∈ Icc _ _ from ⟨by simpa using hx, by simpa using (not_le.1 hy).le⟩)
    have e : ‖x + s • (y - x)‖ = 1 := e
    have h1 := lipB (x + s • (y - x)) ((mem _).2 e.le) x ((mem _).2 hx)
    rw [h0 _ e, sub_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ C0)
    have : x - (x + s • (y - x)) = s • (x - y) := by rw [smul_sub, smul_sub]; abel
    rw [this, norm_smul, Real.norm_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2
  have lipe : ∀ x y, ‖e x - e y‖ ≤ C * ‖x - y‖ := fun x y => by
    by_cases hx : ‖x‖ ≤ 1 <;> by_cases hy : ‖y‖ ≤ 1 <;> simp only [e, hx, hy, if_true, if_false]
    · exact lipB y ((mem _).2 hy) x ((mem _).2 hx)
    · rw [sub_zero]; exact cross x y hx hy
    · rw [zero_sub, norm_neg, norm_sub_rev x]; exact cross y x hy hx
    · rw [sub_zero, norm_zero]; positivity
  -- small times
  have small : ∀ t ∈ Ioo (0 : ℝ) (1 / (C + 1)), ∫ x in B, (ContinuousLinearMap.id ℝ V + t • D x).det = volume.real B := by
    intro t ht
    have tC : t * C < 1 := by
      have := ht.2
      rw [lt_div_iff₀ (by positivity)] at this
      nlinarith [ht.1]
    have t1 : t < 1 := lt_of_lt_of_le ht.2 (by rw [div_le_one (by positivity)]; linarith)
    let g : V → V := fun x => x + t • h x
    have dg : ∀ x ∈ B, HasFDerivWithinAt g (ContinuousLinearMap.id ℝ V + t • D x) B x := fun x hx =>
      ((hasFDerivAt_id x).add ((dh x hx).const_smul t)).hasFDerivWithinAt
    have inj : InjOn g B := fun x hx y hy hxy => by
      have h1 : x - y = t • (h y - h x) := by
        have : x + t • h x = y + t • h y := hxy
        rw [smul_sub]
        have h2 := congrArg (fun z => z - y - t • h x) this
        rw [show x + t • h x - y - t • h x = x - y by abel, show y + t • h y - y - t • h x = t • h y - t • h x by abel] at h2
        exact h2
      have h2 := congrArg norm h1
      rw [norm_smul, Real.norm_of_nonneg ht.1.le] at h2
      have h3 := mul_le_mul_of_nonneg_left (lipB x hx y hy) ht.1.le
      rw [norm_sub_rev y x] at h3
      by_contra hne
      have h4 : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      nlinarith
    have img : g '' B = B := by
      refine Subset.antisymm ?_ fun y hy => ?_
      · rintro _ ⟨x, hx, rfl⟩
        rw [mem] at hx ⊢
        have e : g x = (1 - t) • x + t • r x := by
          simp only [g, h, smul_sub, sub_smul, one_smul]; abel
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1.le, Real.norm_of_nonneg (by linarith), one x ((mem _).2 hx)]
        nlinarith
      · have lipF : LipschitzWith ⟨t * C, mul_nonneg ht.1.le C0⟩ fun x => y - t • e x :=
          LipschitzWith.of_dist_le_mul fun a b => by
            rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.1.le,
              norm_sub_rev (e b)]
            have := mul_le_mul_of_nonneg_left (lipe a b) ht.1.le
            calc _ ≤ t * (C * ‖a - b‖) := this
              _ = _ := by rw [← mul_assoc]; rfl
        have con : ContractingWith ⟨t * C, mul_nonneg ht.1.le C0⟩ fun x => y - t • e x :=
          ⟨by exact_mod_cast tC, lipF⟩
        have hfix : y - t • e (con.fixedPoint _) = con.fixedPoint _ := con.fixedPoint_isFixedPt
        generalize con.fixedPoint _ = x at hfix
        by_cases hx : ‖x‖ ≤ 1
        · refine ⟨x, (mem _).2 hx, ?_⟩
          simp only [e, hx, if_true] at hfix
          change x + t • h x = y
          exact (sub_eq_iff_eq_add.1 hfix).symm
        · simp only [e, hx, if_false, smul_zero, sub_zero] at hfix
          exact absurd ((mem y).1 hy) (hfix ▸ hx)
    have vol := integral_image_eq_integral_abs_det_fderiv_smul volume isClosed_closedBall.measurableSet dg inj (fun _ => (1 : ℝ))
    change ∫ _ in g '' B, (1 : ℝ) = _ at vol
    rw [img, setIntegral_const, smul_eq_mul, mul_one] at vol
    rw [vol]
    refine setIntegral_congr_fun isClosed_closedBall.measurableSet fun x hx => ?_
    have : ‖t • D x‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hC x hx) ht.1.le) tC
    simp only [smul_eq_mul, mul_one]
    exact (abs_of_pos (det_pos this)).symm
  -- time one
  have zero : ∀ x ∈ ball (0 : V) 1, (ContinuousLinearMap.id ℝ V + D x).det = 0 := fun x hx => by
    have e : ContinuousLinearMap.id ℝ V + D x = fderiv ℝ r x := by simp only [D]; abel
    rw [e]
    by_contra hdet
    have hxB : x ∈ B := ball_subset_closedBall hx
    have orth : ∀ v, ⟪r x, fderiv ℝ r x v⟫ = 0 := fun v => by
      have h1 := (dr x hxB).norm_sq
      have h2 : HasFDerivAt (fun x => ‖r x‖ ^ 2) (0 : V →L[ℝ] ℝ) x := by
        refine (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy
        rw [one y (ball_subset_closedBall hy), one_pow]
      have := congrArg (fun φ : V →L[ℝ] ℝ => φ v) (h1.unique h2)
      have h3 : (2 : ℕ) • ⟪r x, fderiv ℝ r x v⟫ = 0 := this
      rw [two_nsmul] at h3
      linarith
    have surj : Function.Surjective (fderiv ℝ r x) :=
      ((LinearMap.isUnit_iff_isUnit_det (fderiv ℝ r x : V →ₗ[ℝ] V)).2 (isUnit_iff_ne_zero.2 hdet) |>
        (Module.End.isUnit_iff _).1).2
    obtain ⟨v, hv⟩ := surj (r x)
    have h3 := orth v
    rw [hv, real_inner_self_eq_norm_sq, one x hxB] at h3
    norm_num at h3
  obtain ⟨T, hT, hTc⟩ := (Ioo_infinite (show (0 : ℝ) < 1 / (C + 1) by positivity)).exists_subset_card_eq (Fintype.card ι + 1)
  have lt : Fintype.card ι < T.card := by omega
  have int : ∀ t : ℝ, IntegrableOn (fun x => (ContinuousLinearMap.id ℝ V + t • D x).det) B := fun t =>
    (ContinuousLinearMap.continuous_det.comp_continuousOn (continuousOn_const.add (cD.const_smul t))).integrableOn_compact kB
  have total : ∫ x in B, (ContinuousLinearMap.id ℝ V + D x).det = volume.real B := by
    have e : (fun x => (ContinuousLinearMap.id ℝ V + D x).det) = fun x => ∑ t ∈ T, (Lagrange.basis T id t).eval 1 *
        (ContinuousLinearMap.id ℝ V + t • D x).det := by
      funext x; exact det_nodes T lt (D x)
    rw [e, integral_finsetSum _ fun t _ => (int t).const_mul _]
    simp only [integral_const_mul]
    rw [Finset.sum_congr rfl fun t ht => by rw [small t (hT ht)], ← Finset.sum_mul]
    have : ∑ t ∈ T, (Lagrange.basis T id t).eval 1 = 1 := by
      have := congrArg (Polynomial.eval 1) (Lagrange.sum_basis (s := T) (v := id) (Set.injOn_id _)
        (Finset.card_pos.1 (by omega)))
      rwa [Polynomial.eval_finsetSum, Polynomial.eval_one] at this
    rw [this, one_mul]
  have vanish : ∫ x in B, (ContinuousLinearMap.id ℝ V + D x).det = 0 := by
    have : B =ᵐ[volume] ball (0 : V) 1 := by
      refine (ae_eq_of_subset_of_measure_ge ball_subset_closedBall ?_ isOpen_ball.measurableSet.nullMeasurableSet
        (measure_closedBall_lt_top (x := (0 : V)) (r := 1)).ne).symm
      have h1 : closedBall (0 : V) 1 ⊆ ball 0 1 ∪ sphere 0 1 := (ball_union_sphere (x := (0 : V)) (ε := 1)).ge
      refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
      rw [Measure.addHaar_sphere_of_ne_zero volume (0 : V) one_ne_zero, add_zero]
    rw [setIntegral_congr_set this]
    exact (setIntegral_congr_fun isOpen_ball.measurableSet zero).trans (by simp)
  have pos : 0 < volume.real B := by
    refine ENNReal.toReal_pos (measure_closedBall_pos volume 0 one_pos).ne' (measure_closedBall_lt_top).ne
  linarith

end Ball
