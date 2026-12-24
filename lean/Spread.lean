import Reached
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! **Orthonormal columns with bounded scores.** The longest vector with all scores at most one in absolute value has at least
as many scores of size one as the dimension, so after normalization all its scores are small. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure Module
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

theorem spread_vector {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} (f : Fin n → E →ₗ[ℝ] ℝ) {Λ : ℝ} (Λ0 : 0 ≤ Λ)
    (h : ∀ x, ∑ i, f i x ^ 2 ≤ Λ * ‖x‖ ^ 2) (pos : 0 < finrank ℝ E) : ∃ v : E, ‖v‖ = 1 ∧ ∀ i, f i v ^ 2 * finrank ℝ E ≤ Λ := by
  by_cases ker : ∃ v : E, v ≠ 0 ∧ ∀ i, f i v = 0
  · obtain ⟨v, v0, hv⟩ := ker
    refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm v0, fun i => ?_⟩
    rw [map_smul, hv i, smul_zero]
    simpa using Λ0
  push Not at ker
  have cf : ∀ i, Continuous (f i) := fun i => LinearMap.continuous_of_finiteDimensional _
  have inj : LinearMap.ker (LinearMap.pi f) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    by_contra v0
    obtain ⟨i, hi⟩ := ker v v0
    exact hi (congrFun (LinearMap.mem_ker.1 hv) i)
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith (LinearMap.pi f) inj
  let P : Set E := {x | ∀ i, |f i x| ≤ 1}
  have cP : IsClosed P := by
    have : P = ⋂ i, {x | |f i x| ≤ 1} := by ext x; simp [P]
    rw [this]
    exact isClosed_iInter fun i => isClosed_le (cf i).abs continuous_const
  have bP : Bornology.IsBounded P := by
    refine (Metric.isBounded_closedBall (x := (0 : E)) (r := K)).subset fun x hx => ?_
    have h1 := hK.le_mul_dist x 0
    have h2 : dist (LinearMap.pi f x) (LinearMap.pi f 0) ≤ 1 := by
      rw [map_zero, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => hx i
    rw [Metric.mem_closedBall]
    refine h1.trans ?_
    calc (K : ℝ) * dist (LinearMap.pi f x) (LinearMap.pi f 0) ≤ K * 1 := mul_le_mul_of_nonneg_left h2 K.2
      _ = K := mul_one _
  have pr : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨x, xP, hx⟩ := (Metric.isCompact_of_isClosed_isBounded cP bP).exists_isMaxOn ⟨0, fun i => by rw [map_zero, abs_zero]; exact zero_le_one⟩ continuous_norm.continuousOn
  let A := {i : Fin n // |f i x| = 1}
  have ia : LinearMap.ker (LinearMap.pi fun i : A => f i.1) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    have hv : ∀ i, |f i x| = 1 → f i v = 0 := fun i hi => congrFun (LinearMap.mem_ker.1 hv) ⟨i, hi⟩
    have ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i, |f i x + s * f i v| ≤ 1 ∧ |f i x - s * f i v| ≤ 1 := by
      refine eventually_all.2 fun i => ?_
      by_cases hi : |f i x| = 1
      · exact Eventually.of_forall fun s => by rw [hv i hi, mul_zero, add_zero, sub_zero]; exact ⟨hi.le, hi.le⟩
      · have lt : |f i x| < 1 := lt_of_le_of_ne (xP i) hi
        have c1 : Tendsto (fun s : ℝ => |f i x + s * f i v|) (𝓝 0) (𝓝 |f i x|) := by
          have := (by fun_prop : Continuous fun s : ℝ => |f i x + s * f i v|).tendsto 0
          simpa using this
        have c2 : Tendsto (fun s : ℝ => |f i x - s * f i v|) (𝓝 0) (𝓝 |f i x|) := by
          have := (by fun_prop : Continuous fun s : ℝ => |f i x - s * f i v|).tendsto 0
          simpa using this
        exact ((c1.eventually_le_const lt).and (c2.eventually_le_const lt)).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, h1, h2⟩ := (ev.and self_mem_nhdsWithin).exists
    have s0 : 0 < s := h2
    have m1 : ‖x + s • v‖ ≤ ‖x‖ := hx fun i => by rw [map_add, map_smul, smul_eq_mul]; exact (h1 i).1
    have m2 : ‖x - s • v‖ ≤ ‖x‖ := hx fun i => by rw [map_sub, map_smul, smul_eq_mul]; exact (h1 i).2
    have pl := parallelogram_law_with_norm ℝ x (s • v)
    have q1 := mul_self_le_mul_self (norm_nonneg _) m1
    have q2 := mul_self_le_mul_self (norm_nonneg _) m2
    have z : ‖s • v‖ = 0 := mul_self_eq_zero.1 (le_antisymm (by linarith) (mul_self_nonneg _))
    exact (smul_eq_zero.1 (norm_eq_zero.1 z)).resolve_left s0.ne'
  have dim : finrank ℝ E ≤ Fintype.card A := by
    have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 ia)
    rwa [finrank_fintype_fun_eq_card] at this
  have act : (Fintype.card A : ℝ) ≤ ∑ i, f i x ^ 2 := by
    have e : (Fintype.card A : ℝ) = ∑ i ∈ Finset.univ.filter fun i => |f i x| = 1, (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Fintype.card_subtype]
    rw [e]
    refine (Finset.sum_le_sum fun i hi => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => sq_nonneg (f i x))
    rw [← sq_abs, (Finset.mem_filter.1 hi).2, one_pow]
  have big : (finrank ℝ E : ℝ) ≤ Λ * ‖x‖ ^ 2 := (Nat.cast_le.2 dim).trans (act.trans (h x))
  have p1 : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 pos
  have x0 : x ≠ 0 := fun hz => by rw [hz, norm_zero] at big; norm_num at big; exact absurd pos (by omega)
  have n0 : 0 < ‖x‖ := norm_pos_iff.2 x0
  refine ⟨‖x‖⁻¹ • x, norm_smul_inv_norm x0, fun i => ?_⟩
  rw [map_smul, smul_eq_mul, mul_pow, inv_pow]
  have k1 : f i x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (xP i)
  rw [mul_assoc, inv_mul_le_iff₀ (pow_pos n0 2)]
  calc f i x ^ 2 * finrank ℝ E ≤ 1 * finrank ℝ E := mul_le_mul_of_nonneg_right k1 p1.le
    _ ≤ ‖x‖ ^ 2 * Λ := by rw [one_mul, mul_comm]; exact big

theorem spread_frame {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} (f : Fin n → E →ₗ[ℝ] ℝ) {Λ : ℝ} (Λ0 : 0 ≤ Λ)
    (h : ∀ x, ∑ i, f i x ^ 2 ≤ Λ * ‖x‖ ^ 2) {m : ℕ} (m0 : 0 < m) (p : ℕ) (hd : m + p ≤ finrank ℝ E) :
    ∃ v : Fin p → E, Orthonormal ℝ v ∧ ∀ i j, f i (v j) ^ 2 * m ≤ Λ := by
  induction p with
  | zero => exact ⟨fun j => j.elim0, ⟨fun j => j.elim0, fun j => j.elim0⟩, fun _ j => j.elim0⟩
  | succ p ih =>
    obtain ⟨v, ⟨o1, o2⟩, h2⟩ := ih (by omega)
    let U : Submodule ℝ E := (Submodule.span ℝ (range v))ᗮ
    have dU : m + 1 ≤ finrank ℝ U := by
      have a1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (range v))
      have a2 := finrank_range_le_card (R := ℝ) v
      rw [Fintype.card_fin] at a2
      change _ + finrank ℝ U = _ at a1
      change finrank ℝ (Submodule.span ℝ (range v)) ≤ p at a2
      omega
    obtain ⟨u, u1, u2⟩ := spread_vector (fun i => (f i).comp U.subtype) Λ0 (fun x => h x.1) (by omega)
    have orth : ∀ j, inner ℝ (v j) u.1 = 0 := fun j => (Submodule.mem_orthogonal _ _).1 u.2 (v j) (Submodule.subset_span (mem_range_self j))
    have un : ‖u.1‖ = 1 := u1
    refine ⟨Fin.cons u.1 v, ⟨fun j => ?_, fun i j => ?_⟩, fun i j => ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact un
      · exact o1 j
    · refine Fin.cases (fun hij => ?_) (fun i hij => ?_) i
      · revert hij
        refine Fin.cases (fun hc => absurd rfl hc) (fun j _ => ?_) j
        exact (real_inner_comm _ _).trans (orth j)
      · revert hij
        refine Fin.cases (fun _ => ?_) (fun j hij => ?_) j
        · exact orth i
        · exact o2 fun hc => hij (congrArg Fin.succ hc)
    · refine Fin.cases ?_ (fun j => ?_) j
      · rw [Fin.cons_zero]
        have := u2 i
        refine le_trans ?_ this
        change f i u.1 ^ 2 * (m : ℝ) ≤ f i u.1 ^ 2 * (finrank ℝ U : ℝ)
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (by omega)) (sq_nonneg _)
      · rw [Fin.cons_succ]; exact h2 i j

/-- **Orthonormal columns with bounded scores.** -/
theorem spread_columns {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) {Λ : ℝ} (Λ0 : 0 ≤ Λ) (h : ∀ x : Fin d → ℝ, len (X *ᵥ x) ≤ Λ * len x)
    {m : ℕ} (m0 : 0 < m) (hd : m + Fintype.card κ ≤ d) : ∃ V : Matrix (Fin d) κ ℝ, Vᵀ * V = 1 ∧ ∀ i j, (X * V) i j ^ 2 * m ≤ Λ := by
  let f : Fin n → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := fun i => (LinearMap.proj i).comp ((Matrix.mulVecLin X).comp (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap)
  have ef : ∀ i x, f i x = (X *ᵥ (WithLp.ofLp x)) i := fun i x => rfl
  obtain ⟨v, ⟨o1, o2⟩, h2⟩ := spread_frame f Λ0 (fun x => by
    simp only [ef]
    have := h (WithLp.ofLp x)
    rw [EuclideanSpace.norm_sq_eq]
    unfold len dotProduct at this
    simp only [Real.norm_eq_abs, sq_abs]
    simpa only [← sq] using this) m0 (Fintype.card κ) (by rwa [finrank_euclideanSpace_fin])
  refine ⟨Matrix.of fun i j => WithLp.ofLp (v (Fintype.equivFin κ j)) i, ?_, fun i j => ?_⟩
  · ext i j
    have e : (((Matrix.of fun i j => WithLp.ofLp (v (Fintype.equivFin κ j)) i : Matrix (Fin d) κ ℝ))ᵀ * (Matrix.of fun i j => WithLp.ofLp (v (Fintype.equivFin κ j)) i : Matrix (Fin d) κ ℝ)) i j =
        inner ℝ (v (Fintype.equivFin κ i)) (v (Fintype.equivFin κ j)) := by
      rw [Matrix.mul_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [transpose_apply, of_apply, RCLike.inner_apply, conj_trivial]
      ring
    rw [e]
    by_cases hij : i = j
    · rw [hij, real_inner_self_eq_norm_sq, o1, Matrix.one_apply_eq, one_pow]
    · rw [Matrix.one_apply_ne hij]
      exact o2 fun hc => hij ((Fintype.equivFin κ).injective hc)
  · have := h2 i (Fintype.equivFin κ j)
    rw [ef] at this
    exact this

end MNL
