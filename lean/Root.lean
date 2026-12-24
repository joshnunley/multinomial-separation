import Access.Fields
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! **Square roots and frames.** The positive semidefinite root of a Gram matrix, the polar form of
a rectangular matrix, and the sets of contractions and of frames. -/

open Matrix Real Set Access.Hull
open scoped Topology MatrixOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {m d s t : Type} [Fintype m] [Fintype d] [Fintype s] [Fintype t]

/-- A product is no larger than the product of the norms. -/
theorem sqn_mul (A : Matrix m t ℝ) (B : Matrix t s ℝ) : sqn (A * B) ≤ sqn A * sqn B := by
  unfold sqn
  have e : (∑ i, ∑ j, A i j ^ 2) * ∑ i, ∑ j, B i j ^ 2 = ∑ i, ∑ k, (∑ j, A i j ^ 2) * ∑ j, B j k ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (f := fun i j => B i j ^ 2), Finset.mul_sum]
  rw [e]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
  rw [Matrix.mul_apply]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem sqn_transpose (A : Matrix m s ℝ) : sqn Aᵀ = sqn A := by
  unfold sqn
  rw [Finset.sum_comm]
  rfl

theorem sqn_trace (A : Matrix m s ℝ) : sqn A = (Aᵀ * A).trace := by
  unfold sqn trace
  rw [Finset.sum_comm]
  simp only [diag_apply, Matrix.mul_apply, transpose_apply, sq]

theorem continuous_sqn : Continuous fun A : Matrix m s ℝ => sqn A := by
  unfold sqn
  fun_prop

theorem sqn_sub_comm (A B : Matrix m s ℝ) : sqn (A - B) = sqn (B - A) := by
  rw [← sqn_neg, neg_sub]

theorem entry_sq_le (A : Matrix m s ℝ) (i : m) (j : s) : A i j ^ 2 ≤ sqn A := by
  unfold sqn
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, A i j ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun j => A i j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem sqrt_sqn_sub_le (A B C : Matrix m s ℝ) : √(sqn (A - C)) ≤ √(sqn (A - B)) + √(sqn (B - C)) := by
  have e : A - C = (A - B) + (B - C) := by abel
  rw [e, sqrt_le_left (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)), sqn_add, add_sq,
    sq_sqrt (sqn_nonneg _), sq_sqrt (sqn_nonneg _)]
  have := (le_abs_self _).trans (abs_dot_le (A - B) (B - C))
  linarith

/-- Bounded sets of matrices are compact when they are closed. -/
theorem compact_sqn {S : Set (Matrix m s ℝ)} (hS : IsClosed S) {b : ℝ} (hb : ∀ A ∈ S, sqn A ≤ b) :
    IsCompact S := by
  have box : IsCompact (X := Matrix m s ℝ)
      (Set.pi univ fun _ : m => Set.pi univ fun _ : s => Icc (-√b) √b) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine box.of_isClosed_subset hS fun A hA i _ j _ => abs_le.1 ?_
  rw [← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt ((entry_sq_le A i j).trans (hb A hA))

/-! ### Frames -/

/-- The matrices with orthonormal columns. -/
def frames (m s : Type) [Fintype m] [Fintype s] [DecidableEq s] : Set (Matrix m s ℝ) := {U | Uᵀ * U = 1}

variable [DecidableEq s]

theorem frame_dot {U : Matrix m s ℝ} (hU : U ∈ frames m s) (y : s → ℝ) :
    (U *ᵥ y) ⬝ᵥ (U *ᵥ y) = y ⬝ᵥ y := by
  rw [dotProduct_mulVec, vecMul_mulVec, show Uᵀ * U = 1 from hU, vecMul_one]

theorem frames_sub : frames m s ⊆ contractions m s := fun _ hU y => (frame_dot hU y).le

theorem frame_sqn {U : Matrix m s ℝ} (hU : U ∈ frames m s) (B : Matrix s t ℝ) : sqn (U * B) = sqn B := by
  rw [sqn_trace, sqn_trace, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ,
    show Uᵀ * U = 1 from hU, Matrix.one_mul]

theorem frame_size {U : Matrix m s ℝ} (hU : U ∈ frames m s) : sqn U = Fintype.card s := by
  rw [sqn_trace, show Uᵀ * U = 1 from hU, trace_one]

theorem isClosed_frames : IsClosed (frames m s) :=
  isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const

theorem isCompact_frames : IsCompact (frames m s) :=
  compact_sqn isClosed_frames fun _ hU => (frame_size hU).le

theorem frame_of_embedding (f : s ↪ m) [DecidableEq m] :
    (Matrix.of fun i j => if i = f j then (1 : ℝ) else 0) ∈ frames m s := by
  change _ = _
  ext a b
  simp only [Matrix.mul_apply, transpose_apply, of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.one_apply, f.injective.eq_iff]

theorem frames_nonempty (h : Fintype.card s ≤ Fintype.card m) : (frames m s).Nonempty := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨_, frame_of_embedding f⟩

/-! ### Roots -/

/-- The positive semidefinite square root of the Gram matrix of the columns. -/
def rt (Q : Matrix d s ℝ) : Matrix s s ℝ := CFC.sqrt (Qᵀ * Q)

theorem gram_psd (Q : Matrix d s ℝ) : (Qᵀ * Q).PosSemidef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self Q

theorem rt_psd (Q : Matrix d s ℝ) : (rt Q).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

theorem psd_symm {K : Matrix s s ℝ} (h : K.PosSemidef) : Kᵀ = K := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact h.isHermitian

theorem rt_symm (Q : Matrix d s ℝ) : (rt Q)ᵀ = rt Q := psd_symm (rt_psd Q)

theorem rt_sq (Q : Matrix d s ℝ) : rt Q * rt Q = Qᵀ * Q :=
  CFC.sqrt_mul_sqrt_self _ (nonneg_iff_posSemidef.mpr (gram_psd Q))

theorem rt_gram (Q : Matrix d s ℝ) : (rt Q)ᵀ * rt Q = Qᵀ * Q := by rw [rt_symm, rt_sq]

theorem rt_unique {Q : Matrix d s ℝ} {R : Matrix s s ℝ} (hR : R.PosSemidef) (h : R * R = Qᵀ * Q) :
    rt Q = R := CFC.sqrt_unique h (nonneg_iff_posSemidef.mpr hR)

theorem sqn_rt (Q : Matrix d s ℝ) : sqn (rt Q) = sqn Q := by
  rw [sqn_trace, sqn_trace, rt_gram]

theorem continuous_rt : Continuous fun Q : Matrix d s ℝ => rt Q :=
  CFC.continuousOn_sqrt.comp_continuous (continuous_id.matrix_transpose.matrix_mul continuous_id)
    fun Q => nonneg_iff_posSemidef.mpr (gram_psd Q)

theorem rt_frame {V : Matrix d s ℝ} (hV : V ∈ frames d s) {R : Matrix s s ℝ} (hR : R.PosSemidef) :
    rt (V * R) = R := by
  refine rt_unique hR ?_
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, show Vᵀ * V = 1 from hV,
    Matrix.one_mul, psd_symm hR]

/-- Two matrices with the same Gram matrix differ by a rotation: the first is a frame times a square
matrix with that Gram matrix. -/
theorem polar_of_gram (h : Fintype.card s ≤ Fintype.card m) (M : Matrix m s ℝ) (R : Matrix s s ℝ)
    (e : Rᵀ * R = Mᵀ * M) : ∃ U ∈ frames m s, M = U * R := by
  classical
  obtain ⟨E, hE⟩ := frames_nonempty h
  let f : EuclideanSpace ℝ s →ₗ[ℝ] EuclideanSpace ℝ m := Matrix.toEuclideanLin (E * R)
  let g : EuclideanSpace ℝ s →ₗ[ℝ] EuclideanSpace ℝ m := Matrix.toEuclideanLin M
  have nsq (N : Matrix m s ℝ) (x : EuclideanSpace ℝ s) :
      ‖Matrix.toEuclideanLin N x‖ ^ 2 = x.ofLp ⬝ᵥ ((Nᵀ * N) *ᵥ x.ofLp) := by
    rw [EuclideanSpace.real_norm_sq_eq, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq]
    rfl
  have fg (x) : ‖g x‖ = ‖f x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), nsq, nsq, transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Eᵀ, show Eᵀ * E = 1 from hE, Matrix.one_mul, e]
  obtain ⟨q, hq⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  have hq' (y : LinearMap.range f) : f (q y) = y := congrArg Subtype.val (LinearMap.congr_fun hq y)
  let L : LinearMap.range f →ₗᵢ[ℝ] EuclideanSpace ℝ m :=
    ⟨g ∘ₗ q, fun y => by
      change ‖g (q y)‖ = ‖y‖
      rw [fg, hq']; rfl⟩
  have hL (x) : L ⟨f x, x, rfl⟩ = g x := by
    change g (q ⟨f x, x, rfl⟩) = g x
    rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, fg, map_sub, hq', sub_self, norm_zero]
  let W := L.extend
  have hW (x) : W (f x) = g x := by
    rw [← hL x]
    exact L.extend_apply ⟨f x, x, rfl⟩
  let T : EuclideanSpace ℝ s →ₗ[ℝ] EuclideanSpace ℝ m := W.toLinearMap ∘ₗ Matrix.toEuclideanLin E
  refine ⟨Matrix.toEuclideanLin.symm T, ?_, ?_⟩
  · have key (x y : EuclideanSpace ℝ s) : inner ℝ (T x) (T y) = inner ℝ x y := by
      change inner ℝ (W _) (W _) = _
      rw [W.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
      rw [dotProduct_mulVec, vecMul_mulVec, show Eᵀ * E = 1 from hE, vecMul_one]
    change _ = _
    ext a b
    have h1 := key (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
    have h2 (c : s) (i : m) : Matrix.toEuclideanLin.symm T i c = T (EuclideanSpace.single c 1) i := by
      conv_rhs => rw [← Matrix.toEuclideanLin.apply_symm_apply T]
      rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
      simp
    rw [Matrix.mul_apply]
    simp only [transpose_apply, h2]
    rw [PiLp.inner_apply] at h1
    simp only [RCLike.inner_apply, conj_trivial] at h1
    rw [Finset.sum_congr rfl fun i _ => mul_comm _ _, h1, EuclideanSpace.inner_single_left]
    simp [Matrix.one_apply]
  · apply Matrix.toEuclideanLin.injective
    refine LinearMap.ext fun x => ?_
    change g x = _
    rw [← hW x]
    have h3 : Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm T * R) x = T (Matrix.toEuclideanLin R x) := by
      conv_rhs => rw [← Matrix.toEuclideanLin.apply_symm_apply T]
      apply (WithLp.equiv 2 _).injective
      change _ *ᵥ _ = _ *ᵥ (_ *ᵥ _)
      rw [mulVec_mulVec]
    rw [h3]
    change W _ = W _
    congr 1
    apply (WithLp.equiv 2 _).injective
    change _ *ᵥ _ = _ *ᵥ (_ *ᵥ _)
    rw [mulVec_mulVec]

/-- **Polar form.** -/
theorem polar (h : Fintype.card s ≤ Fintype.card m) (M : Matrix m s ℝ) :
    ∃ U ∈ frames m s, M = U * rt M := polar_of_gram h M _ (rt_gram M)

end MNL
