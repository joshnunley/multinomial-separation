import Bands.Descent
import Mathlib.Analysis.Matrix.Normed

/-! Frobenius norms, the residual outside a ball in every row, and an explicit step on frames. -/

noncomputable section
namespace Band
open Matrix
open scoped Matrix.Norms.Frobenius

/-! ### Removing a ball -/

section Ball
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {τ : ℝ}

/-- The part of `x` outside the closed ball of radius `τ`. -/
def shrink (τ : ℝ) (x : E) : E := max 0 (1 - τ / ‖x‖) • x

lemma norm_shrink (hτ : 0 ≤ τ) (x : E) : ‖shrink τ x‖ = max 0 (‖x‖ - τ) := by
  rw [shrink, norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hτ]
  · have h : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [max_mul_of_nonneg _ _ h.le, zero_mul, sub_mul, one_mul, div_mul_cancel₀ _ h.ne']

lemma sub_shrink (hτ : 0 ≤ τ) (x : E) : ‖x - shrink τ x‖ ≤ τ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa [shrink] using hτ
  have h : 0 < ‖x‖ := norm_pos_iff.2 hx
  have e : x - shrink τ x = (1 - max 0 (1 - τ / ‖x‖)) • x := by rw [shrink, sub_smul, one_smul]
  have h1 : 0 ≤ τ / ‖x‖ := by positivity
  have h2 : max 0 (1 - τ / ‖x‖) ≤ 1 := max_le zero_le_one (by linarith)
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  calc (1 - max 0 (1 - τ / ‖x‖)) * ‖x‖ ≤ τ / ‖x‖ * ‖x‖ := by
        gcongr; linarith [le_max_right 0 (1 - τ / ‖x‖)]
    _ = τ := div_mul_cancel₀ _ h.ne'

/-- The residual is the least distance to a point of the ball. -/
lemma shrink_least (hτ : 0 ≤ τ) (x : E) {p : E} (hp : ‖p‖ ≤ τ) : ‖shrink τ x‖ ≤ ‖x - p‖ := by
  rw [norm_shrink hτ]
  exact max_le (norm_nonneg _) (by linarith [norm_sub_norm_le x p])

lemma shrink_add (hτ : 0 ≤ τ) (x y : E) : ‖shrink τ (x + y)‖ ≤ ‖shrink τ x + y‖ := by
  have h := shrink_least hτ (x + y) (sub_shrink hτ x)
  rwa [show x + y - (x - shrink τ x) = shrink τ x + y by abel] at h

lemma shrink_ne (hτ : 0 ≤ τ) {x : E} (h : shrink τ x ≠ 0) : τ < ‖x‖ := by
  rw [← norm_pos_iff, norm_shrink hτ, lt_max_iff] at h
  rcases h with h | h
  · exact absurd h (lt_irrefl _)
  · linarith

end Ball

/-! ### Matrices -/

section Norms
variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

lemma norm_sq (M : Matrix m n ℝ) : ‖M‖ ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  have h : 0 ≤ ∑ i, ∑ j, M i j ^ 2 := by positivity
  rw [frobenius_norm_def]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt h]

/-- The trace pairing. -/
def pairing (M N : Matrix m n ℝ) : ℝ := ∑ i, ∑ j, M i j * N i j

lemma pairing_self (M : Matrix m n ℝ) : pairing M M = ‖M‖ ^ 2 := by
  rw [norm_sq, pairing]; simp only [sq]

lemma pairing_comm (M N : Matrix m n ℝ) : pairing M N = pairing N M := by
  simp only [pairing, mul_comm]

lemma pairing_add (M N P : Matrix m n ℝ) : pairing M (N + P) = pairing M N + pairing M P := by
  simp only [pairing, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma pairing_smul (M N : Matrix m n ℝ) (c : ℝ) : pairing M (c • N) = c * pairing M N := by
  simp only [pairing, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma norm_add_two (M N : Matrix m n ℝ) :
    ‖M + N‖ ^ 2 = ‖M‖ ^ 2 + 2 * pairing M N + ‖N‖ ^ 2 := by
  simp only [norm_sq, pairing, Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma pairing_le (M N : Matrix m n ℝ) : pairing M N ≤ ‖M‖ * ‖N‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_sq, norm_sq, pairing]
  simp only [← Fintype.sum_prod_type' (f := fun i j => M i j * N i j),
    ← Fintype.sum_prod_type' (f := fun i j => M i j ^ 2),
    ← Fintype.sum_prod_type' (f := fun i j => N i j ^ 2)]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma pairing_trace (M N : Matrix m n ℝ) : pairing M N = (Mᵀ * N).trace := by
  simp only [pairing, trace, diag, mul_apply, transpose_apply]
  exact Finset.sum_comm

lemma pairing_mul (A : Matrix m k ℝ) (M : Matrix k n ℝ) (N : Matrix m n ℝ) :
    pairing (A * M) N = pairing M (Aᵀ * N) := by
  rw [pairing_trace, pairing_trace, transpose_mul, Matrix.mul_assoc]

lemma norm_mul_le' (M : Matrix m k ℝ) (N : Matrix k n ℝ) : ‖M * N‖ ≤ ‖M‖ * ‖N‖ :=
  frobenius_norm_mul M N

lemma norm_trans (M : Matrix m n ℝ) : ‖Mᵀ‖ = ‖M‖ := frobenius_norm_transpose M

/-- Rows as Euclidean vectors. -/
def row (M : Matrix m n ℝ) (i : m) : EuclideanSpace ℝ n := WithLp.toLp 2 (M i)

omit [Fintype m] in
lemma row_sq (M : Matrix m n ℝ) (i : m) : ‖row M i‖ ^ 2 = ∑ j, M i j ^ 2 :=
  EuclideanSpace.real_norm_sq_eq _

lemma norm_rows (M : Matrix m n ℝ) : ‖M‖ ^ 2 = ∑ i, ‖row M i‖ ^ 2 := by
  rw [norm_sq]; simp only [row_sq]

lemma row_le (M : Matrix m n ℝ) (i : m) : ‖row M i‖ ≤ ‖M‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_rows]
  exact Finset.single_le_sum (f := fun i => ‖row M i‖ ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ i)

/-- Keep the rows in a set. -/
def keep (I : Finset m) (M : Matrix m n ℝ) : Matrix m n ℝ :=
  open Classical in fun i j => if i ∈ I then M i j else 0

lemma keep_sq (I : Finset m) (M : Matrix m n ℝ) :
    ‖keep I M‖ ^ 2 = ∑ i ∈ I, ∑ j, M i j ^ 2 := by
  classical
  rw [norm_sq, ← Finset.sum_subset (Finset.subset_univ I)]
  · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
    simp [keep, hi]
  · intro i _ hi
    simp [keep, hi]

lemma keep_le (I : Finset m) (M : Matrix m n ℝ) : ‖keep I M‖ ≤ ‖M‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [keep_sq, norm_sq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun i _ _ => by positivity

omit [Fintype m] [Fintype n] in
lemma keep_add (I : Finset m) (M N : Matrix m n ℝ) : keep I (M + N) = keep I M + keep I N := by
  classical
  ext i j
  by_cases h : i ∈ I <;> simp [keep, h]

/-- The parts of all rows outside the ball of radius `τ`. -/
def resid (τ : ℝ) (U : Matrix m n ℝ) : Matrix m n ℝ :=
  fun i j => max 0 (1 - τ / √(∑ k, U i k ^ 2)) * U i j

omit [Fintype m] in
lemma row_resid (τ : ℝ) (U : Matrix m n ℝ) (i : m) : row (resid τ U) i = shrink τ (row U i) := by
  have h : ‖row U i‖ = √(∑ k, U i k ^ 2) := by
    rw [← row_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [shrink, h]
  ext j
  rfl

lemma resid_add {τ : ℝ} (hτ : 0 ≤ τ) (U V : Matrix m n ℝ) :
    ‖resid τ (U + V)‖ ≤ ‖resid τ U + V‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_rows, norm_rows]
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have e1 : row (U + V) i = row U i + row V i := rfl
  have e2 : row (resid τ U + V) i = row (resid τ U) i + row V i := rfl
  rw [row_resid, e1, e2, row_resid]
  exact shrink_add hτ _ _

lemma resid_le {τ : ℝ} (hτ : 0 ≤ τ) (U : Matrix m n ℝ) : ‖resid τ U‖ ≤ ‖U‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_rows, norm_rows]
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [row_resid]
  simpa using shrink_least hτ (row U i) (p := 0) (by simpa using hτ)

/-- The rows with a nonzero residual. -/
def viol (τ : ℝ) (U : Matrix m n ℝ) : Finset m :=
  open Classical in Finset.univ.filter fun i => τ < ‖row U i‖

lemma viol_card {τ : ℝ} (hτ : 0 ≤ τ) (U : Matrix m n ℝ) :
    ((viol τ U).card : ℝ) * τ ^ 2 ≤ ‖U‖ ^ 2 := by
  classical
  rw [norm_rows, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (Finset.sum_le_sum (g := fun i => ‖row U i‖ ^ 2) fun i hi => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => sq_nonneg _)
  exact pow_le_pow_left₀ hτ (Finset.mem_filter.1 hi).2.le 2

lemma resid_zero {τ : ℝ} (hτ : 0 ≤ τ) (U : Matrix m n ℝ) {i : m} (hi : i ∉ viol τ U) (j : n) :
    resid τ U i j = 0 := by
  classical
  have h : row (resid τ U) i = 0 := by
    by_contra hne
    rw [row_resid] at hne
    exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, shrink_ne hτ hne⟩)
  exact congrFun (congrArg WithLp.ofLp h) j

lemma row_bound {τ : ℝ} (hτ : 0 ≤ τ) (U : Matrix m n ℝ) (i : m) :
    ‖row U i‖ ≤ ‖resid τ U‖ + τ := by
  have h1 := row_le (resid τ U) i
  have h2 := sub_shrink hτ (row U i)
  rw [row_resid] at h1
  calc ‖row U i‖ = ‖shrink τ (row U i) + (row U i - shrink τ (row U i))‖ := by
        rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)

omit [Fintype k] in
lemma trans_resid {τ : ℝ} (hτ : 0 ≤ τ) (U : Matrix m n ℝ) (M : Matrix m k ℝ) :
    Mᵀ * resid τ U = (keep (viol τ U) M)ᵀ * resid τ U := by
  classical
  ext i j
  simp only [mul_apply, transpose_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ viol τ U
  · simp [keep, ha]
  · rw [resid_zero hτ U ha, mul_zero, mul_zero]

end Norms

/-! ### A rational step that stays on frames -/

section Move
variable {d r : ℕ}

/-- Move from the frame `Q` against the tangent direction `H`. The Gram matrix is exact. -/
def move (t : ℝ) (Q H : Mat d r) : Mat d r :=
  (Q * (1 - (t ^ 2 / 4) • gram H) - t • H) * (1 + (t ^ 2 / 4) • gram H)⁻¹

lemma gram_psd (H : Mat d r) : (gram H).PosSemidef := by
  have := posSemidef_conjTranspose_mul_self H
  rwa [conjTranspose_eq_transpose_of_trivial] at this

lemma denom_pos (t : ℝ) (H : Mat d r) : (1 + (t ^ 2 / 4) • gram H).PosDef :=
  PosDef.one.add_posSemidef ((gram_psd H).smul (by positivity))

lemma denom_inv (t : ℝ) (H : Mat d r) :
    (1 + (t ^ 2 / 4) • gram H)⁻¹ * (1 + (t ^ 2 / 4) • gram H) = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (denom_pos t H).isUnit)

lemma denom_inv' (t : ℝ) (H : Mat d r) :
    (1 + (t ^ 2 / 4) • gram H) * (1 + (t ^ 2 / 4) • gram H)⁻¹ = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (denom_pos t H).isUnit)

theorem move_frame {Q H : Mat d r} (t : ℝ) (hQ : Frame Q) (hH : Qᵀ * H = 0) :
    Frame (move t Q H) := by
  change Qᵀ * Q = 1 at hQ
  set K := gram H with hK
  set s := t ^ 2 / 4 with hs
  have hKt : Kᵀ = K := by rw [hK, gram, transpose_mul, transpose_transpose]
  have hHt : Hᵀ * Q = 0 := by simpa using congrArg transpose hH
  set D := 1 + s • K with hD
  have hDt : Dᵀ = D := by rw [hD, transpose_add, transpose_one, transpose_smul, hKt]
  have h1 : (Q * (1 - s • K) - t • H)ᵀ * (Q * (1 - s • K) - t • H) = D * D := by
    have e1 : (Q * (1 - s • K))ᵀ * (Q * (1 - s • K)) = (1 - s • K) * (1 - s • K) := by
      rw [transpose_mul, transpose_sub, transpose_one, transpose_smul, hKt, Matrix.mul_assoc,
        ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul]
    have e2 : (Q * (1 - s • K))ᵀ * (t • H) = 0 := by
      rw [transpose_mul, Matrix.mul_smul, Matrix.mul_assoc, hH, Matrix.mul_zero, smul_zero]
    have e3 : (t • H)ᵀ * (Q * (1 - s • K)) = 0 := by
      rw [transpose_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hHt, Matrix.zero_mul, smul_zero]
    have e4 : (t • H)ᵀ * (t • H) = (4 * s) • K := by
      rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hK, gram]
      congr 1; rw [hs]; ring
    have e5 : ∀ A B : Mat d r, (A - B)ᵀ * (A - B) = Aᵀ * A - Aᵀ * B - Bᵀ * A + Bᵀ * B := by
      intro A B
      rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]; abel
    rw [e5, e1, e2, e3, e4, hD]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one]
    module
  change (move t Q H)ᵀ * move t Q H = 1
  have h2 : (D⁻¹)ᵀ = D⁻¹ := by rw [transpose_nonsing_inv, hDt]
  rw [move, transpose_mul, ← hK, ← hs, ← hD, h2, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ D⁻¹, h1,
    Matrix.mul_assoc, denom_inv' t H, Matrix.mul_one]
  exact denom_inv t H

/-- Division by the denominator does not increase the norm. -/
lemma denom_norm (t : ℝ) (H M : Mat d r) : ‖M * (1 + (t ^ 2 / 4) • gram H)⁻¹‖ ≤ ‖M‖ := by
  set N := M * (1 + (t ^ 2 / 4) • gram H)⁻¹ with hN
  have h1 : M = N + (t ^ 2 / 4) • (N * gram H) := by
    calc M = N * (1 + (t ^ 2 / 4) • gram H) := by
          rw [hN, Matrix.mul_assoc, denom_inv, Matrix.mul_one]
      _ = _ := by rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
  have h2 : pairing N (N * gram H) = ‖N * Hᵀ‖ ^ 2 := by
    clear_value N
    rw [← pairing_self, pairing_trace, pairing_trace, transpose_mul, transpose_transpose, gram,
      ← Matrix.mul_assoc N, ← Matrix.mul_assoc Nᵀ, trace_mul_comm, Matrix.mul_assoc H]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  conv_rhs => rw [h1]
  rw [norm_add_two, pairing_smul, h2]
  have : 0 ≤ 2 * (t ^ 2 / 4 * ‖N * Hᵀ‖ ^ 2) + ‖(t ^ 2 / 4) • (N * gram H)‖ ^ 2 := by positivity
  linarith

/-- The step is `-t H` up to a second order error. -/
theorem move_error {Q H : Mat d r} {t : ℝ} (ht : 0 ≤ t) (hQ : Frame Q) (h : t * ‖H‖ ≤ 2) :
    ‖move t Q H - Q + t • H‖ ≤ t ^ 2 * ‖H‖ ^ 2 := by
  set s := t ^ 2 / 4 with hs
  have hs0 : 0 ≤ s := by positivity
  set D := 1 + s • gram H with hD
  have e : move t Q H - Q + t • H =
      ((t * s) • (H * gram H) - (2 * s) • (Q * gram H)) * D⁻¹ := by
    have h1 : Q * D * D⁻¹ = Q := by rw [Matrix.mul_assoc, denom_inv' t H, Matrix.mul_one]
    have h2 : H * D * D⁻¹ = H := by rw [Matrix.mul_assoc, denom_inv' t H, Matrix.mul_one]
    calc move t Q H - Q + t • H
        = (Q * (1 - s • gram H) - t • H) * D⁻¹ - Q * D * D⁻¹ + t • (H * D * D⁻¹) := by
          rw [h1, h2]; rfl
      _ = (Q * (1 - s • gram H) - t • H - Q * D + t • (H * D)) * D⁻¹ := by
          simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul]
      _ = _ := by
          congr 1
          rw [hD]
          simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
          module
  have hK : ‖gram H‖ ≤ ‖H‖ ^ 2 := by
    rw [gram, sq]; refine (norm_mul_le' _ _).trans ?_; rw [norm_trans]
  have hQK : ‖Q * gram H‖ ≤ ‖H‖ ^ 2 := by
    refine le_trans (le_of_eq ?_) hK
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← pairing_self, pairing_mul,
      ← Matrix.mul_assoc]
    change Qᵀ * Q = 1 at hQ
    rw [hQ, Matrix.one_mul, pairing_self]
  have hHK : ‖H * gram H‖ ≤ ‖H‖ * ‖H‖ ^ 2 :=
    (norm_mul_le' _ _).trans (mul_le_mul_of_nonneg_left hK (norm_nonneg _))
  rw [e]
  refine (denom_norm t H _).trans ((norm_sub_le _ _).trans ?_)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  calc t * s * ‖H * gram H‖ + 2 * s * ‖Q * gram H‖
      ≤ t * s * (‖H‖ * ‖H‖ ^ 2) + 2 * s * ‖H‖ ^ 2 := by gcongr
    _ = s * ‖H‖ ^ 2 * (t * ‖H‖ + 2) := by ring
    _ ≤ s * ‖H‖ ^ 2 * (2 + 2) := by gcongr
    _ = _ := by rw [hs]; ring

end Move

end Band
