import Bands.Patch
import Access.Net
import Access.Tail
import Access.Micro
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A Gaussian matrix satisfies the bounds of Lemma 4 except with exponentially small probability. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix Module
open scoped ENNReal
namespace Band
open Access Access.Exposure

variable {n d : ℕ}

lemma dot_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) : v ⬝ᵥ v = ∑ i, v i ^ 2 := by
  simp only [dotProduct, sq]

lemma dot_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v := by
  rw [dot_sq]; positivity

/-- The image of a unit vector is a standard normal vector. -/
lemma right_law (v : Fin d → ℝ) (hv : v ⬝ᵥ v = 1) :
    (gmat (Fin n) (Fin d)).map (fun X => X *ᵥ v) = gv (Fin n) := by
  have h := congrArg (Measure.map Prod.fst) (reveal_right (ι := Fin n) v hv)
  rw [Measure.map_map measurable_fst (by unfold dotProduct; fun_prop),
    Measure.map_map measurable_fst (by unfold dotProduct; fun_prop)] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · exact Measure.fst_prod

lemma left_law (v : Fin n → ℝ) (hv : v ⬝ᵥ v = 1) :
    (gmat (Fin n) (Fin d)).map (fun X => Xᵀ *ᵥ v) = gv (Fin d) := by
  have h := congrArg (Measure.map Prod.fst) (reveal_left (κ := Fin d) v hv)
  rw [Measure.map_map measurable_fst (by fun_prop),
    Measure.map_map measurable_fst (by fun_prop)] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine congrArg (fun f => Measure.map f (gmat (Fin n) (Fin d))) ?_
    funext X; ext j
    change ∑ i, X i j * v i = (∑ l, v l • X l) j
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · exact Measure.fst_prod

/-- Normalize a nonzero vector. -/
lemma unit_dot {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : 0 < v ⬝ᵥ v) :
    ((√(v ⬝ᵥ v))⁻¹ • v) ⬝ᵥ ((√(v ⬝ᵥ v))⁻¹ • v) = 1 := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt hv.le, inv_mul_cancel₀ hv.ne']

lemma scale_dot {m k : Type*} [Fintype m] [Fintype k] (M : Matrix m k ℝ) {v : k → ℝ}
    (hv : 0 < v ⬝ᵥ v) : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = (v ⬝ᵥ v) *
      ((M *ᵥ ((√(v ⬝ᵥ v))⁻¹ • v)) ⬝ᵥ (M *ᵥ ((√(v ⬝ᵥ v))⁻¹ • v))) := by
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc (√(v ⬝ᵥ v))⁻¹, ← mul_inv, Real.mul_self_sqrt hv.le, ← mul_assoc,
    mul_inv_cancel₀ hv.ne', one_mul]

lemma right_tail (hn : 0 < n) {v : Fin d → ℝ} (hv : v ⬝ᵥ v ≤ 1) {s : ℝ} (hs : 1 < s) :
    gmat (Fin n) (Fin d) {X | s * n ≤ (X *ᵥ v) ⬝ᵥ (X *ᵥ v)} ≤
      ENNReal.ofReal (Real.exp (-(n * rate s))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases (dot_nonneg v).eq_or_lt with h0 | h0
  · have h1 : v = 0 := dotProduct_self_eq_zero.1 h0.symm
    have h2 : {X : Matrix (Fin n) (Fin d) ℝ | s * n ≤ (X *ᵥ v) ⬝ᵥ (X *ᵥ v)} = ∅ := by
      ext X
      simp only [h1, mulVec_zero, dotProduct_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_le]
      positivity
    rw [h2, measure_empty]; exact zero_le
  · set w := (√(v ⬝ᵥ v))⁻¹ • v with hw
    have h1 : {X : Matrix (Fin n) (Fin d) ℝ | s * n ≤ (X *ᵥ v) ⬝ᵥ (X *ᵥ v)} ⊆
        (fun X => X *ᵥ w) ⁻¹' {z | s * Fintype.card (Fin n) ≤ z ⬝ᵥ z} := by
      intro X hX
      rw [Set.mem_ofPred_eq, scale_dot X h0] at hX
      rw [Set.mem_preimage, Set.mem_ofPred_eq, Fintype.card_fin]
      exact hX.trans (mul_le_of_le_one_left (dot_nonneg _) hv)
    have hm : MeasurableSet {z : Fin n → ℝ | s * Fintype.card (Fin n) ≤ z ⬝ᵥ z} :=
      measurableSet_le measurable_const (by unfold dotProduct; fun_prop)
    refine (measure_mono h1).trans ?_
    rw [← Measure.map_apply (by fun_prop) hm, right_law w (unit_dot h0), ← ofReal_measureReal]
    have := chi_upper (ι := Fin n) hs
    rw [Fintype.card_fin] at this ⊢
    exact ENNReal.ofReal_le_ofReal this

lemma left_tail {v : Fin n → ℝ} (hv : 0 < v ⬝ᵥ v) :
    gmat (Fin n) (Fin d) {X | (Xᵀ *ᵥ v) ⬝ᵥ (Xᵀ *ᵥ v) ≤ (v ⬝ᵥ v) * (1 / 2 * d)} ≤
      ENNReal.ofReal (Real.exp (-(d * rate (1 / 2)))) := by
  set w := (√(v ⬝ᵥ v))⁻¹ • v with hw
  have h1 : {X : Matrix (Fin n) (Fin d) ℝ | (Xᵀ *ᵥ v) ⬝ᵥ (Xᵀ *ᵥ v) ≤ (v ⬝ᵥ v) * (1 / 2 * d)} ⊆
      (fun X => Xᵀ *ᵥ w) ⁻¹' {z | z ⬝ᵥ z ≤ 1 / 2 * Fintype.card (Fin d)} := by
    intro X hX
    rw [Set.mem_ofPred_eq, scale_dot Xᵀ hv] at hX
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Fintype.card_fin]
    exact le_of_mul_le_mul_left hX hv
  have hm : MeasurableSet {z : Fin d → ℝ | z ⬝ᵥ z ≤ 1 / 2 * Fintype.card (Fin d)} :=
    measurableSet_le (by unfold dotProduct; fun_prop) measurable_const
  refine (measure_mono h1).trans ?_
  rw [← Measure.map_apply (by fun_prop) hm, left_law w (unit_dot hv), ← ofReal_measureReal]
  have := chi_lower (ι := Fin d) (s := 1 / 2) (by norm_num) (by norm_num)
  rw [Fintype.card_fin] at this ⊢
  exact ENNReal.ofReal_le_ofReal this

/-! ### The operator norm -/

/-- The matrix as an operator on Euclidean space. -/
def oper (X : Matrix (Fin n) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (X *ᵥ v.ofLp)
      map_add' := fun v w => by rw [WithLp.ofLp_add, mulVec_add]; rfl
      map_smul' := fun c v => by rw [WithLp.ofLp_smul, mulVec_smul]; rfl }

lemma oper_sq (X : Matrix (Fin n) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖oper X v‖ ^ 2 = (X *ᵥ v.ofLp) ⬝ᵥ (X *ᵥ v.ofLp) := by
  rw [EuclideanSpace.real_norm_sq_eq, dot_sq]; rfl

lemma dot_norm (v : EuclideanSpace ℝ (Fin d)) : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, dot_sq]

/-- The probability of a large operator norm. -/
lemma oper_tail (hn : 0 < n) {s : ℝ} (hs : 1 < s) :
    gmat (Fin n) (Fin d) {X | 2 * √(s * n) < ‖oper X‖} ≤
      ENNReal.ofReal (5 ^ d * Real.exp (-(n * rate s))) := by
  obtain ⟨F, h1, h2, h3⟩ := exists_net (EuclideanSpace ℝ (Fin d)) zero_le_one
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have h4 : {X : Matrix (Fin n) (Fin d) ℝ | 2 * √(s * n) < ‖oper X‖} ⊆
      ⋃ v ∈ F, {X | s * n ≤ (X *ᵥ v.ofLp) ⬝ᵥ (X *ᵥ v.ofLp)} := by
    intro X hX
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hno
    have h5 := opNorm_net (oper X) (s := F) (θ := 1 / 2) (M := √(s * n)) (by norm_num)
      (by norm_num) (Real.sqrt_nonneg _) h3 fun v hv => Real.le_sqrt_of_sq_le (by
        rw [oper_sq]; exact (hno v hv).le)
    rw [Set.mem_ofPred_eq] at hX
    rw [show √(s * n) / (1 - 1 / 2) = 2 * √(s * n) by ring] at h5
    linarith
  refine (measure_mono h4).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun v hv => right_tail hn (v := v.ofLp) (by
    rw [dot_norm]; exact pow_le_one₀ (norm_nonneg _) (h1 v hv)) hs).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (h2.trans (le_of_eq ?_))
    (Real.exp_pos _).le)
  rw [finrank_euclideanSpace_fin]; norm_num

/-! ### Sparse vectors -/

/-- Extend a vector on a set of rows by zero. -/
def ext0 (I : Finset (Fin n)) (z : EuclideanSpace ℝ I) : Fin n → ℝ :=
  fun i => if h : i ∈ I then z ⟨i, h⟩ else 0

lemma ext0_dot (I : Finset (Fin n)) (z : EuclideanSpace ℝ I) :
    ext0 I z ⬝ᵥ ext0 I z = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, dot_sq, ← Finset.sum_subset (Finset.subset_univ I),
    ← Finset.sum_coe_sort]
  · exact Finset.sum_congr rfl fun i _ => by simp [ext0]
  · intro i _ hi; simp [ext0, hi]

lemma ext0_sub (I : Finset (Fin n)) (z w : EuclideanSpace ℝ I) :
    ext0 I (z - w) = ext0 I z - ext0 I w := by
  ext i; by_cases h : i ∈ I <;> simp [ext0, h]

/-- Counting small sets of rows with a net on each. -/
lemma entropy {M t η : ℝ} (ht : 0 < t) (hM : t ≤ M) (n : ℕ) :
    ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter fun I => (I.card : ℝ) ≤ η * n,
      M ^ I.card ≤ Real.exp (n * (t + η * Real.log (M / t))) := by
  have h1 : 1 ≤ M / t := (one_le_div ht).2 hM
  calc _ ≤ ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter fun I => (I.card : ℝ) ≤ η * n,
        Real.exp (η * n * Real.log (M / t)) * t ^ I.card := by
        refine Finset.sum_le_sum fun I hI => ?_
        have h2 : M ^ I.card = (M / t) ^ I.card * t ^ I.card := by
          rw [← mul_pow, div_mul_cancel₀ _ ht.ne']
        rw [h2]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← Real.exp_log (show 0 < M / t by linarith), ← Real.exp_nat_mul, Real.exp_le_exp,
          Real.exp_log (show 0 < M / t by linarith)]
        exact mul_le_mul_of_nonneg_right (Finset.mem_filter.1 hI).2 (Real.log_nonneg h1)
    _ ≤ ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset,
        Real.exp (η * n * Real.log (M / t)) * t ^ I.card := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun I _ => by simp) fun I _ _ => by positivity
    _ = Real.exp (η * n * Real.log (M / t)) * (t + 1) ^ n := by
        rw [← Finset.mul_sum]
        have h2 := Finset.sum_pow_mul_eq_add_pow t 1 (Finset.univ : Finset (Fin n))
        simp only [one_pow, mul_one, Finset.card_univ, Fintype.card_fin] at h2
        rw [h2]
    _ ≤ Real.exp (η * n * Real.log (M / t)) * Real.exp t ^ n := by
        gcongr; exact Real.add_one_le_exp t
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

/-- The transpose expands all sparse vectors up to a small move, except with small probability. -/
lemma sparse_tail {θ t η : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    gmat (Fin n) (Fin d) {X | ∃ I : Finset (Fin n), (I.card : ℝ) ≤ η * n ∧
      ∃ v : EuclideanSpace ℝ I, ‖v‖ = 1 ∧ ∀ z : EuclideanSpace ℝ I, ‖v - z‖ ≤ θ →
        (Xᵀ *ᵥ ext0 I z) ⬝ᵥ (Xᵀ *ᵥ ext0 I z) ≤ ‖z‖ ^ 2 * (1 / 2 * d)} ≤
      ENNReal.ofReal (Real.exp (n * (t + η * Real.log ((1 + 2 / θ) / t))) *
        Real.exp (-(d * rate (1 / 2)))) := by
  classical
  choose F h1 h2 h3 using fun I : Finset (Fin n) =>
    exists_net (EuclideanSpace ℝ I) zero_le_one hθ
  set S := (Finset.univ : Finset (Finset (Fin n))).filter fun I => (I.card : ℝ) ≤ η * n with hS
  set ev : ∀ I : Finset (Fin n), EuclideanSpace ℝ I → Set (Matrix (Fin n) (Fin d) ℝ) := fun I z =>
    {X | (Xᵀ *ᵥ ext0 I z) ⬝ᵥ (Xᵀ *ᵥ ext0 I z) ≤ (ext0 I z ⬝ᵥ ext0 I z) * (1 / 2 * d)} with hev
  have hM : t ≤ 1 + 2 / θ := by have : 0 < 2 / θ := by positivity
                                linarith
  have h4 : {X : Matrix (Fin n) (Fin d) ℝ | ∃ I : Finset (Fin n), (I.card : ℝ) ≤ η * n ∧
      ∃ v : EuclideanSpace ℝ I, ‖v‖ = 1 ∧ ∀ z : EuclideanSpace ℝ I, ‖v - z‖ ≤ θ →
        (Xᵀ *ᵥ ext0 I z) ⬝ᵥ (Xᵀ *ᵥ ext0 I z) ≤ ‖z‖ ^ 2 * (1 / 2 * d)} ⊆
      ⋃ I ∈ S, ⋃ z ∈ (F I).filter (· ≠ 0), ev I z := by
    rintro X ⟨I, hI, v, hv, h⟩
    obtain ⟨z, hz, hvz⟩ := h3 I v hv.le
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [sub_zero, hv] at hvz
      linarith
    simp only [Set.mem_iUnion]
    refine ⟨I, Finset.mem_filter.2 ⟨Finset.mem_univ I, hI⟩, z, Finset.mem_filter.2 ⟨hz, hz0⟩, ?_⟩
    rw [hev, Set.mem_ofPred_eq, ext0_dot]
    exact h z hvz
  have h5 : ∀ I ∈ S, gmat (Fin n) (Fin d) (⋃ z ∈ (F I).filter (· ≠ 0), ev I z) ≤
      ENNReal.ofReal ((1 + 2 / θ) ^ I.card * Real.exp (-(d * rate (1 / 2)))) := by
    intro I _
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun z hz =>
      left_tail (v := ext0 I z) (by
        rw [ext0_dot]
        have := norm_pos_iff.2 (Finset.mem_filter.1 hz).2
        positivity)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have h6 : (((F I).filter (· ≠ 0)).card : ℝ) ≤ (F I).card := by
      exact_mod_cast Finset.card_filter_le _ _
    refine h6.trans ((h2 I).trans (le_of_eq ?_))
    rw [finrank_euclideanSpace, Fintype.card_coe, mul_one]
  refine (measure_mono h4).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum h5).trans ?_))
  rw [← ENNReal.ofReal_sum_of_nonneg fun I _ => by positivity, ← Finset.sum_mul]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (entropy ht hM n) (Real.exp_pos _).le)

/-! ### The event -/

/-- The transpose of an operator has the same bound. -/
lemma trans_bound {X : Matrix (Fin n) (Fin d) ℝ} {B : ℝ}
    (h : ∀ v : Fin d → ℝ, (X *ᵥ v) ⬝ᵥ (X *ᵥ v) ≤ B ^ 2 * (v ⬝ᵥ v)) (w : Fin n → ℝ) :
    (Xᵀ *ᵥ w) ⬝ᵥ (Xᵀ *ᵥ w) ≤ B ^ 2 * (w ⬝ᵥ w) := by
  set v := Xᵀ *ᵥ w with hv
  have h1 : v ⬝ᵥ v = (X *ᵥ v) ⬝ᵥ w := by
    calc v ⬝ᵥ v = (w ᵥ* X) ⬝ᵥ v := by rw [hv, mulVec_transpose]
      _ = (X *ᵥ v) ⬝ᵥ w := by rw [← dotProduct_mulVec, dotProduct_comm]
  have h2 : ((X *ᵥ v) ⬝ᵥ w) ^ 2 ≤ ((X *ᵥ v) ⬝ᵥ (X *ᵥ v)) * (w ⬝ᵥ w) := by
    rw [dot_sq, dot_sq]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rcases (dot_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0]; exact mul_nonneg (sq_nonneg B) (dot_nonneg w)
  · refine le_of_mul_le_mul_right ?_ h0
    calc v ⬝ᵥ v * (v ⬝ᵥ v) = ((X *ᵥ v) ⬝ᵥ w) ^ 2 := by rw [← h1, sq]
      _ ≤ B ^ 2 * (v ⬝ᵥ v) * (w ⬝ᵥ w) :=
          h2.trans (mul_le_mul_of_nonneg_right (h v) (dot_nonneg w))
      _ = _ := by ring

/-- **The event of Lemma 4.** For ratios `d / n` near a positive number the normalized matrix has a
bounded norm, and its transpose expands every vector supported on a small fraction of rows. -/
theorem tame_event {u : ℝ} (hu : 0 < u) : ∃ L c η κ : ℝ, 0 < c ∧ c ≤ L ∧ 0 < η ∧ 0 < κ ∧
    ∀ n d : ℕ, 0 < n → u ^ 2 / 2 * n ≤ d → d ≤ 2 * u ^ 2 * n →
      gmat (Fin n) (Fin d) {X | ¬ Tame ((√n)⁻¹ • X) L c (η * n)} ≤
        ENNReal.ofReal (2 * Real.exp (-(κ * n))) := by
  -- the operator norm
  set s : ℝ := Real.exp 1 + 4 * (2 * u ^ 2 * Real.log 5 + 1) + 1 with hs
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hs1 : 1 < s := by have := Real.exp_pos 1
                         have : 0 < 2 * u ^ 2 * Real.log 5 := by positivity
                         linarith
  have hs0 : 0 < s := by linarith
  have hrs : 2 * u ^ 2 * Real.log 5 + 1 ≤ rate s := by
    have h1 : Real.log s ≤ s / 2 := by
      have h2 := Real.log_le_sub_one_of_pos (show 0 < s / 2 by positivity)
      rw [Real.log_div hs0.ne' (by norm_num)] at h2
      linarith [Real.log_two_lt_d9]
    have : 0 < 2 * u ^ 2 * Real.log 5 := by positivity
    have := Real.add_one_le_exp 1
    rw [rate]; linarith
  set L : ℝ := max (2 * √s) u with hL
  have hLu : u ≤ L := le_max_right _ _
  have hL0 : 0 < L := hu.trans_le hLu
  -- the sparse bound
  set ρ := rate (1 / 2) with hρ
  have hρ0 : 0 < ρ := rate_pos (by norm_num) (by norm_num)
  set θ : ℝ := u / (8 * L) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 8 := by rw [hθ, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set t : ℝ := min 1 (u ^ 2 * ρ / 8) with ht
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have hMt : 1 < (1 + 2 / θ) / t := by
    rw [one_lt_div ht0]
    have : 0 < 2 / θ := by positivity
    linarith [min_le_left 1 (u ^ 2 * ρ / 8)]
  have hlogM := Real.log_pos hMt
  set η : ℝ := t / Real.log ((1 + 2 / θ) / t) with hη
  have hη0 : 0 < η := by positivity
  refine ⟨L, u / 8, η, min 1 (u ^ 2 * ρ / 4), by positivity, by linarith, hη0,
    lt_min one_pos (by positivity), fun n d hn hd1 hd2 => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  set κ := min 1 (u ^ 2 * ρ / 4) with hκ
  have hsub : {X : Matrix (Fin n) (Fin d) ℝ | ¬ Tame ((√n)⁻¹ • X) L (u / 8) (η * n)} ⊆
      {X | 2 * √(s * n) < ‖oper X‖} ∪
      {X | ∃ I : Finset (Fin n), (I.card : ℝ) ≤ η * n ∧
        ∃ v : EuclideanSpace ℝ I, ‖v‖ = 1 ∧ ∀ z : EuclideanSpace ℝ I, ‖v - z‖ ≤ θ →
          (Xᵀ *ᵥ ext0 I z) ⬝ᵥ (Xᵀ *ᵥ ext0 I z) ≤ ‖z‖ ^ 2 * (1 / 2 * d)} := by
    intro X hX
    by_contra hno
    rw [Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt] at hno
    obtain ⟨hop, hsp⟩ := hno
    refine hX ?_
    have hB : ∀ v : Fin d → ℝ, (X *ᵥ v) ⬝ᵥ (X *ᵥ v) ≤ (L * √n) ^ 2 * (v ⬝ᵥ v) := by
      intro v
      have h1 := oper_sq X (WithLp.toLp 2 v)
      have h2 := dot_norm (WithLp.toLp 2 v)
      rw [WithLp.ofLp_toLp] at h1 h2
      rw [← h1, h2, ← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) (((oper X).le_opNorm _).trans ?_) 2
      refine mul_le_mul_of_nonneg_right (hop.trans ?_) (norm_nonneg _)
      rw [Real.sqrt_mul hs0.le, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hsn.le
    have hBt := trans_bound hB
    constructor
    · intro v
      rw [← dot_sq, ← dot_sq, smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hn'.le, inv_mul_le_iff₀ hn']
      refine (hB v).trans (le_of_eq ?_)
      rw [mul_pow, Real.sq_sqrt hn'.le]; ring
    · intro v I hI hv
      rw [← dot_sq, ← dot_sq, transpose_smul, smul_mulVec, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hn'.le,
        le_inv_mul_iff₀ hn']
      set z : EuclideanSpace ℝ I := WithLp.toLp 2 fun i => v i with hz
      have hvz : ext0 I z = v := by
        ext i
        by_cases h : i ∈ I
        · simp [ext0, h, hz]
        · simp [ext0, h, hv i h]
      rcases eq_or_ne z 0 with h0 | h0
      · have : v = 0 := by rw [← hvz, h0]; ext i; simp [ext0]
        simp [this]
      have hzn : 0 < ‖z‖ := norm_pos_iff.2 h0
      -- the net point
      have h1 : ¬ ∀ w : EuclideanSpace ℝ I, ‖(‖z‖⁻¹ • z) - w‖ ≤ θ →
          (Xᵀ *ᵥ ext0 I w) ⬝ᵥ (Xᵀ *ᵥ ext0 I w) ≤ ‖w‖ ^ 2 * (1 / 2 * d) := fun h =>
        hsp ⟨I, hI, ‖z‖⁻¹ • z, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzn.ne'], h⟩
      push Not at h1
      obtain ⟨w, hw1, hw2⟩ := h1
      set e : EuclideanSpace ℝ I := ‖z‖⁻¹ • z with he
      have hen : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzn.ne']
      have hwn : 7 / 8 ≤ ‖w‖ := by
        have := norm_sub_norm_le e w
        rw [hen] at this; linarith
      -- norms of images
      set N : EuclideanSpace ℝ I → ℝ := fun x => ‖oper Xᵀ (WithLp.toLp 2 (ext0 I x))‖ with hN
      have hN2 : ∀ x, N x ^ 2 = (Xᵀ *ᵥ ext0 I x) ⬝ᵥ (Xᵀ *ᵥ ext0 I x) := fun x => oper_sq _ _
      have hN0 : ∀ x, 0 ≤ N x := fun x => norm_nonneg _
      have h2 : N (e - w) ≤ L * √n * θ := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [hN2, mul_pow _ θ]
        refine (hBt _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [ext0_dot]; exact pow_le_pow_left₀ (norm_nonneg _) hw1 2
      have h3 : 7 / 16 * u * √n ≤ N w := by
        refine le_of_sq_le_sq ?_ (hN0 w)
        rw [hN2, mul_pow, Real.sq_sqrt hn'.le]
        refine le_trans ?_ hw2.le
        have h4 : (7 / 8 : ℝ) ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hwn 2
        calc (7 / 16 * u) ^ 2 * (n : ℝ) = (7 / 8) ^ 2 * (1 / 2 * (u ^ 2 / 2 * n)) := by ring
          _ ≤ ‖w‖ ^ 2 * (1 / 2 * d) := by gcongr
      have h4 : N w ≤ N e + N (e - w) := by
        have h5 : WithLp.toLp 2 (ext0 I w) = WithLp.toLp 2 (ext0 I e) -
            WithLp.toLp 2 (ext0 I (e - w)) := by
          rw [ext0_sub, ← WithLp.toLp_sub, sub_sub_cancel]
        simp only [hN]
        rw [h5, map_sub]; exact norm_sub_le _ _
      have h5 : L * √n * θ = u / 8 * √n := by rw [hθ]; field_simp
      have h6 : u / 8 * √n ≤ N e := by
        rw [h5] at h2
        have : 0 < u * √n := by positivity
        linarith
      have h7 : (u / 8) ^ 2 * n ≤ N e ^ 2 := by
        calc (u / 8) ^ 2 * (n : ℝ) = (u / 8 * √n) ^ 2 := by rw [mul_pow, Real.sq_sqrt hn'.le]
          _ ≤ _ := pow_le_pow_left₀ (by positivity) h6 2
      have h8 : ext0 I e = ‖z‖⁻¹ • v := by
        rw [← hvz]; ext i
        by_cases h : i ∈ I <;> simp [ext0, h, he]
      rw [hN2, h8, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← sq, inv_pow, le_inv_mul_iff₀ (by positivity)] at h7
      have h9 : v ⬝ᵥ v = ‖z‖ ^ 2 := by rw [← hvz, ext0_dot]
      rw [h9]
      linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have h1 := oper_tail (d := d) hn hs1
  have h2 := sparse_tail (n := n) (d := d) (η := η) hθ0 (by linarith) ht0 (min_le_left _ _)
  refine (add_le_add h1 h2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (5 : ℝ) ^ d * Real.exp (-(n * rate s)) ≤ Real.exp (-(κ * n)) := by
    rw [show (5 : ℝ) ^ d = Real.exp (d * Real.log 5) by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)], ← Real.exp_add, Real.exp_le_exp]
    have h4 : d * Real.log 5 ≤ 2 * u ^ 2 * n * Real.log 5 := by gcongr
    have h5 := mul_le_mul_of_nonneg_left hrs hn'.le
    have h6 : κ * n ≤ 1 * n := by gcongr; exact min_le_left _ _
    linarith
  have h4 : Real.exp (n * (t + η * Real.log ((1 + 2 / θ) / t))) * Real.exp (-(d * ρ)) ≤
      Real.exp (-(κ * n)) := by
    rw [← Real.exp_add, Real.exp_le_exp, hη, div_mul_cancel₀ _ hlogM.ne']
    have h5 : t * n ≤ u ^ 2 * ρ / 8 * n := by gcongr; exact min_le_right _ _
    have h6 : κ * n ≤ u ^ 2 * ρ / 4 * n := by gcongr; exact min_le_right _ _
    have h7 := mul_le_mul_of_nonneg_right hd1 hρ0.le
    linarith
  linarith

end Band
