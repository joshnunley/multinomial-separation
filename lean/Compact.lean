import Concentrate
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! **Extreme values over compact spaces**, and the closed sets of matrices used below. -/

open MeasureTheory ProbabilityTheory Matrix Real Set Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

section extreme
variable {P X : Type*} [TopologicalSpace P] [CompactSpace P] [Nonempty P] [TopologicalSpace X]

theorem inf_bdd {φ : P → ℝ} (h : Continuous φ) : BddBelow (range φ) := (isCompact_range h).bddBelow
theorem sup_bdd {φ : P → ℝ} (h : Continuous φ) : BddAbove (range φ) := (isCompact_range h).bddAbove

theorem inf_le {φ : P → ℝ} (h : Continuous φ) (p : P) : ⨅ q, φ q ≤ φ p := ciInf_le (inf_bdd h) p
theorem le_sup {φ : P → ℝ} (h : Continuous φ) (p : P) : φ p ≤ ⨆ q, φ q := le_ciSup (sup_bdd h) p

theorem inf_att {φ : P → ℝ} (h : Continuous φ) : ∃ p, φ p = ⨅ q, φ q := by
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty h.continuousOn
  exact ⟨p, le_antisymm (le_ciInf fun q => hp (mem_univ q)) (inf_le h p)⟩

theorem sup_att {φ : P → ℝ} (h : Continuous φ) : ∃ p, φ p = ⨆ q, φ q := by
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty h.continuousOn
  exact ⟨p, le_antisymm (le_sup h p) (ciSup_le fun q => hp (mem_univ q))⟩

theorem inf_close {φ ψ : P → ℝ} (h1 : Continuous φ) (h2 : Continuous ψ) {c : ℝ}
    (h : ∀ p, |φ p - ψ p| ≤ c) : |(⨅ p, φ p) - ⨅ p, ψ p| ≤ c := by
  obtain ⟨p, hp⟩ := inf_att h1
  obtain ⟨q, hq⟩ := inf_att h2
  have a := inf_le h1 q
  have b := inf_le h2 p
  have c1 := abs_le.1 (h p)
  have c2 := abs_le.1 (h q)
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem sup_close {φ ψ : P → ℝ} (h1 : Continuous φ) (h2 : Continuous ψ) {c : ℝ}
    (h : ∀ p, |φ p - ψ p| ≤ c) : |(⨆ p, φ p) - ⨆ p, ψ p| ≤ c := by
  obtain ⟨p, hp⟩ := sup_att h1
  obtain ⟨q, hq⟩ := sup_att h2
  have a := le_sup h1 q
  have b := le_sup h2 p
  have c1 := abs_le.1 (h p)
  have c2 := abs_le.1 (h q)
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem inf_cont {φ : X → P → ℝ} (h : Continuous fun q : X × P => φ q.1 q.2) :
    Continuous fun x => ⨅ p, φ x p := by
  have := isCompact_univ.continuous_sInf (K := (univ : Set P)) (f := φ) h
  simpa only [image_univ, iInf] using this

theorem sup_cont {φ : X → P → ℝ} (h : Continuous fun q : X × P => φ q.1 q.2) :
    Continuous fun x => ⨆ p, φ x p := by
  have := isCompact_univ.continuous_sSup (K := (univ : Set P)) (f := φ) h
  simpa only [image_univ, iSup] using this

end extreme

variable {m d s t : Type} [Fintype m] [Fintype d] [Fintype s] [Fintype t] [DecidableEq s]

instance : BorelSpace (Matrix m s ℝ) := inferInstanceAs (BorelSpace (m → s → ℝ))
instance : SecondCountableTopology (Matrix m s ℝ) := inferInstanceAs (SecondCountableTopology (m → s → ℝ))
instance : Nonempty (contractions m s) := ⟨⟨0, zero_mem⟩⟩
instance : CompactSpace (contractions m s) := isCompact_iff_compactSpace.1 isCompact_contractions
instance : CompactSpace (frames m s) := isCompact_iff_compactSpace.1 isCompact_frames

theorem isClosed_psd : IsClosed {R : Matrix s s ℝ | R.PosSemidef} := by
  have e : {R : Matrix s s ℝ | R.PosSemidef} =
      {R | Rᵀ = R} ∩ ⋂ x : s → ℝ, {R | 0 ≤ x ⬝ᵥ (R *ᵥ x)} := by
    ext R
    simp only [mem_ofPred_eq, posSemidef_iff_dotProduct_mulVec, mem_inter_iff, mem_iInter, star_trivial,
      IsHermitian, conjTranspose_eq_transpose_of_trivial]
  rw [e]
  refine (isClosed_eq continuous_id.matrix_transpose continuous_id).inter
    (isClosed_iInter fun x => isClosed_le continuous_const ?_)
  exact continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)

/-- The positive semidefinite matrices of bounded size. -/
def roots (s : Type) [Fintype s] (C : ℝ) : Set (Matrix s s ℝ) := {R | R.PosSemidef ∧ sqn R ≤ C ^ 2}

theorem isCompact_roots (C : ℝ) : IsCompact (roots s C) :=
  compact_sqn (isClosed_psd.inter (isClosed_le continuous_sqn continuous_const)) fun _ h => h.2

theorem zero_mem_roots (C : ℝ) : (0 : Matrix s s ℝ) ∈ roots s C :=
  ⟨PosSemidef.zero, by rw [sqn_zero]; positivity⟩

/-- A contraction leaves room for an independent part. -/
theorem room {U : Matrix m s ℝ} (hU : U ∈ contractions m s) : (1 - Uᵀ * U).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_one, transpose_mul,
      transpose_transpose]
  · rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec, dotProduct_mulVec x Uᵀ,
      vecMul_transpose]
    exact sub_nonneg.2 (hU x)

/-! ### Mixtures of independent Gaussian matrices -/

/-- The two blocks of columns. -/
def sides (M : Matrix d (s ⊕ t) ℝ) : Matrix d s ℝ × Matrix d t ℝ :=
  (Matrix.of fun i j => M i (.inl j), Matrix.of fun i j => M i (.inr j))

theorem sides_law : MeasurePreserving (sides (d := d) (s := s) (t := t)) (gmat d (s ⊕ t))
    ((gmat d s).prod (gmat d t)) := by
  have h1 : MeasurePreserving (fun M : d → (s ⊕ t → ℝ) => fun i =>
      (MeasurableEquiv.sumPiEquivProdPi fun _ : s ⊕ t => ℝ) (M i)) (Measure.pi fun _ => gv (s ⊕ t))
      (Measure.pi fun _ : d => (gv s).prod (gv t)) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_sumPiEquivProdPi (X := fun _ : s ⊕ t => ℝ)
      fun _ => gaussianReal 0 1
  exact (measurePreserving_arrowProdEquivProdArrow (s → ℝ) (t → ℝ) d (fun _ => gv s) fun _ => gv t).comp h1

/-- Weights with total square one mix two independent Gaussian matrices into one. -/
theorem mix_law {S T : Matrix s s ℝ} (h : Sᵀ * S + Tᵀ * T = 1) :
    MeasurePreserving (fun p : Matrix d s ℝ × Matrix d s ℝ => p.1 * S + p.2 * T)
      ((gmat d s).prod (gmat d s)) (gmat d s) := by
  have e := map_rmul (m := d) (fromRows S T) (1 : Matrix s s ℝ) (by
    rw [transpose_fromRows, fromCols_mul_fromRows, h, transpose_one, Matrix.one_mul])
  have c : Continuous fun p : Matrix d s ℝ × Matrix d s ℝ => p.1 * S + p.2 * T :=
    (continuous_fst.matrix_mul continuous_const).add (continuous_snd.matrix_mul continuous_const)
  have mc : Measurable fun p : Matrix d s ℝ × Matrix d s ℝ => p.1 * S + p.2 * T :=
    ((measurable_rmul S).comp measurable_fst).add ((measurable_rmul T).comp measurable_snd)
  refine ⟨mc, ?_⟩
  rw [← (sides_law (d := d) (s := s) (t := s)).map_eq, Measure.map_map mc sides_law.measurable]
  have e1 : (fun p : Matrix d s ℝ × Matrix d s ℝ => p.1 * S + p.2 * T) ∘ sides = fun X => X * fromRows S T := by
    funext X
    have : X = fromCols (sides X).1 (sides X).2 := by
      ext i (j | j) <;> rfl
    conv_rhs => rw [this, fromCols_mul_fromRows]
    rfl
  rw [e1, e]
  simp only [Matrix.mul_one]
  exact Measure.map_id

/-- The mean squared norm of a product with a Gaussian matrix. -/
theorem mean_mul (Q : Matrix d s ℝ) : Integrable (fun H : Matrix d t ℝ => sqn (Hᵀ * Q)) (gmat d t) ∧
    ∫ H, sqn (Hᵀ * Q) ∂(gmat d t) = Fintype.card t * sqn Q := by
  classical
  let P (a : t) (b : s) : Matrix d t ℝ := Matrix.of fun i j => if j = a then Q i b else 0
  have e : ∀ H : Matrix d t ℝ, sqn (Hᵀ * Q) = ∑ a, ∑ b, dot (P a b) H ^ 2 := fun H => by
    unfold sqn
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    unfold dot
    simp only [P, of_apply, Matrix.mul_apply, transpose_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have i1 : ∀ a b, Integrable (fun H : Matrix d t ℝ => dot (P a b) H ^ 2) (gmat d t) :=
    fun a b => (memLp_dot 2 _).integrable_sq
  have v : ∀ a b, sqn (P a b) = ∑ i, Q i b ^ 2 := fun a b => by
    unfold sqn
    simp [P, ite_pow]
  constructor
  · simp only [e]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i1 i j
  · simp only [e]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i1 i j]
    simp only [integral_finsetSum _ fun j _ => i1 _ j, integral_dot_sq, v]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold sqn
    rw [Finset.sum_comm]

/-- Markov's inequality in the form used below. -/
theorem markov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (h0 : ∀ ω, 0 ≤ f ω)
    (hi : Integrable f μ) {a : ℝ} (ha : 0 < a) : μ.real {ω | a ≤ f ω} ≤ (∫ ω, f ω ∂μ) / a := by
  rw [le_div_iff₀ ha, mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall h0) hi a

/-- A set whose slices are large over a set `A` is large. -/
theorem slices {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ν : Measure Ω'} [IsFiniteMeasure ν] {W : Set (Ω × Ω')} (mW : MeasurableSet W) {A : Set Ω} {c : ℝ} (c0 : 0 ≤ c)
    (h : ∀ x ∈ A, c ≤ ν.real {y | (x, y) ∈ W}) : c * μ.real A ≤ (μ.prod ν).real W := by
  have h1 := mul_meas_ge_le_lintegral (μ := μ) (measurable_measure_prodMk_left (ν := ν) mW) (ENNReal.ofReal c)
  rw [← Measure.prod_apply mW] at h1
  have h2 : A ⊆ {x | ENNReal.ofReal c ≤ ν (Prod.mk x ⁻¹' W)} := fun x hx => by
    change ENNReal.ofReal c ≤ ν (Prod.mk x ⁻¹' W)
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν (Prod.mk x ⁻¹' W))]
    exact ENNReal.ofReal_le_ofReal (h x hx)
  have h3 := ENNReal.toReal_mono (measure_ne_top _ _) ((mul_le_mul_right (measure_mono h2) _).trans h1)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal c0] at h3

end MNL
