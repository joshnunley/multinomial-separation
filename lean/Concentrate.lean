import Root

/-! **Concentration.** Lipschitz functions of one or two Gaussian matrices are near their means,
and the mean of a minimum of finitely many such functions is near the minimum of the means. -/

open MeasureTheory ProbabilityTheory Matrix Real Set Access.Hull Access.Exposure
open scoped Topology ENNReal

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

/-- The function is concentrated about its mean at the scale `L`. -/
structure Conc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℝ) (L : ℝ) : Prop where
  mem : MemLp F 2 μ
  var : ∫ ω, (F ω - ∫ x, F x ∂μ) ^ 2 ∂μ ≤ 4 * L ^ 2
  low : ∀ (S : Set Ω) (a b : ℝ), MeasurableSet S → 0 < b → (∀ ω ∈ S, F ω ≤ a) →
    rexp (-b) ≤ μ.real S → ∫ x, F x ∂μ ≤ a + 3 * L * √b

namespace Conc
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → ℝ} {L : ℝ}

theorem int (h : Conc μ F L) : Integrable F μ := h.mem.integrable one_le_two

theorem dev_mem (h : Conc μ F L) : MemLp (fun ω => F ω - ∫ x, F x ∂μ) 2 μ := h.mem.sub (memLp_const _)

theorem abs_dev (h : Conc μ F L) (hL : 0 ≤ L) : ∫ ω, |F ω - ∫ x, F x ∂μ| ∂μ ≤ 2 * L := by
  have i1 : Integrable (fun ω => |F ω - ∫ x, F x ∂μ|) μ := (h.int.sub (integrable_const _)).abs
  have i2 : Integrable (fun ω => (F ω - ∫ x, F x ∂μ) ^ 2) μ := h.dev_mem.integrable_sq
  rcases eq_or_lt_of_le hL with h0 | h0
  · have z : ∫ ω, (F ω - ∫ x, F x ∂μ) ^ 2 ∂μ = 0 := le_antisymm (h.var.trans (by rw [← h0]; norm_num))
      (integral_nonneg fun _ => sq_nonneg _)
    have z2 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) i2).1 z
    refine le_of_eq ?_
    rw [← h0, mul_zero]
    refine integral_eq_zero_of_ae (z2.mono fun ω hω => ?_)
    have : F ω - ∫ x, F x ∂μ = 0 := by simpa using hω
    simp [this]
  · have pt : ∀ ω, |F ω - ∫ x, F x ∂μ| ≤ (4 * L)⁻¹ * (F ω - ∫ x, F x ∂μ) ^ 2 + L := fun ω => by
      have e : (4 * L)⁻¹ * (F ω - ∫ x, F x ∂μ) ^ 2 + L - |F ω - ∫ x, F x ∂μ| =
          (4 * L)⁻¹ * (|F ω - ∫ x, F x ∂μ| - 2 * L) ^ 2 := by
        rw [← sq_abs (F ω - ∫ x, F x ∂μ)]
        field_simp
        ring
      have : 0 ≤ (4 * L)⁻¹ * (|F ω - ∫ x, F x ∂μ| - 2 * L) ^ 2 := by positivity
      linarith
    refine (integral_mono i1 ((i2.const_mul _).add (integrable_const _)) pt).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (i2.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    have := mul_le_mul_of_nonneg_left h.var (show 0 ≤ (4 * L)⁻¹ by positivity)
    have e : (4 * L)⁻¹ * (4 * L ^ 2) = L := by field_simp
    linarith

/-- Chebyshev's inequality. -/
theorem tail (h : Conc μ F L) {t : ℝ} (t0 : 0 < t) :
    μ.real {ω | t ≤ |F ω - ∫ x, F x ∂μ|} ≤ 4 * L ^ 2 / t ^ 2 := by
  have i2 : Integrable (fun ω => (F ω - ∫ x, F x ∂μ) ^ 2) μ := h.dev_mem.integrable_sq
  have m := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) i2 (t ^ 2)
  have e : {ω | t ^ 2 ≤ (F ω - ∫ x, F x ∂μ) ^ 2} = {ω | t ≤ |F ω - ∫ x, F x ∂μ|} := by
    ext ω
    simp only [mem_ofPred_eq]
    rw [← sq_abs (F ω - _), pow_le_pow_iff_left₀ t0.le (abs_nonneg _) two_ne_zero]
  rw [e] at m
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact m.trans h.var

theorem high (h : Conc μ F L) {t : ℝ} (t0 : 0 < t) :
    μ.real {ω | ∫ x, F x ∂μ + t ≤ F ω} ≤ 4 * L ^ 2 / t ^ 2 :=
  (measureReal_mono fun ω hω => (by
    change t ≤ |_|
    have : ∫ x, F x ∂μ + t ≤ F ω := hω
    exact le_trans (by linarith) (le_abs_self _))).trans (h.tail t0)

theorem below (h : Conc μ F L) {t : ℝ} (t0 : 0 < t) :
    μ.real {ω | F ω ≤ ∫ x, F x ∂μ - t} ≤ 4 * L ^ 2 / t ^ 2 :=
  (measureReal_mono fun ω hω => (by
    change t ≤ |_|
    have : F ω ≤ ∫ x, F x ∂μ - t := hω
    exact le_trans (by linarith) (neg_le_abs (F ω - ∫ x, F x ∂μ)))).trans (h.tail t0)

/-- The mean of the smallest of finitely many concentrated functions. -/
theorem min_mean {ι : Type*} [Fintype ι] [Nonempty ι] {F : ι → Ω → ℝ} (h : ∀ i, Conc μ (F i) L)
    (hL : 0 ≤ L) {a : ℝ} (ha : ∀ i, a ≤ ∫ x, F i x ∂μ) {g : Ω → ℝ} (ig : Integrable g μ)
    (hg : ∀ ω, ∃ i, F i ω ≤ g ω) : a - Fintype.card ι * (2 * L) ≤ ∫ ω, g ω ∂μ := by
  have ii : ∀ i, Integrable (fun ω => |F i ω - ∫ x, F i x ∂μ|) μ := fun i =>
    ((h i).int.sub (integrable_const _)).abs
  have pt : ∀ ω, a - ∑ i, |F i ω - ∫ x, F i x ∂μ| ≤ g ω := fun ω => by
    obtain ⟨i, hi⟩ := hg ω
    have h1 := Finset.single_le_sum (f := fun i => |F i ω - ∫ x, F i x ∂μ|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := neg_abs_le (F i ω - ∫ x, F i x ∂μ)
    have h3 := ha i
    linarith
  have s := integral_mono ((integrable_const a).sub (integrable_finsetSum _ fun i _ => ii i)) ig pt
  simp only [Pi.sub_apply] at s
  rw [integral_sub (integrable_const _) (integrable_finsetSum _ fun i _ => ii i), integral_const,
    probReal_univ, one_smul, integral_finsetSum _ fun i _ => ii i] at s
  have b : ∑ i, ∫ ω, |F i ω - ∫ x, F i x ∂μ| ∂μ ≤ ∑ _i : ι, 2 * L :=
    Finset.sum_le_sum fun i _ => (h i).abs_dev hL
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at b
  linarith

end Conc

variable {m d s t : Type} [Fintype m] [Fintype d] [Fintype s] [Fintype t]

theorem conc_one {f : Matrix m d ℝ → ℝ} {L : ℝ} (L0 : 0 < L)
    (hf : ∀ X Y, |f X - f Y| ≤ L * √(sqn (X - Y))) : Conc (gmat m d) f L :=
  let h := concentrates L0 hf
  ⟨h.1, h.2.1, h.2.2⟩

/-- The law of two independent Gaussian matrices with the same number of columns. -/
def two (m d s : Type) [Fintype m] [Fintype d] [Fintype s] : Measure (Matrix m s ℝ × Matrix d s ℝ) :=
  (gmat m s).prod (gmat d s)

instance : IsProbabilityMeasure (two m d s) := by unfold two; infer_instance

/-- The two blocks of a matrix with `m + d` rows. -/
def halves (M : Matrix (m ⊕ d) s ℝ) : Matrix m s ℝ × Matrix d s ℝ :=
  (Matrix.of fun i j => M (.inl i) j, Matrix.of fun i j => M (.inr i) j)

theorem halves_law : MeasurePreserving (halves (m := m) (d := d) (s := s)) (gmat (m ⊕ d) s) (two m d s) :=
  measurePreserving_sumPiEquivProdPi (X := fun _ : m ⊕ d => s → ℝ) fun _ => Access.Exposure.gv s

theorem halves_sqn (M N : Matrix (m ⊕ d) s ℝ) :
    sqn (M - N) = sqn ((halves M).1 - (halves N).1) + sqn ((halves M).2 - (halves N).2) := by
  unfold sqn
  rw [Fintype.sum_sum_type]
  rfl

theorem conc_two {F : Matrix m s ℝ × Matrix d s ℝ → ℝ} {L : ℝ} (L0 : 0 < L)
    (hF : ∀ p q, |F p - F q| ≤ L * √(sqn (p.1 - q.1) + sqn (p.2 - q.2))) (mF : Measurable F) :
    Conc (two m d s) F L := by
  have c : Conc (gmat (m ⊕ d) s) (fun M => F (halves M)) L := conc_one L0 fun M N => by
    rw [halves_sqn]
    exact hF _ _
  have hl := halves_law (m := m) (d := d) (s := s)
  have e : ∫ x, F x ∂(two m d s) = ∫ M, F (halves M) ∂(gmat (m ⊕ d) s) := by
    rw [← hl.map_eq, integral_map hl.measurable.aemeasurable mF.aestronglyMeasurable]
  refine ⟨?_, ?_, fun S a b mS b0 hS hp => ?_⟩
  · rw [← hl.map_eq, memLp_map_measure_iff mF.aestronglyMeasurable hl.measurable.aemeasurable]
    exact c.mem
  · rw [e, ← hl.map_eq, integral_map hl.measurable.aemeasurable
      ((mF.sub_const _).pow_const 2).aestronglyMeasurable]
    exact c.var
  · rw [e]
    refine c.low (halves ⁻¹' S) a b (hl.measurable mS) b0 (fun M hM => hS _ hM) ?_
    rwa [measureReal_def, hl.measure_preimage mS.nullMeasurableSet]

/-- The mean squared norm of a Gaussian matrix is its number of entries. -/
theorem mean_sqn : Integrable (fun G : Matrix m s ℝ => sqn G) (gmat m s) ∧
    ∫ G, sqn G ∂(gmat m s) = Fintype.card m * Fintype.card s := by
  classical
  have e : ∀ G : Matrix m s ℝ, sqn G = ∑ i, ∑ j, dot (Matrix.single i j (1 : ℝ)) G ^ 2 := fun G => by
    unfold sqn
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : dot (Matrix.single i j (1 : ℝ)) G = G i j := by
      unfold dot
      simp [Matrix.single_apply, ite_and]
    rw [this]
  have i1 : ∀ i j, Integrable (fun G : Matrix m s ℝ => dot (Matrix.single i j (1 : ℝ)) G ^ 2) (gmat m s) :=
    fun i j => (memLp_dot 2 _).integrable_sq
  have v : ∀ (i : m) (j : s), sqn (Matrix.single i j (1 : ℝ)) = 1 := fun i j => by
    unfold sqn
    simp [Matrix.single_apply, ite_and]
  constructor
  · simp only [e]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i1 i j
  · simp only [e]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i1 i j]
    simp only [integral_finsetSum _ fun j _ => i1 _ j, integral_dot_sq, v]
    simp

end MNL
