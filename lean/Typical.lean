import Code
import Frames
import Access.Smooth

/-! **Typical samples.** The empirical law of the normal vectors, the marks and the labels is close to
the population law, and the second Gaussian block is nearly orthogonal. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {s η κ : Type} [Fintype s] [DecidableEq s] [Fintype η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]

/-- The sample of labels and marks. -/
abbrev Rows (η κ : Type) (n : ℕ) := Fin n → Row η κ

/-- The matrix of marks. -/
def marks {n : ℕ} (τ : Rows η κ n) : Matrix (Fin n) η ℝ := Matrix.of fun i => (τ i).1

/-- The law of the data: independent rows and an independent normal feature matrix. -/
def data (ρ : Measure (Row η κ)) (n d : ℕ) : Measure (Rows η κ n × Matrix (Fin n) (Fin d) ℝ) :=
  (Measure.pi fun _ : Fin n => ρ).prod (gmat (Fin n) (Fin d))

/-- The law of the rows and the two auxiliary blocks. -/
def side (s : Type) [Fintype s] (ρ : Measure (Row η κ)) (n d : ℕ) :
    Measure (Rows η κ n × (Matrix (Fin n) s ℝ × Matrix (Fin d) s ℝ)) :=
  (Measure.pi fun _ : Fin n => ρ).prod (two (Fin n) (Fin d) s)

variable {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ]

instance (n d : ℕ) : IsProbabilityMeasure (data ρ n d) := by unfold data; infer_instance
instance (n d : ℕ) : IsProbabilityMeasure (side s ρ n d) := by unfold side; infer_instance

/-- The entries of the normalized Gram matrix minus the identity. -/
def spare {d : ℕ} (H : Matrix (Fin d) s ℝ) (j k : s) : ℝ := (d : ℝ)⁻¹ * ∑ i, H i j * H i k - (1 : Matrix s s ℝ) j k

/-- Rows whose empirical law is far from the population. -/
def farRows (ρ : Measure (Row η κ)) (n : ℕ) (e : ℝ) : Set (Fin n → (s → ℝ) × Row η κ) :=
  {w | ENNReal.ofReal e ≤ W2 ((unif n).map fun i => code (w i)) ((base s ρ).map code)}

/-- The atypical event. -/
def odd (ρ : Measure (Row η κ)) (n d : ℕ) (e : ℝ) : Set (Rows η κ n × (Matrix (Fin n) s ℝ × Matrix (Fin d) s ℝ)) :=
  {x | (fun i => (x.2.1 i, x.1 i)) ∈ farRows (s := s) ρ n e} ∪ ⋃ j : s, ⋃ k : s, {x | e ≤ |spare x.2.2 j k|}

theorem code_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → (s → ℝ) × Row η κ} (mf : Measurable f)
    (h1 : MemLp (fun ω => (f ω).1) 2 μ) (h2 : MemLp (fun ω => (f ω).2.1) 2 μ) : MemLp (fun ω => code (f ω)) 2 μ := by
  refine memLp_pi_iff.2 fun i => ?_
  obtain ⟨j, hj⟩ : ∃ j, j = (Fintype.equivFin (s ⊕ η ⊕ κ)).symm i := ⟨_, rfl⟩
  change MemLp (fun ω => raw (f ω) ((Fintype.equivFin (s ⊕ η ⊕ κ)).symm i)) 2 μ
  rw [← hj]
  rcases j with j | j | l
  · exact memLp_pi_iff.1 h1 j
  · exact memLp_pi_iff.1 h2 j
  · refine MemLp.of_bound (((continuous_apply (Sum.inr (Sum.inr l) : s ⊕ η ⊕ κ)).comp raw_cont).measurable.comp mf).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => ?_)
    change ‖(if l = (f ω).2.2 then (√2)⁻¹ else 0 : ℝ)‖ ≤ 1
    split_ifs
    · rw [Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))
    · simp

theorem gv_two : MemLp (fun z : s → ℝ => z) 2 (gv s) :=
  memLp_pi_iff.2 fun i => (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving
    (measurePreserving_eval (fun _ : s => gaussianReal 0 1) i)

theorem base_two (hρ : MemLp (fun b : Row η κ => b.1) 2 ρ) :
    MemLp (fun p : (s → ℝ) × Row η κ => p.1) 2 (base s ρ) ∧ MemLp (fun p : (s → ℝ) × Row η κ => p.2.1) 2 (base s ρ) :=
  ⟨gv_two.comp_measurePreserving (measurePreserving_fst (μ := gv s) (ν := ρ)),
    hρ.comp_measurePreserving (measurePreserving_snd (μ := gv s) (ν := ρ))⟩

theorem join_law (n d : ℕ) : MeasurePreserving (fun x : Rows η κ n × (Matrix (Fin n) s ℝ × Matrix (Fin d) s ℝ) => fun i => (x.2.1 i, x.1 i))
    (side s ρ n d) (Measure.pi fun _ : Fin n => base s ρ) := by
  have h1 : MeasurePreserving (fun x : Rows η κ n × (Matrix (Fin n) s ℝ × Matrix (Fin d) s ℝ) => (x.2.1, x.1)) (side s ρ n d)
      ((gmat (Fin n) s).prod (Measure.pi fun _ : Fin n => ρ)) :=
    (Measure.measurePreserving_swap (μ := Measure.pi fun _ : Fin n => ρ) (ν := gmat (Fin n) s)).comp
      ((MeasurePreserving.id (Measure.pi fun _ : Fin n => ρ)).prod (measurePreserving_fst (μ := gmat (Fin n) s) (ν := gmat (Fin d) s)))
  exact (measurePreserving_arrowProdEquivProdArrow (s → ℝ) (Row η κ) (Fin n) (fun _ => gv s) (fun _ => ρ)).symm.comp h1

theorem farRows_meas {n : ℕ} (hn : 0 < n) (e : ℝ) : MeasurableSet (farRows (s := s) ρ n e) := by
  have h1 := Access.measurableSet_far hn {(base s ρ).map code} (ENNReal.ofReal e)
  have h3 : Measurable fun (w : Fin n → (s → ℝ) × Row η κ) (i : Fin n) => code (w i) :=
    measurable_pi_iff.2 fun i => code_cont.measurable.comp (measurable_pi_apply i)
  have h4 := h3 h1
  have e1 : farRows (s := s) ρ n e = (fun (w : Fin n → (s → ℝ) × Row η κ) (i : Fin n) => code (w i)) ⁻¹'
      {Y : Fin n → Fin (dims s η κ) → ℝ | ENNReal.ofReal e ≤ distW2 (rowLaw Y) {(base s ρ).map code}} := by
    ext w
    simp [farRows, distW2, rowLaw]
  rw [e1]
  exact h4

theorem slack_cont {d : ℕ} (j k : s) : Continuous fun H : Matrix (Fin d) s ℝ => spare H j k := by
  unfold spare
  refine (continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)).sub continuous_const
  exact (continuous_id.matrix_elem i j).mul (continuous_id.matrix_elem i k)

theorem odd_meas {n d : ℕ} (hn : 0 < n) (e : ℝ) : MeasurableSet (odd (s := s) ρ n d e) := by
  refine ((join_law (ρ := ρ) n d).measurable (farRows_meas hn e)).union ?_
  refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun k => ?_
  exact measurableSet_le measurable_const ((slack_cont j k).measurable.comp (measurable_snd.comp measurable_snd)).abs

theorem second_moment (j k : s) : ∫ z, z j * z k ∂(gv s) = (1 : Matrix s s ℝ) j k := by
  have e : ∀ z : s → ℝ, z j * z k = ((z ⬝ᵥ (Pi.single j 1 + Pi.single k 1)) ^ 2 - (z ⬝ᵥ Pi.single j 1) ^ 2 - (z ⬝ᵥ Pi.single k 1) ^ 2) / 2 := fun z => by
    rw [dotProduct_add, dotProduct_single_one, dotProduct_single_one]; ring
  have i1 := gv_dot_sq (Pi.single j 1 + Pi.single k 1 : s → ℝ)
  have i2 := gv_dot_sq (Pi.single j 1 : s → ℝ)
  have i3 := gv_dot_sq (Pi.single k 1 : s → ℝ)
  have i4 : Integrable (fun z : s → ℝ => (z ⬝ᵥ (Pi.single j 1 + Pi.single k 1)) ^ 2 - (z ⬝ᵥ Pi.single j 1) ^ 2) (gv s) := i1.1.sub i2.1
  simp only [e]
  rw [integral_div, integral_sub i4 i3.1, integral_sub i1.1 i2.1, i1.2, i2.2, i3.2]
  simp only [dotProduct_add, dotProduct_single_one, Matrix.one_apply, Pi.single_apply]
  by_cases h : j = k
  · subst h; norm_num
  · have h' : ¬k = j := fun h' => h h'.symm
    simp [h, h']

/-- Atypical samples are rare. -/
theorem odd_small (hρ : MemLp (fun b : Row η κ => b.1) 2 ρ) {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto D atTop atTop)
    {e : ℝ} (e0 : 0 < e) : Tendsto (fun j => (side s ρ (N j) (D j)).real (odd ρ (N j) (D j) e)) atTop (𝓝 0) := by
  have b2 := base_two (s := s) hρ
  have a1 : Tendsto (fun j => (Measure.pi fun _ : Fin (N j) => base s ρ).real (farRows ρ (N j) e)) atTop (𝓝 0) := by
    have := (empirical_prob (base s ρ) code_cont.measurable (code_two measurable_id b2.1 b2.2) e0).comp hN
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
    simpa [Function.comp_def, measureReal_def, farRows] using this
  have a2 : ∀ j k : s, Tendsto (fun i => (gmat (Fin (D i)) s).real {H | e ≤ |spare H j k|}) atTop (𝓝 0) := fun j k => by
    have m : Integrable (fun z : s → ℝ => z j * z k) (gv s) := (memLp_pi_iff.1 gv_two j).integrable_mul (memLp_pi_iff.1 gv_two k)
    have := (average_prob (gv s) (f := fun z => z j * z k) (by fun_prop) m e0).comp hD
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
    rw [second_moment] at this
    exact this
  have lim := a1.add (tendsto_finsetSum Finset.univ fun j _ => tendsto_finsetSum Finset.univ fun k _ => a2 j k)
  simp only [Finset.sum_const_zero, add_zero] at lim
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ lim
  filter_upwards [hN.eventually_gt_atTop 0] with i hi
  unfold odd
  refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
  · exact ((join_law (s := s) (ρ := ρ) (N i) (D i)).measureReal_preimage (farRows_meas hi e).nullMeasurableSet).le
  · refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun k _ => ?_)
    have mp : MeasurePreserving (fun x : Rows η κ (N i) × (Matrix (Fin (N i)) s ℝ × Matrix (Fin (D i)) s ℝ) => x.2.2) (side s ρ (N i) (D i))
        (gmat (Fin (D i)) s) :=
      (measurePreserving_snd (μ := gmat (Fin (N i)) s) (ν := gmat (Fin (D i)) s)).comp
        (measurePreserving_snd (μ := Measure.pi fun _ : Fin (N i) => ρ) (ν := two (Fin (N i)) (Fin (D i)) s))
    exact (mp.measureReal_preimage (measurableSet_le measurable_const (slack_cont j k).measurable.abs).nullMeasurableSet).le

/-- The operator bound for a nearly orthogonal block. -/
theorem gram_bound {d : ℕ} (hd : 0 < d) {H : Matrix (Fin d) s ℝ} {e : ℝ} (e0 : 0 ≤ e) (h : ∀ j k, |spare H j k| ≤ e) (u : Fin d → ℝ) :
    len (Hᵀ *ᵥ u) ≤ d * (1 + e * Fintype.card s) * len u := by
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = d * (1 + e * Fintype.card s) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  have h1 : ∀ v : s → ℝ, len (H *ᵥ v) ≤ c * len v := fun v => by
    have e1 : len (H *ᵥ v) = d * ∑ j, ∑ k, v j * v k * (spare H j k + (1 : Matrix s s ℝ) j k) := by
      unfold len
      have : ∀ j k, v j * v k * (spare H j k + (1 : Matrix s s ℝ) j k) = (d : ℝ)⁻¹ * ∑ i, (H i j * v j) * (H i k * v k) := fun j k => by
        unfold spare
        rw [sub_add_cancel, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp only [this, ← Finset.mul_sum]
      rw [← mul_assoc, mul_inv_cancel₀ d0.ne', one_mul]
      simp only [dotProduct, mulVec, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
    have e2 : ∑ j, ∑ k, v j * v k * (spare H j k + (1 : Matrix s s ℝ) j k) = ∑ j, ∑ k, v j * v k * spare H j k + len v := by
      unfold len dotProduct
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      simp [Matrix.one_apply]
    have e3 : ∑ j, ∑ k, v j * v k * spare H j k ≤ e * Fintype.card s * len v := by
      have t : ∑ j, ∑ k, v j * v k * spare H j k ≤ ∑ j, ∑ k, |v j| * |v k| * e := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (h j k) (by positivity)
      have t2 : ∑ j, ∑ k, |v j| * |v k| * e = e * (∑ j, |v j|) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      have t3 : (∑ j, |v j|) ^ 2 ≤ Fintype.card s * len v := by
        have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset s)) (f := fun j => |v j|)
        refine this.trans (le_of_eq ?_)
        rw [Finset.card_univ]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [sq_abs, sq]
      calc _ ≤ _ := t
        _ = _ := t2
        _ ≤ e * (Fintype.card s * len v) := mul_le_mul_of_nonneg_left t3 e0
        _ = _ := by ring
    rw [e1, e2, hc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ d0.le
    linarith
  have k : ((√c)⁻¹ • H) ∈ contractions (Fin d) s := fun v => by
    rw [smul_mulVec, smul_dotProduct, dotProduct_smul, smul_smul, ← mul_inv, Real.mul_self_sqrt c0.le, smul_eq_mul, inv_mul_le_iff₀ c0]
    exact h1 v
  have k' := transpose_mem k u
  rw [transpose_smul, smul_mulVec, smul_dotProduct, dotProduct_smul, smul_smul, ← mul_inv, Real.mul_self_sqrt c0.le, smul_eq_mul, inv_mul_le_iff₀ c0] at k'
  rw [← hc]
  exact k'

end MNL
