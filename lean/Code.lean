import Extract
import Access.Samples
import Mathlib.Topology.TietzeExtension

/-! **Joint laws of scores, marks and labels.** The joint space embeds isometrically in a Euclidean
space when a pair of distinct labels is at distance one. Convergence in quadratic Wasserstein
distance there is weak convergence with convergent second moments. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder BoundedContinuousFunction

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {s η κ : Type} [Fintype s] [DecidableEq s] [Fintype η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]

/-- The number of coordinates of the code. -/
abbrev dims (s η κ : Type) [Fintype s] [Fintype η] [Fintype κ] : ℕ := Fintype.card (s ⊕ η ⊕ κ)

/-- The code before renaming the coordinates: scores, marks, and the label as a corner of a simplex
of side one. -/
def raw (p : (s → ℝ) × Row η κ) : s ⊕ η ⊕ κ → ℝ :=
  Sum.elim p.1 (Sum.elim p.2.1 fun l => if l = p.2.2 then (√2)⁻¹ else 0)

/-- The code of a score, marks and a label. -/
def code (p : (s → ℝ) × Row η κ) : Fin (dims s η κ) → ℝ := fun i => raw p ((Fintype.equivFin _).symm i)

theorem code_dot (p q : (s → ℝ) × Row η κ) : len (code p - code q) = len (raw p - raw q) := by
  unfold len dotProduct
  exact Equiv.sum_comp (Fintype.equivFin (s ⊕ η ⊕ κ)).symm fun j => (raw p - raw q) j * (raw p - raw q) j

/-- The code is an isometry for the distance that is one between distinct labels. -/
theorem code_len (p q : (s → ℝ) × Row η κ) :
    len (code p - code q) = len (p.1 - q.1) + len (p.2.1 - q.2.1) + if p.2.2 = q.2.2 then 0 else 1 := by
  rw [code_dot]
  unfold len dotProduct raw
  simp only [Fintype.sum_sum_type, Pi.sub_apply, Sum.elim_inl, Sum.elim_inr]
  rw [add_assoc]
  congr 2
  have r2 : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  split_ifs with h
  · simp [h]
  · have e : ∀ l : κ, ((if l = p.2.2 then (√2)⁻¹ else 0) - if l = q.2.2 then (√2)⁻¹ else 0) *
        ((if l = p.2.2 then (√2)⁻¹ else 0) - if l = q.2.2 then (√2)⁻¹ else 0) =
        (if l = p.2.2 then (1 / 2 : ℝ) else 0) + if l = q.2.2 then (1 / 2 : ℝ) else 0 := fun l => by
      by_cases h1 : l = p.2.2
      · have h2 : ¬l = q.2.2 := fun h2 => h (h1 ▸ h2)
        rw [if_pos h1, if_pos h1, if_neg h2, if_neg h2, sub_zero, r2, add_zero]
      · by_cases h2 : l = q.2.2
        · rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2, zero_sub, neg_mul_neg, r2, zero_add]
        · rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2]; norm_num
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    norm_num

theorem raw_cont : Continuous (raw (s := s) (η := η) (κ := κ)) := by
  refine continuous_pi fun i => ?_
  rcases i with i | j | l
  · exact (continuous_apply i).comp continuous_fst
  · exact (continuous_apply j).comp (continuous_fst.comp continuous_snd)
  · exact (continuous_of_discreteTopology (f := fun m : κ => if l = m then (√2)⁻¹ else 0)).comp (continuous_snd.comp continuous_snd)

theorem code_cont : Continuous (code (s := s) (η := η) (κ := κ)) := continuous_pi fun _ => (continuous_apply _).comp raw_cont

theorem code_inj : Function.Injective (code (s := s) (η := η) (κ := κ)) := fun p q h => by
  have e := code_len p q
  rw [h, sub_self] at e
  have z : len (0 : Fin (dims s η κ) → ℝ) = 0 := by simp [len]
  rw [z] at e
  have n1 := len_nonneg (p.1 - q.1)
  have n2 := len_nonneg (p.2.1 - q.2.1)
  have zero : ∀ {ι : Type} [Fintype ι] {v w : ι → ℝ}, len (v - w) = 0 → v = w := fun {_} _ {v w} hv => by
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg ((v - w) j))).1 hv i (Finset.mem_univ i)
    exact sub_eq_zero.1 (mul_self_eq_zero.1 this)
  split_ifs at e with hl
  · exact Prod.ext (zero (by linarith)) (Prod.ext (zero (by linarith)) hl)
  · linarith

theorem code_closed : IsClosedEmbedding (code (s := s) (η := η) (κ := κ)) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap code_cont code_inj ?_
  refine (isProperMap_iff_isCompact_preimage.2 ⟨code_cont, fun K hK => ?_⟩).isClosedMap
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  have box : ∀ {ι : Type} [Fintype ι], IsCompact (Metric.closedBall (0 : ι → ℝ) C) := fun {ι} _ => isCompact_closedBall _ _
  have k : IsCompact (Metric.closedBall (0 : s → ℝ) C ×ˢ (Metric.closedBall (0 : η → ℝ) C ×ˢ (univ : Set κ))) := box.prod (box.prod isCompact_univ)
  refine k.of_isClosed_subset (hK.isClosed.preimage code_cont) fun p hp => ?_
  have hp' := hC _ hp
  have C0 : 0 ≤ C := (norm_nonneg _).trans hp'
  have b : ∀ i, |raw p i| ≤ C := fun i => by
    have := (norm_le_pi_norm (code p) (Fintype.equivFin _ i)).trans hp'
    simpa [code] using this
  refine ⟨?_, ?_, mem_univ _⟩
  · rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg C0).2 fun i => b (.inl i)
  · rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg C0).2 fun i => b (.inr (.inl i))

/-- Weak convergence can be tested on the codes. -/
theorem weak_of_code {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {Y : Type*} [TopologicalSpace Y] [NormalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} (hf : IsClosedEmbedding f) {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (h : Tendsto (fun n => lawOf (μ n : Measure X) hf.continuous.measurable) atTop (𝓝 (lawOf (ν : Measure X) hf.continuous.measurable))) :
    Tendsto μ atTop (𝓝 ν) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => ?_
  obtain ⟨G, -, hG⟩ := BoundedContinuousFunction.exists_extension_norm_eq_of_isClosedEmbedding F hf
  have e : ∀ μ : ProbabilityMeasure X, ∫ y, G y ∂(lawOf (μ : Measure X) hf.continuous.measurable : Measure Y) = ∫ x, F x ∂(μ : Measure X) := fun μ => by
    rw [← hG]
    exact integral_map hf.continuous.measurable.aemeasurable G.continuous.measurable.aestronglyMeasurable
  have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h G
  simpa only [e] using this

theorem len_cont {ι : Type} [Fintype ι] : Continuous fun v : ι → ℝ => len v := by unfold len dotProduct; fun_prop

theorem norm_sq_le_len {ι : Type} [Fintype ι] (v : ι → ℝ) : ‖v‖ ^ 2 ≤ len v := by
  have n0 : ‖v‖ ≤ √(len v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    rw [sq]
    exact Finset.single_le_sum (f := fun i => v i * v i) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact (pow_le_pow_left₀ (norm_nonneg _) n0 2).trans (Real.sq_sqrt (len_nonneg _)).le

/-- Convergence in quadratic Wasserstein distance gives weak convergence and convergent second
moments. -/
theorem of_W2 {r : ℕ} {μ : ℕ → ProbabilityMeasure (Fin r → ℝ)} {ν : ProbabilityMeasure (Fin r → ℝ)}
    (h1 : ∀ n, MemLp (fun x => x) 2 (μ n : Measure (Fin r → ℝ))) (h2 : MemLp (fun x => x) 2 (ν : Measure (Fin r → ℝ)))
    {e : ℕ → ℝ} (e0 : ∀ n, 0 ≤ e n) (he : Tendsto e atTop (𝓝 0)) (h : ∀ n, W2 (μ n : Measure (Fin r → ℝ)) ν < ENNReal.ofReal (e n)) :
    Tendsto μ atTop (𝓝 ν) ∧ ∀ i, Tendsto (fun n => ∫ x, x i ^ 2 ∂(μ n : Measure (Fin r → ℝ))) atTop (𝓝 (∫ x, x i ^ 2 ∂(ν : Measure (Fin r → ℝ)))) := by
  choose γ g1 g2 g3 using fun n => exists_cost (h n)
  have pγ : ∀ n, IsProbabilityMeasure (γ n) := fun n => by
    refine ⟨?_⟩
    have := measure_univ (μ := (μ n : Measure (Fin r → ℝ)))
    rwa [← g1 n, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at this
  have m1 : ∀ n, MemLp (fun p : (Fin r → ℝ) × (Fin r → ℝ) => p.1) 2 (γ n) := fun n =>
    (h1 n).comp_measurePreserving ⟨measurable_fst, g1 n⟩
  have m2 : ∀ n, MemLp (fun p : (Fin r → ℝ) × (Fin r → ℝ) => p.2) 2 (γ n) := fun n =>
    h2.comp_measurePreserving ⟨measurable_snd, g2 n⟩
  have m3 : ∀ n, MemLp (fun p : (Fin r → ℝ) × (Fin r → ℝ) => p.1 - p.2) 2 (γ n) := fun n => (m1 n).sub (m2 n)
  have b : ∀ n, ∫ p, len (p.1 - p.2) ∂(γ n) ≤ e n ^ 2 := fun n => by
    have g := (g3 n).le
    rw [cost] at g
    have g := ENNReal.rpow_le_rpow g (z := 2) (by norm_num)
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg (e0 n) (by norm_num), Real.rpow_two] at g
    simp only [elen_sq] at g
    have g : ∫⁻ p, ENNReal.ofReal (len (p.1 - p.2)) ∂(γ n) ≤ ENNReal.ofReal (e n ^ 2) := g
    rw [← ofReal_integral_eq_lintegral_ofReal (len_int (m3 n)).1 (Eventually.of_forall fun p => len_nonneg _)] at g
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 g
  have b0 : Tendsto (fun n => e n ^ 2) atTop (𝓝 0) := by simpa using he.pow 2
  constructor
  · have c1 : Tendsto (fun n => lawOf (γ n) ((measurable_const (a := PUnit.unit)).prodMk measurable_snd)) atTop
        (𝓝 (lawOf (ν : Measure (Fin r → ℝ)) ((measurable_const (a := PUnit.unit)).prodMk measurable_id))) := by
      refine tendsto_const_nhds.congr fun n => Subtype.ext ?_
      change (ν : Measure (Fin r → ℝ)).map (fun x => (PUnit.unit, id x)) = (γ n).map fun p => (PUnit.unit, p.2)
      rw [← g2 n, Measure.map_map (measurable_const.prodMk measurable_id) measurable_snd]
      rfl
    have c2 := slutsky (P := γ) (Y' := fun _ p => p.1) (fun _ => measurable_const) (fun _ => measurable_snd) (fun _ => measurable_fst) c1
      (fun n => ((m3 n).integrable one_le_two).norm) (by
        refine squeeze_zero (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) he
        refine abs_le_of_sq_le_sq' ?_ (e0 n) |>.2
        refine ((Access.Grove.sq_integral_le (m3 n).norm).trans ?_).trans (b n)
        exact integral_mono (m3 n).norm.integrable_sq (len_int (m3 n)).1 fun p => norm_sq_le_len _)
    have c3 := (ProbabilityMeasure.continuous_map (continuous_snd (X := PUnit) (Y := Fin r → ℝ))).continuousAt.tendsto.comp c2
    have e1 : (lawOf (ν : Measure (Fin r → ℝ)) ((measurable_const (a := PUnit.unit)).prodMk measurable_id)).map
        (continuous_snd (X := PUnit) (Y := Fin r → ℝ)).measurable.aemeasurable = ν := by
      apply Subtype.ext
      change ((ν : Measure (Fin r → ℝ)).map fun x => (PUnit.unit, id x)).map Prod.snd = ν
      rw [Measure.map_map measurable_snd (measurable_const.prodMk measurable_id)]
      exact Measure.map_id
    rw [e1] at c3
    refine c3.congr fun n => Subtype.ext ?_
    change ((γ n).map fun p => (PUnit.unit, p.1)).map Prod.snd = _
    rw [Measure.map_map measurable_snd (measurable_const.prodMk measurable_fst)]
    exact g1 n
  · intro i
    have k1 : ∀ n, ∫ x, x i ^ 2 ∂(μ n : Measure (Fin r → ℝ)) = ∫ p, p.1 i ^ 2 ∂(γ n) := fun n =>
      (moved (f := fun x : Fin r → ℝ => x i) ⟨measurable_fst, g1 n⟩ (memLp_pi_iff.1 (h1 n) i)).symm
    have k2 : ∀ n, ∫ p, p.2 i ^ 2 ∂(γ n) = ∫ x, x i ^ 2 ∂(ν : Measure (Fin r → ℝ)) := fun n =>
      moved (f := fun x : Fin r → ℝ => x i) ⟨measurable_snd, g2 n⟩ (memLp_pi_iff.1 h2 i)
    simp only [k1]
    refine moment_near (f := fun _ p => p.2 i) (fun n => memLp_pi_iff.1 (m2 n) i) (fun n => memLp_pi_iff.1 (m1 n) i)
      (tendsto_const_nhds.congr fun n => (k2 n).symm) ?_
    refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) b0
    refine le_trans ?_ (b n)
    refine integral_mono (memLp_pi_iff.1 (m3 n) i).integrable_sq (len_int (m3 n)).1 fun p => ?_
    have : (p.1 i - p.2 i) ^ 2 ≤ len (p.1 - p.2) := by
      rw [sq]
      exact Finset.single_le_sum (f := fun i => (p.1 - p.2) i * (p.1 - p.2) i) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
    exact this

end MNL
