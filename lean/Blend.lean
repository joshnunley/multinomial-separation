import Three
import Mixed
import Access.Smooth
import Mathlib.Probability.Distributions.Uniform

/-! **Mixtures with equal weights at the vertices of a simplex.** -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ] [Nonempty κ]
  {o : Option η} {B : Matrix κ η ℝ} {μ t b : ℝ}

/-- Labels with equal probabilities. -/
def evenLabels (κ : Type) [Fintype κ] [Nonempty κ] [MeasurableSpace κ] : Measure κ := (PMF.uniformOfFintype κ).toMeasure

instance : IsProbabilityMeasure (evenLabels κ) := by unfold evenLabels; infer_instance

theorem evenLabels_single (l : κ) : evenLabels κ {l} = (Fintype.card κ : ℝ≥0∞)⁻¹ := by
  unfold evenLabels
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton l), PMF.uniformOfFintype_apply]

theorem evenLabels_perm (σ : Equiv.Perm κ) : MeasurePreserving σ (evenLabels κ) (evenLabels κ) := by
  refine ⟨measurable_of_finite _, Measure.ext_of_singleton fun l => ?_⟩
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton l)]
  have : σ ⁻¹' {l} = {σ.symm l} := by
    ext i; simp only [mem_preimage, mem_singleton_iff]; exact ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
  rw [this, evenLabels_single, evenLabels_single]

/-- The row with label `l`, the charged marks `T = μ v_l + N` for the vertex `v_l = e_l - 1/k` and `N` standard normal with sum zero, in the
coordinates given by `B`, and a constant one in the free coordinate. -/
def blendRow (o : Option η) (B : Matrix κ η ℝ) (μ : ℝ) (p : κ × (κ → ℝ)) : Row η κ := (Bᵀ *ᵥ (μ • Pi.single p.1 1 + p.2) + still o, p.1)

/-- The law of a row of the mixture. For `B = 0` the labels are independent of the marks. -/
def blend (o : Option η) (B : Matrix κ η ℝ) (μ : ℝ) : Measure (Row η κ) := ((evenLabels κ).prod (gv κ)).map (blendRow o B μ)

theorem blendRow_meas (o : Option η) (B : Matrix κ η ℝ) (μ : ℝ) : Measurable (blendRow o B μ) := by
  have m1 : Measurable fun p : κ × (κ → ℝ) => μ • (Pi.single p.1 1 : κ → ℝ) + p.2 :=
    ((measurable_of_finite fun l : κ => μ • (Pi.single l 1 : κ → ℝ)).comp measurable_fst).add measurable_snd
  exact (((mulVec_cont Bᵀ).measurable.comp m1).add_const _).prodMk measurable_fst

instance : IsProbabilityMeasure (blend o B μ) := Measure.isProbabilityMeasure_map (blendRow_meas o B μ).aemeasurable

theorem frame_still (fr : Bᵀ * B = Matrix.diagonal fun i => if o = some i then 0 else 1) : B *ᵥ still o = 0 := by
  have h : len (B *ᵥ still o) = 0 := by
    unfold len
    rw [dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec, fr]
    unfold dotProduct
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mulVec_diagonal]
    unfold still
    by_cases hi : o = some i <;> simp [hi]
  exact dotProduct_self_eq_zero.1 h

theorem blend_mark (fr : Bᵀ * B = Matrix.diagonal fun i => if o = some i then 0 else 1) (p : κ × (κ → ℝ)) :
    B *ᵥ (blendRow o B μ p).1 = (B * Bᵀ) *ᵥ (μ • Pi.single p.1 1 + p.2) := by
  unfold blendRow
  rw [mulVec_add, frame_still fr, add_zero, mulVec_mulVec]

theorem span_comp (sp : B * Bᵀ = cent κ ∨ B = 0) (σ : Equiv.Perm κ) (y : κ → ℝ) : (B * Bᵀ) *ᵥ (y ∘ σ) = ((B * Bᵀ) *ᵥ y) ∘ σ := by
  rcases sp with h | h
  · rw [h, cent_comp]
  · rw [h, Matrix.zero_mul, zero_mulVec, zero_mulVec]; rfl

theorem shift_null {ι : Type} [Fintype ι] [DecidableEq ι] {S : Set (ι → ℝ)} (hS : MeasurableSet S) (h : gv ι S = 0) (p : ι → ℝ) : gv ι ((fun z => z + p) ⁻¹' S) = 0 := by
  have m : Measurable fun z : ι → ℝ => z + p := measurable_id.add_const p
  rw [← Measure.map_apply m hS, shift_law]
  exact withDensity_absolutelyContinuous _ _ h

/-- **The mixture has symmetric classes.** -/
theorem blend_exchangeable (fr : Bᵀ * B = Matrix.diagonal fun i => if o = some i then 0 else 1) (sp : B * Bᵀ = cent κ ∨ B = 0) (μ : ℝ) : Exchangeable (blend o B μ) o B where
  frame := fr
  span := sp
  two := by
    have m := blendRow_meas o B μ
    refine (memLp_map_measure_iff (g := fun b : Row η κ => b.1) measurable_fst.aestronglyMeasurable m.aemeasurable).2 ?_
    have a1 : MemLp (fun p : κ × (κ → ℝ) => p.2) 2 ((evenLabels κ).prod (gv κ)) := gv_two.comp_measurePreserving measurePreserving_snd
    have a2 : MemLp (fun p : κ × (κ → ℝ) => μ • (Pi.single p.1 1 : κ → ℝ)) 2 ((evenLabels κ).prod (gv κ)) := by
      have : MemLp (fun l : κ => μ • (Pi.single l 1 : κ → ℝ)) 2 (evenLabels κ) := MemLp.of_discrete
      exact this.comp_measurePreserving measurePreserving_fst
    exact (memLp_mulVec Bᵀ (a2.add a1)).add (memLp_const (still o))
  free := fun i hi => by
    refine (ae_map_iff (blendRow_meas o B μ).aemeasurable (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst) measurable_const)).2 (Eventually.of_forall fun p => ?_)
    have z : ∀ j, B j i = 0 := fun j => by
      have := congrFun (congrFun fr i) i
      rw [Matrix.diagonal_apply_eq, if_pos hi, Matrix.mul_apply] at this
      have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => by rw [transpose_apply]; exact mul_self_nonneg _).1 this j (Finset.mem_univ j)
      rw [transpose_apply] at this
      exact mul_self_eq_zero.1 this
    change (Bᵀ *ᵥ (μ • Pi.single p.1 1 + p.2)) i + still o i = 1
    have : (Bᵀ *ᵥ (μ • Pi.single p.1 1 + p.2)) i = 0 := Finset.sum_eq_zero fun j _ => by change B j i * _ = 0; rw [z j, zero_mul]
    rw [this, zero_add]; unfold still; rw [if_pos hi]
  perm := fun σ => by
    have m := blendRow_meas o B μ
    have mT : Measurable fun b : Row η κ => B *ᵥ b.1 := (mulVec_cont _).measurable.comp measurable_fst
    have m1 : Measurable fun b : Row η κ => ((B *ᵥ b.1) ∘ σ, σ.symm b.2) :=
      (measurable_pi_iff.2 fun i => (measurable_pi_apply (σ i)).comp mT).prodMk ((measurable_of_finite _).comp measurable_snd)
    have m2 : Measurable fun b : Row η κ => (B *ᵥ b.1, b.2) := mT.prodMk measurable_snd
    have mp : MeasurePreserving (fun p : κ × (κ → ℝ) => (σ.symm p.1, p.2 ∘ σ)) ((evenLabels κ).prod (gv κ)) ((evenLabels κ).prod (gv κ)) := (evenLabels_perm σ.symm).prod (perm_gv σ)
    unfold blend
    rw [Measure.map_map m1 m, Measure.map_map m2 m]
    conv_rhs => rw [← mp.map_eq]
    rw [Measure.map_map (m2.comp m) mp.measurable]
    congr 1
    funext p
    refine Prod.ext ?_ rfl
    change (B *ᵥ (blendRow o B μ p).1) ∘ σ = B *ᵥ (blendRow o B μ (σ.symm p.1, p.2 ∘ σ)).1
    rw [blend_mark fr, blend_mark fr, ← span_comp sp]
    congr 1
    funext i
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply]
    congr 2
    by_cases hi : σ i = p.1
    · rw [if_pos hi, if_pos (by rw [← hi, Equiv.symm_apply_apply])]
    · rw [if_neg hi, if_neg fun hc => hi (by rw [hc, Equiv.apply_symm_apply])]
  overlap := fun j S hS h => by
    have m := blendRow_meas o B μ
    have mS : MeasurableSet {b : Row η κ | b.1 ∈ S} := measurable_fst hS
    have mj : MeasurableSet {b : Row η κ | b.1 ∈ S ∧ b.2 = j} := mS.inter (measurable_snd (measurableSet_singleton j))
    unfold blend at h ⊢
    rw [Measure.map_apply m mj] at h
    rw [Measure.map_apply m mS]
    let f : κ → (κ → ℝ) → η → ℝ := fun l g => Bᵀ *ᵥ (μ • Pi.single l 1 + g) + still o
    have mf : ∀ l, Measurable (f l) := fun l => ((mulVec_cont Bᵀ).measurable.comp (measurable_id.const_add _)).add_const _
    have hj : gv κ (f j ⁻¹' S) = 0 := by
      have e : blendRow o B μ ⁻¹' {b : Row η κ | b.1 ∈ S ∧ b.2 = j} = {j} ×ˢ (f j ⁻¹' S) := by
        ext p
        simp only [mem_preimage, mem_ofPred_eq, mem_prod, mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2⟩
          have h2 : p.1 = j := h2
          exact ⟨h2, by rw [← h2]; exact h1⟩
        · rintro ⟨h1, h2⟩
          exact ⟨by rw [← h1] at h2; exact h2, h1⟩
      rw [e, Measure.prod_prod, evenLabels_single] at h
      exact (mul_eq_zero.1 h).resolve_left (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
    have hl : ∀ l, gv κ (f l ⁻¹' S) = 0 := fun l => by
      have := shift_null (mf j hS) hj (μ • Pi.single l 1 - μ • Pi.single j 1)
      refine this ▸ congrArg _ (Set.ext fun g => ?_)
      change f l g ∈ S ↔ f j (g + (μ • Pi.single l 1 - μ • Pi.single j 1)) ∈ S
      have : f j (g + (μ • Pi.single l 1 - μ • Pi.single j 1)) = f l g := by
        change Bᵀ *ᵥ _ + _ = Bᵀ *ᵥ _ + _
        congr 2; abel
      rw [this]
    have mt : MeasurableSet (blendRow o B μ ⁻¹' {b : Row η κ | b.1 ∈ S}) := m mS
    rw [Measure.prod_apply mt]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun l => ?_)
    exact hl l
  moves := fun hB h => by
    have sp := sp.resolve_right hB
    have m := blendRow_meas o B μ
    have h := ae_of_ae_map m.aemeasurable h
    simp only [blend_mark fr, sp] at h
    obtain ⟨l, hl⟩ := (Measure.ae_ae_of_ae_prod h).exists
    obtain ⟨i⟩ := ‹Nonempty κ›
    have c0 : (fun j => cent κ i j) ≠ 0 := fun hc => hB (by
      have d : ∀ i', cent κ i' i' = cent κ i i := fun i' => by
        unfold cent
        rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_eq, of_apply, of_apply]
      have z : (B * Bᵀ).trace = 0 := by
        rw [sp]
        exact Finset.sum_eq_zero fun i' _ => (d i').trans (congrFun hc i)
      exact transpose_eq_zero.1 (MNL.sqn_zero (by rw [sqn_trace, transpose_transpose, z])))
    obtain ⟨g, g1, g2⟩ := (hl.and (dot_ne c0 (-(cent κ *ᵥ (μ • Pi.single l 1)) i))).exists
    refine g2 ?_
    have := congrFun g1 i
    rw [mulVec_add, Pi.add_apply, Pi.zero_apply] at this
    change (cent κ *ᵥ g) i = _
    linarith

end MNL
