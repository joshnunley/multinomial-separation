import Merge

/-! **Conditional label problems.** The law of a row given that its label lies in a group. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {s η κ G : Type} [Fintype s] [DecidableEq s] [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ] [Fintype G] [DecidableEq G] [Nonempty G]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {A : Matrix s s ℝ} {f : G → κ}

/-- Rows with a label in the group. The group is the range of `f`. -/
def within (f : G → κ) : Set (Row η κ) := {b | b.2 ∈ range f}

theorem inside_meas (f : G → κ) : MeasurableSet (within (η := η) f) := measurable_snd (Set.toFinite (range f)).measurableSet

/-- The probability of the group. -/
def mass (ρ : Measure (Row η κ)) (f : G → κ) : ℝ := ρ.real (within f)

/-- The law of a row given that its label lies in the group, with the labels of the group. -/
def part (ρ : Measure (Row η κ)) (f : G → κ) : Measure (Row η G) := (ρ[|within f]).map (rename (Function.invFun f))

theorem Model.mass_pos (h : Model ρ o) (f : G → κ) : 0 < mass ρ f :=
  (h.label_pos (f (Classical.arbitrary G))).trans_le (measureReal_mono fun b hb => ⟨Classical.arbitrary G, by
    have hb : b.2 = f (Classical.arbitrary G) := hb
    exact hb.symm⟩)

theorem inside_ne (hp : 0 < mass ρ f) : ρ (within f) ≠ 0 := fun h0 => hp.ne' (by unfold mass; rw [measureReal_def, h0, ENNReal.toReal_zero])

theorem cond_prob' (hp : 0 < mass ρ f) : IsProbabilityMeasure (ρ[|within f]) := cond_isProbabilityMeasure (inside_ne hp)

theorem part_prob (hp : 0 < mass ρ f) : IsProbabilityMeasure (part ρ f) := by
  have := cond_prob' hp
  exact Measure.isProbabilityMeasure_map (rename_meas (Function.invFun f)).aemeasurable

/-- A row property that holds in the original problem holds in the conditional one. -/
theorem part_ae {p : Row η κ → Prop} (hf : Function.Injective f) (h : ∀ᵐ b ∂ρ, p b) (mp : MeasurableSet {b : Row η G | p (rename f b)}) : ∀ᵐ b ∂(part ρ f), p (rename f b) := by
  refine (ae_map_iff (rename_meas _).aemeasurable mp).2 ?_
  have h1 : ∀ᵐ b ∂(ρ[|within f]), p b := (cond_absolutelyContinuous (μ := ρ) (s := within f)).ae_le h
  have h2 : ∀ᵐ b ∂(ρ[|within f]), b ∈ within f := ae_cond_mem (inside_meas f)
  filter_upwards [h1, h2] with b h1 h2
  obtain ⟨i, hi⟩ := h2
  have e : rename f (rename (Function.invFun f) b) = b := by
    refine Prod.ext rfl ?_
    change f (Function.invFun f b.2) = b.2
    rw [← hi, Function.leftInverse_invFun hf]
  rwa [e]

/-- A null event for one label of the group. -/
theorem part_null {S : Set (η → ℝ)} (mS : MeasurableSet S) (hf : Function.Injective f) {i : G} (h : part ρ f {b | b.1 ∈ S ∧ b.2 = i} = 0) : ρ {b | b.1 ∈ S ∧ b.2 = f i} = 0 := by
  have m1 : MeasurableSet {b : Row η G | b.1 ∈ S ∧ b.2 = i} := (measurable_fst mS).inter (measurable_snd (measurableSet_singleton _))
  unfold part at h
  rw [Measure.map_apply (rename_meas _) m1, cond_apply (inside_meas f)] at h
  have h := (mul_eq_zero.1 h).resolve_left (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
  have sub : {b : Row η κ | b.1 ∈ S ∧ b.2 = f i} ⊆ within f ∩ rename (Function.invFun f) ⁻¹' {b | b.1 ∈ S ∧ b.2 = i} := fun b hb => by
    refine ⟨⟨i, hb.2.symm⟩, hb.1, ?_⟩
    change Function.invFun f b.2 = i
    rw [hb.2, Function.leftInverse_invFun hf]
  exact measure_mono_null sub h

theorem Model.spread (h : Model ρ o) (hf : Function.Injective f) {S : Set (η → ℝ)} (mS : MeasurableSet S) {i : G} (h0 : part ρ f {b | b.1 ∈ S ∧ b.2 = i} = 0) : ρ {b | b.1 ∈ S} = 0 :=
  h.overlap (f i) S mS (part_null mS hf h0)

/-- **The assumptions pass to conditional problems.** -/
theorem Model.part (h : Model ρ o) (hf : Function.Injective f) : Model (part ρ f) o := by
  have hp := h.mass_pos f
  have pr := part_prob hp
  have pc := cond_prob' hp
  have mf : Measurable fun b : Row η G => b.1 := measurable_fst
  have t2 : MemLp (fun b : Row η G => b.1) 2 (MNL.part ρ f) := by
    refine (memLp_map_measure_iff (g := fun b : Row η G => b.1) mf.aestronglyMeasurable (rename_meas _).aemeasurable).2 ?_
    have : MemLp (fun b : Row η κ => b.1) 2 (ρ.restrict (within f)) := h.two.restrict _
    exact this.smul_measure (ENNReal.inv_ne_top.2 (inside_ne hp))
  have back : ∀ {S : Set (η → ℝ)}, MeasurableSet S → ρ {b | b.1 ∈ S} = 0 → MNL.part ρ f {b | b.1 ∈ S} = 0 := fun {S} mS h0 => by
    have a : ∀ᵐ b ∂ρ, b.1 ∉ S := by
      refine ae_iff.2 ?_
      simpa only [not_not] using h0
    have := part_ae hf (p := fun b => b.1 ∉ S) a (mf mS).compl
    have := ae_iff.1 this
    simp only [not_not] at this
    exact this
  refine ⟨t2, fun v hv => ?_, fun i S mS hS => back mS (h.spread hf mS hS), ?_, fun i hi => ?_⟩
  · refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) fun h0 => ?_
    have i1 : Integrable (fun b : Row η G => (v ⬝ᵥ b.1) ^ 2) (MNL.part ρ f) := (dot_memLp t2 v).integrable_sq
    have z := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) i1).1 h0.symm
    have mS : MeasurableSet {T : η → ℝ | v ⬝ᵥ T ≠ 0} := ((dot_cont_right v).measurable (measurableSet_singleton 0)).compl
    have z1 : MNL.part ρ f {b | b.1 ∈ {T : η → ℝ | v ⬝ᵥ T ≠ 0} ∧ b.2 = Classical.arbitrary G} = 0 := by
      refine measure_mono_null (fun b hb => ?_) (ae_iff.1 z)
      exact fun hc => hb.1 ((pow_eq_zero_iff two_ne_zero).1 hc)
    have z2 := h.spread hf mS z1
    have : ∫ b, (v ⬝ᵥ b.1) ^ 2 ∂ρ = 0 := by
      rw [integral_eq_zero_of_ae]
      have : ∀ᵐ b ∂ρ, v ⬝ᵥ b.1 = 0 := ae_iff.2 z2
      exact this.mono fun b hb => by
        change (v ⬝ᵥ b.1) ^ 2 = 0
        rw [hb]; norm_num
    exact (h.gram v hv).ne' this
  · rcases h.sign with ⟨c, hc⟩ | hc
    · exact Or.inl ⟨c, part_ae hf (p := fun b => c ⬝ᵥ b.1 = 1) hc (((dot_cont_right c).measurable.comp mf) (measurableSet_singleton 1))⟩
    · refine Or.inr fun c c0 hn => hc c c0 ?_
      have mS : MeasurableSet {T : η → ℝ | ¬0 ≤ c ⬝ᵥ T} := (measurableSet_le measurable_const (dot_cont_right c).measurable).compl
      refine ae_iff.2 (h.spread hf mS (i := Classical.arbitrary G) (measure_mono_null (fun b hb => hb.1) (ae_iff.1 hn)))
  · exact part_ae hf (p := fun b => b.1 i = 1) (h.free i hi) (((measurable_pi_apply i).comp mf) (measurableSet_singleton 1))

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N R : Ω → s → ℝ} {b : Ω → Row η κ}

/-- **Restricting a fit** to the rows of the group. -/
theorem Fits.restrict (h : Fits ρ δ A P N b R) (hp : 0 < mass ρ f) :
    P (b ⁻¹' within f) ≠ 0 ∧ Fits (part ρ f) (δ / mass ρ f) A (P[|b ⁻¹' within f]) N (fun ω => rename (Function.invFun f) (b ω)) R := by
  have mE : MeasurableSet (b ⁻¹' within f) := h.mb (inside_meas f)
  have mpb : MeasurePreserving b P ρ := measurePreserving_snd.comp h.seen_law
  have pE : P (b ⁻¹' within f) = ρ (within f) := mpb.measure_preimage (inside_meas f).nullMeasurableSet
  have p0 : P (b ⁻¹' within f) ≠ 0 := by rw [pE]; exact inside_ne hp
  have pr := part_prob hp
  have pc := cond_prob' hp
  have pd : IsProbabilityMeasure (P[|b ⁻¹' within f]) := cond_isProbabilityMeasure p0
  have em : (P (b ⁻¹' within f)).toReal⁻¹ = (mass ρ f)⁻¹ := by rw [pE]; rfl
  refine ⟨p0, h.psd, h.mN, (rename_meas _).comp h.mb, h.mR, ?_, ?_, fun v => ?_⟩
  · have e1 : (P[|b ⁻¹' within f]).map (fun ω => (N ω, b ω)) = (gauss A).prod (ρ[|within f]) := by
      have mm : Measurable fun ω => (N ω, b ω) := h.mN.prodMk h.mb
      unfold ProbabilityTheory.cond
      have e2 : b ⁻¹' within f = (fun ω => (N ω, b ω)) ⁻¹' (univ ×ˢ within f) := by ext ω; simp
      rw [Measure.map_smul, pE, e2, ← Measure.restrict_map mm (MeasurableSet.univ.prod (inside_meas f)), h.law, ← Measure.prod_restrict, Measure.restrict_univ, Measure.prod_smul_right]
    have e3 : (P[|b ⁻¹' within f]).map (fun ω => (N ω, rename (Function.invFun f) (b ω))) = ((P[|b ⁻¹' within f]).map (fun ω => (N ω, b ω))).map (Prod.map id (rename (Function.invFun f))) :=
      (Measure.map_map (measurable_id.prodMap (rename_meas _)) (h.mN.prodMk h.mb)).symm
    rw [e3, e1, ← Measure.map_prod_map _ _ measurable_id (rename_meas _), Measure.map_id]
    rfl
  · exact (h.sq.restrict _).smul_measure (ENNReal.inv_ne_top.2 p0)
  · unfold ProbabilityTheory.cond
    rw [integral_smul_measure, ENNReal.toReal_inv, em, smul_eq_mul]
    have i1 : Integrable (fun ω => (v ⬝ᵥ R ω) ^ 2) P := (dot_memLp h.sq v).integrable_sq
    have b1 := setIntegral_le_integral (s := b ⁻¹' within f) i1 (Eventually.of_forall fun ω => sq_nonneg (v ⬝ᵥ R ω))
    have := mul_le_mul_of_nonneg_left (b1.trans (h.budget v)) (inv_nonneg.2 hp.le)
    refine this.trans (le_of_eq ?_)
    rw [div_eq_mul_inv]; ring

/-- **Extending a conditional fit** by zero displacement on the other rows. -/
theorem Fit.extend {δ' : ℝ} {r : (s → ℝ) × Row η G → s → ℝ} (hp : 0 < mass ρ f) (h : Fit (part ρ f) δ' A r) :
    ∃ R : (s → ℝ) × Row η κ → s → ℝ, Fits ρ (mass ρ f * δ') A (base s ρ) (fun ω => root A *ᵥ ω.1) Prod.snd R ∧ (∀ ω, ω.2 ∉ within f → R ω = 0) ∧
      ∀ p : ((s → ℝ) × Row η G) × (s → ℝ) → Prop, MeasurableSet {x | p x} → (∀ᵐ ω ∂(base s (part ρ f)), p (ω, r (seen A ω))) →
        ∀ᵐ ω ∂(base s ρ), ω.2 ∈ within f → p ((ω.1, rename (Function.invFun f) ω.2), R ω) := by
  classical
  have pr := part_prob hp
  have pc := cond_prob' hp
  let g : (s → ℝ) × Row η κ → (s → ℝ) × Row η G := fun ω => (ω.1, rename (Function.invFun f) ω.2)
  have mp : MeasurePreserving g ((gv s).prod (ρ[|within f])) (base s (part ρ f)) := (MeasurePreserving.id (gv s)).prod ⟨rename_meas _, rfl⟩
  let F : (s → ℝ) × Row η κ → s → ℝ := fun ω => r (seen A (g ω))
  have mF : Measurable F := h.2.mR.comp mp.measurable
  let E : Set ((s → ℝ) × Row η κ) := {ω | ω.2 ∈ within f}
  have mE : MeasurableSet E := measurable_snd (inside_meas f)
  let R : (s → ℝ) × Row η κ → s → ℝ := E.indicator F
  have mR : Measurable R := mF.indicator mE
  have e1 : (gv s).prod (ρ[|within f]) = (ρ (within f))⁻¹ • (base s ρ).restrict E := by
    unfold ProbabilityTheory.cond base
    have : E = univ ×ˢ within f := by ext ω; simp [E]
    rw [Measure.prod_smul_right, this, ← Measure.prod_restrict, Measure.restrict_univ]
  have F2 : MemLp F 2 ((gv s).prod (ρ[|within f])) := h.2.sq.comp_measurePreserving mp
  have e2 : (base s ρ).restrict E = ρ (within f) • (gv s).prod (ρ[|within f]) := by
    rw [e1, smul_smul, ENNReal.mul_inv_cancel (inside_ne hp) (measure_ne_top _ _), one_smul]
  refine ⟨R, ⟨h.2.psd, (mulVec_cont _).measurable.comp measurable_fst, measurable_snd, mR, (seen_law ρ A).map_eq, ?_, fun v => ?_⟩, fun ω hω => indicator_of_notMem (show ω ∉ E from hω) F, fun p mp' hk => ?_⟩
  · refine (memLp_indicator_iff_restrict mE).2 ?_
    rw [e2]
    exact F2.smul_measure (measure_ne_top _ _)
  · have e3 : ∀ ω, (v ⬝ᵥ R ω) ^ 2 = E.indicator (fun ω => (v ⬝ᵥ F ω) ^ 2) ω := fun ω => by
      by_cases hω : ω ∈ E
      · rw [indicator_of_mem hω]; simp only [R, indicator_of_mem hω]
      · rw [indicator_of_notMem hω]; simp only [R, indicator_of_notMem hω, dotProduct_zero]; norm_num
    simp only [e3]
    rw [integral_indicator mE, e2, integral_smul_measure, smul_eq_mul]
    have e4 : ∫ ω, (v ⬝ᵥ F ω) ^ 2 ∂((gv s).prod (ρ[|within f])) = ∫ ω, (v ⬝ᵥ r (seen A ω)) ^ 2 ∂(base s (part ρ f)) := moved mp (dot_memLp h.2.sq v)
    rw [e4]
    have := mul_le_mul_of_nonneg_left (h.2.budget v) hp.le
    refine this.trans (le_of_eq ?_)
    ring
  · have k1 : ∀ᵐ ω ∂((gv s).prod (ρ[|within f])), p (g ω, F ω) := mp.quasiMeasurePreserving.ae hk
    have k2 : ∀ᵐ ω ∂((base s ρ).restrict E), p (g ω, F ω) := by
      rw [e2]; exact Measure.ae_smul_measure k1 _
    refine ((ae_restrict_iff' mE).1 k2).mono fun ω hω hi => ?_
    have := hω hi
    have e5 : R ω = F ω := indicator_of_mem (show ω ∈ E from hi) _
    rw [e5]
    exact this

end MNL
