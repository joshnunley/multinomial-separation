import Single

/-! **Absorbing rare deficits.** A little independent noise pays for square integrable deficits in
the margins, at a slightly larger ratio. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

section widen
variable {s t B Ω : Type} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t] [MeasurableSpace B] {ρ : Measure B} [IsProbabilityMeasure ρ]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Independent normal noise added to the noise of a fit. -/
theorem noise_law {A : Matrix s s ℝ} (hA : A.PosSemidef) {N : Ω → s → ℝ} {b : Ω → B} (h : MeasurePreserving (fun ω => (N ω, b ω)) P ((gauss A).prod ρ)) (M : Matrix s t ℝ) :
    (P.prod (gv t)).map (fun ω => (N ω.1 + M *ᵥ ω.2, b ω.1)) = (gauss (A + M * Mᵀ)).prod ρ := by
  have p2 : (M * Mᵀ).PosSemidef := by simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose M
  have s1 := sum_law (root A) M (hA.add p2) (by rw [root_gram hA])
  have mg : Measurable fun x : ((s → ℝ) × B) × (t → ℝ) => (x.1.1 + M *ᵥ x.2, x.1.2) :=
    ((measurable_fst.comp measurable_fst).add ((mulVec_cont M).measurable.comp measurable_snd)).prodMk (measurable_snd.comp measurable_fst)
  have h1 : MeasurePreserving (Prod.map (fun ω => (N ω, b ω)) id) (P.prod (gv t)) (((gauss A).prod ρ).prod (gv t)) := h.prod (MeasurePreserving.id _)
  have mz : Measurable fun z : (s → ℝ) × (t → ℝ) => root A *ᵥ z.1 + M *ᵥ z.2 := (((mulVec_cont _).comp continuous_fst).add ((mulVec_cont _).comp continuous_snd)).measurable
  have h2 : MeasurePreserving (Prod.map (fun z : (s → ℝ) × (t → ℝ) => root A *ᵥ z.1 + M *ᵥ z.2) (id : B → B)) (((gv s).prod (gv t)).prod ρ) ((gauss (A + M * Mᵀ)).prod ρ) :=
    (⟨mz, s1⟩ : MeasurePreserving _ _ _).prod (MeasurePreserving.id ρ)
  -- the same law from the standard space
  have h3 : MeasurePreserving (Prod.map (seen A) id) ((base s ρ).prod (gv t)) (((gauss A).prod ρ).prod (gv t)) := (MNL.seen_law ρ A).prod (MeasurePreserving.id _)
  have h4 : MeasurePreserving (fun x : ((s → ℝ) × (t → ℝ)) × B => ((x.1.1, x.2), x.1.2)) (((gv s).prod (gv t)).prod ρ) ((base s ρ).prod (gv t)) := by
    have a1 := measurePreserving_prodAssoc (gv s) (gv t) ρ
    have a2 : MeasurePreserving (Prod.map id Prod.swap) ((gv s).prod ((gv t).prod ρ)) ((gv s).prod (ρ.prod (gv t))) := (MeasurePreserving.id _).prod Measure.measurePreserving_swap
    have a3 := (measurePreserving_prodAssoc (gv s) ρ (gv t)).symm
    exact a3.comp (a2.comp a1)
  have e1 : (fun ω : Ω × (t → ℝ) => (N ω.1 + M *ᵥ ω.2, b ω.1)) = (fun x : ((s → ℝ) × B) × (t → ℝ) => (x.1.1 + M *ᵥ x.2, x.1.2)) ∘ Prod.map (fun ω => (N ω, b ω)) id := rfl
  rw [e1, ← Measure.map_map mg h1.measurable, h1.map_eq, ← (h3.comp h4).map_eq, Measure.map_map mg (h3.comp h4).measurable, ← h2.map_eq]
  rfl

end widen

/-- The second moment above a high level tends to zero. -/
theorem tail_lim {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : MemLp W 2 P) (W0 : ∀ ω, 0 ≤ W ω) {e : ℝ} (e0 : 0 < e) :
    Tendsto (fun n : ℕ => ∫ ω, (max 0 (W ω - n * e)) ^ 2 ∂P) atTop (𝓝 0) := by
  have mW : AEStronglyMeasurable W P := hW.1
  have lim : Tendsto (fun n : ℕ => ∫ ω, (max 0 (W ω - n * e)) ^ 2 ∂P) atTop (𝓝 (∫ _, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => W ω ^ 2) (fun n => ?_) hW.integrable_sq (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)
    · exact ((aestronglyMeasurable_const.sup (mW.sub aestronglyMeasurable_const)).pow 2)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (le_max_left _ _) (max_le (W0 ω) ?_) 2
      have : (0 : ℝ) ≤ n * e := by positivity
      linarith
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨n0, hn⟩ := exists_nat_ge (W ω / e)
      filter_upwards [eventually_ge_atTop n0] with n h
      rw [div_le_iff₀ e0] at hn
      have : (n0 : ℝ) * e ≤ n * e := mul_le_mul_of_nonneg_right (by exact_mod_cast h) e0.le
      rw [max_eq_left (by linarith)]
      norm_num
  rwa [integral_zero] at lim

/-- The part of the noise above a level is negligible in second moment. -/
theorem tail_small {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : MemLp W 2 P) (W0 : ∀ ω, 0 ≤ W ω) {e θ ε : ℝ} (e0 : 0 < e) (θ0 : 0 < θ) (ε0 : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ^ 2 ≤ ε ∧ ∫ ω, (max 0 (a * W ω - e)) ^ 2 ∂P ≤ θ * a ^ 2 := by
  have lim := tail_lim hW W0 e0
  have l2 : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
  obtain ⟨n, h1, h2, h3⟩ := ((lim.eventually_lt_const θ0).and ((l2.eventually_lt_const ε0).and (eventually_gt_atTop 0))).exists
  have n0 : (0 : ℝ) < n := by exact_mod_cast h3
  refine ⟨(n : ℝ)⁻¹, by positivity, h2.le, ?_⟩
  have e1 : ∀ ω, (max 0 ((n : ℝ)⁻¹ * W ω - e)) ^ 2 = (n : ℝ)⁻¹ ^ 2 * (max 0 (W ω - n * e)) ^ 2 := fun ω => by
    rw [← mul_pow, mul_max_of_nonneg _ _ (inv_pos.2 n0).le, mul_zero, mul_sub, ← mul_assoc, inv_mul_cancel₀ n0.ne', one_mul]
  simp only [e1]
  rw [integral_const_mul, mul_comm θ]
  exact mul_le_mul_of_nonneg_left h1.le (by positivity)

section cent
variable {κ : Type} [Fintype κ] [DecidableEq κ] [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]

theorem cent_symm : (cent κ)ᵀ = cent κ := by
  unfold cent
  rw [transpose_sub, transpose_one]
  rfl

theorem cent_sq [Nonempty κ] : cent κ * cent κ = cent κ := by
  have c0 : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  ext i j
  rw [mul_cent]
  have : ∑ k, cent κ i k = 0 := cent_flat.sum i
  rw [this, zero_mul, sub_zero]

/-- The centered unit vector of a label. -/
def tip (l : κ) : κ → ℝ := cent κ *ᵥ Pi.single l 1

theorem tip_gap (l : κ) {j : κ} (hj : j ≠ l) : tip l l - tip l j = 1 := by
  simp [tip, cent, hj]

theorem tip_dot [Nonempty κ] (v : κ → ℝ) (l : κ) : (v ⬝ᵥ tip l) ^ 2 ≤ v ⬝ᵥ cent κ *ᵥ v := by
  have e1 : v ⬝ᵥ tip l = (cent κ *ᵥ v) l := by
    unfold tip
    rw [dotProduct_mulVec, ← mulVec_transpose, cent_symm]
    simp
  have e2 : v ⬝ᵥ cent κ *ᵥ v = len (cent κ *ᵥ v) := by
    unfold len
    conv_lhs => rw [← cent_sq, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, cent_symm]
  rw [e1, e2, sq]
  exact Finset.single_le_sum (f := fun i => (cent κ *ᵥ v) i * (cent κ *ᵥ v) i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ l)

theorem cent_nonneg [Nonempty κ] (v : κ → ℝ) : 0 ≤ v ⬝ᵥ cent κ *ᵥ v := (sq_nonneg _).trans (tip_dot v (Classical.arbitrary κ))

end cent

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {o : Option η}

theorem tip_meas : Measurable (tip : κ → κ → ℝ) := measurable_of_finite _

/-- **Absorbing rare deficits.** If the margins hold with room `e` up to a deficit `H` of small second
moment, then a small multiple of independent noise makes them exact at a slightly larger ratio. -/
theorem absorb (ρ : Measure (Row η κ)) [IsProbabilityMeasure ρ] {l u e ε : ℝ} (l0 : 0 ≤ l) (lu : l < u) (e0 : 0 < e) (ε0 : 0 < ε) :
    ∃ a h : ℝ, 0 < a ∧ a ^ 2 ≤ ε ∧ 0 < h ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N R : Ω → κ → ℝ) (b : Ω → Row η κ) (H : Ω → ℝ)
      (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) (m : κ → κ → ℝ), Fits ρ l A P N b R → Measurable H → (∀ ω, 0 ≤ H ω) → MemLp H 2 P → ∫ ω, H ω ^ 2 ∂P ≤ h →
      (∀ᵐ ω ∂P, ∀ j, j ≠ (b ω).2 → m (b ω).2 j + e ≤ (N ω + Lᵀ *ᵥ (b ω).1 + R ω) (b ω).2 - (N ω + Lᵀ *ᵥ (b ω).1 + R ω) j + H ω) →
      Passes ρ u m (A + a ^ 2 • cent κ) L := by
  have ne : Nonempty κ := by
    obtain ⟨b⟩ := nonempty_of_isProbabilityMeasure ρ
    exact ⟨b.2⟩
  obtain ⟨t, t0, ht⟩ : ∃ t : ℝ, 0 < t ∧ (1 + t) * l ≤ u := by
    refine ⟨(u - l) / (l + 1), div_pos (by linarith) (by linarith), ?_⟩
    have : (u - l) / (l + 1) * l ≤ u - l := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have u0 : 0 < u := l0.trans_lt lu
  -- the noise
  have mW : MemLp (fun z : κ → ℝ => 2 * nm (cent κ *ᵥ z)) 2 (gv κ) := by
    have h1 : MemLp (fun z : κ → ℝ => cent κ *ᵥ z) 2 (gv κ) := 
      memLp_mulVec (R := fun z : κ → ℝ => z) (cent κ) (memLp_pi_iff.2 fun i => (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ i))
    have h2 : MemLp (fun z : κ → ℝ => nm (cent κ *ᵥ z)) 2 (gv κ) := by
      refine (memLp_two_iff_integrable_sq (nm_meas.comp (mulVec_cont _).measurable).aestronglyMeasurable).2 ?_
      have e : ∀ z : κ → ℝ, nm (cent κ *ᵥ z) ^ 2 = ∑ i, (cent κ *ᵥ z) i ^ 2 := fun z => by
        rw [nm_sq]
        exact Finset.sum_congr rfl fun i _ => (sq _).symm
      have i1 : Integrable (fun z : κ → ℝ => ∑ i, (cent κ *ᵥ z) i ^ 2) (gv κ) := integrable_finsetSum _ fun i _ => (memLp_pi_iff.1 h1 i).integrable_sq
      exact i1.congr (Eventually.of_forall fun z => (e z).symm)
    exact h2.const_mul 2
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = u / (4 * (1 + 1 / t)) := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; positivity
  obtain ⟨a, a0, ha, hb⟩ := tail_small mW (fun z => mul_nonneg two_pos.le (nm_nonneg _)) e0 θ0 ε0
  refine ⟨a, θ * a ^ 2, a0, ha, by positivity, fun Ω _ P _ N R b H A L m f mH H0 H2 hH hg => ?_⟩
  let W : (κ → ℝ) → ℝ := fun z => max 0 (a * (2 * nm (cent κ *ᵥ z)) - e)
  have mW' : Measurable W := measurable_const.max (((nm_meas.comp (mulVec_cont _).measurable).const_mul 2).const_mul a |>.sub_const e)
  have W0 : ∀ z, 0 ≤ W z := fun z => le_max_left _ _
  have W2 : MemLp W 2 (gv κ) := by
    refine (mW.const_mul a).of_le mW'.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have : 0 ≤ a * (2 * nm (cent κ *ᵥ z)) := by have := nm_nonneg (cent κ *ᵥ z); positivity
    rw [Real.norm_of_nonneg (W0 z), Real.norm_of_nonneg this]
    exact max_le this (by linarith)
  let d : Ω × (κ → ℝ) → ℝ := fun ω => W ω.2 + H ω.1
  have md : Measurable d := (mW'.comp measurable_snd).add (mH.comp measurable_fst)
  have p1 : MeasurePreserving (Prod.fst : Ω × (κ → ℝ) → Ω) (P.prod (gv κ)) P := measurePreserving_fst
  have p2 : MeasurePreserving (Prod.snd : Ω × (κ → ℝ) → κ → ℝ) (P.prod (gv κ)) (gv κ) := measurePreserving_snd
  have d1 : MemLp (fun ω : Ω × (κ → ℝ) => W ω.2) 2 (P.prod (gv κ)) := W2.comp_measurePreserving p2
  have d2 : MemLp (fun ω : Ω × (κ → ℝ) => H ω.1) 2 (P.prod (gv κ)) := H2.comp_measurePreserving p1
  have d3 : MemLp d 2 (P.prod (gv κ)) := d1.add d2
  have dsq : ∫ ω, d ω ^ 2 ∂(P.prod (gv κ)) ≤ 4 * (θ * a ^ 2) := by
    have h1 : ∫ ω : Ω × (κ → ℝ), W ω.2 ^ 2 ∂(P.prod (gv κ)) ≤ θ * a ^ 2 := (moved p2 W2).le.trans hb
    have h2 : ∫ ω : Ω × (κ → ℝ), H ω.1 ^ 2 ∂(P.prod (gv κ)) ≤ θ * a ^ 2 := (moved p1 H2).le.trans hH
    have i1 : Integrable (fun ω : Ω × (κ → ℝ) => 2 * W ω.2 ^ 2) (P.prod (gv κ)) := d1.integrable_sq.const_mul 2
    have i2 : Integrable (fun ω : Ω × (κ → ℝ) => 2 * H ω.1 ^ 2) (P.prod (gv κ)) := d2.integrable_sq.const_mul 2
    calc _ ≤ ∫ ω : Ω × (κ → ℝ), (2 * W ω.2 ^ 2 + 2 * H ω.1 ^ 2) ∂(P.prod (gv κ)) := integral_mono d3.integrable_sq (i1.add i2) fun ω => by
          simp only [d]
          nlinarith [sq_nonneg (W ω.2 - H ω.1)]
      _ = 2 * ∫ ω : Ω × (κ → ℝ), W ω.2 ^ 2 ∂(P.prod (gv κ)) + 2 * ∫ ω : Ω × (κ → ℝ), H ω.1 ^ 2 ∂(P.prod (gv κ)) := by
          rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
      _ ≤ _ := by linarith
  have mt : Measurable fun ω : Ω × (κ → ℝ) => tip (b ω.1).2 := tip_meas.comp (measurable_snd.comp (f.mb.comp measurable_fst))
  let R' : Ω × (κ → ℝ) → κ → ℝ := fun ω => R ω.1 + d ω • tip (b ω.1).2
  have mR' : Measurable R' := (f.mR.comp measurable_fst).add (md.smul mt)
  have eM : (a • cent κ) * (a • cent κ)ᵀ = a ^ 2 • cent κ := by
    rw [transpose_smul, cent_symm, Matrix.smul_mul, Matrix.mul_smul, cent_sq, smul_smul, sq]
  have r1 : MemLp (fun ω : Ω × (κ → ℝ) => R ω.1) 2 (P.prod (gv κ)) := f.sq.comp_measurePreserving p1
  have r2 : MemLp (fun ω : Ω × (κ → ℝ) => d ω • tip (b ω.1).2) 2 (P.prod (gv κ)) := by
    refine memLp_pi_iff.2 fun i => ?_
    refine d3.of_le_mul (c := 1) ((md.mul ((measurable_pi_apply i).comp mt)).aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
    rw [one_mul, Pi.smul_apply, smul_eq_mul, norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    have h1 := tip_dot (Pi.single i 1) (b ω.1).2
    rw [single_one_dotProduct, mulVec_single_one, single_one_dotProduct] at h1
    have h2 : cent κ i i ≤ 1 := by
      simp only [cent, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.of_apply]
      have : (0 : ℝ) ≤ (Fintype.card κ : ℝ)⁻¹ := by positivity
      linarith
    exact abs_le_one_iff_mul_self_le_one.2 (by rw [← sq]; exact h1.trans h2)
  have f' : Fits ρ u (A + a ^ 2 • cent κ) (P.prod (gv κ)) (fun ω => N ω.1 + (a • cent κ) *ᵥ ω.2) (fun ω => b ω.1) R' := by
    refine ⟨?_, (f.mN.comp measurable_fst).add ((mulVec_cont _).measurable.comp measurable_snd), f.mb.comp measurable_fst, mR', ?_, r1.add r2, fun v => ?_⟩
    · rw [← eM]
      exact f.psd.add (by simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose (a • cent κ))
    · rw [← eM]
      exact noise_law f.psd f.seen_law _
    · obtain ⟨c, hc⟩ : ∃ c, c = v ⬝ᵥ cent κ *ᵥ v := ⟨_, rfl⟩
      have c0 : 0 ≤ c := hc ▸ cent_nonneg v
      have q0 : 0 ≤ v ⬝ᵥ A *ᵥ v := quad_nonneg f.psd v
      have x1 : Integrable (fun ω : Ω × (κ → ℝ) => (1 + t) * (v ⬝ᵥ R ω.1) ^ 2) (P.prod (gv κ)) := (dot_memLp r1 v).integrable_sq.const_mul _
      have x2 : Integrable (fun ω : Ω × (κ → ℝ) => (1 + 1 / t) * c * d ω ^ 2) (P.prod (gv κ)) := d3.integrable_sq.const_mul _
      have h1 : ∫ ω : Ω × (κ → ℝ), (v ⬝ᵥ R ω.1) ^ 2 ∂(P.prod (gv κ)) ≤ l * (v ⬝ᵥ A *ᵥ v) := (moved p1 (dot_memLp f.sq v)).le.trans (f.budget v)
      calc _ ≤ ∫ ω : Ω × (κ → ℝ), ((1 + t) * (v ⬝ᵥ R ω.1) ^ 2 + (1 + 1 / t) * c * d ω ^ 2) ∂(P.prod (gv κ)) := by
            refine integral_mono (dot_memLp (r1.add r2) v).integrable_sq (x1.add x2) fun ω => ?_
            have h2 := tip_dot v (b ω.1).2
            rw [← hc] at h2
            change (v ⬝ᵥ (R ω.1 + d ω • tip (b ω.1).2)) ^ 2 ≤ (1 + t) * (v ⬝ᵥ R ω.1) ^ 2 + (1 + 1 / t) * c * d ω ^ 2
            rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
            obtain ⟨p, hp⟩ : ∃ p, p = v ⬝ᵥ R ω.1 := ⟨_, rfl⟩
            obtain ⟨q, hq⟩ : ∃ q, q = v ⬝ᵥ tip (b ω.1).2 := ⟨_, rfl⟩
            rw [← hp, ← hq]
            rw [← hq] at h2
            have h3 : (p + d ω * q) ^ 2 ≤ (1 + t) * p ^ 2 + (1 + 1 / t) * (d ω * q) ^ 2 := by
              have : (1 + t) * p ^ 2 + (1 + 1 / t) * (d ω * q) ^ 2 - (p + d ω * q) ^ 2 = (t * p - d ω * q) ^ 2 / t := by field_simp; ring
              have : 0 ≤ (t * p - d ω * q) ^ 2 / t := by positivity
              linarith
            refine h3.trans (add_le_add le_rfl ?_)
            rw [mul_pow, mul_assoc, mul_comm c]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) (by positivity)
        _ = (1 + t) * ∫ ω : Ω × (κ → ℝ), (v ⬝ᵥ R ω.1) ^ 2 ∂(P.prod (gv κ)) + (1 + 1 / t) * c * ∫ ω, d ω ^ 2 ∂(P.prod (gv κ)) := by
            rw [integral_add x1 x2, integral_const_mul, integral_const_mul]
        _ ≤ (1 + t) * (l * (v ⬝ᵥ A *ᵥ v)) + (1 + 1 / t) * c * (4 * (θ * a ^ 2)) := by
            refine add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) (mul_le_mul_of_nonneg_left dsq (by positivity))
        _ ≤ u * (v ⬝ᵥ A *ᵥ v) + u * (a ^ 2 * c) := by
            refine add_le_add ?_ (le_of_eq ?_)
            · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ht q0
            · rw [hθ]; field_simp
        _ = _ := by rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul, hc]; ring
  refine f'.passes ?_
  filter_upwards [p1.quasiMeasurePreserving.ae hg] with ω hω
  intro j hj
  have h1 := hω j hj
  have h2 := spread_le (cent κ *ᵥ ω.2) j (b ω.1).2
  have h3 := tip_gap (b ω.1).2 hj
  have h4 : a * (2 * nm (cent κ *ᵥ ω.2)) - e ≤ W ω.2 := le_max_right _ _
  have h5 := mul_le_mul_of_nonneg_left h2 a0.le
  have ex : ∀ i, (N ω.1 + (a • cent κ) *ᵥ ω.2 + Lᵀ *ᵥ (b ω.1).1 + R' ω) i = (N ω.1 + Lᵀ *ᵥ (b ω.1).1 + R ω.1) i + a * (cent κ *ᵥ ω.2) i + (W ω.2 + H ω.1) * tip (b ω.1).2 i := fun i => by
    simp only [R', d, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [ex, ex]
  have h6 : (W ω.2 + H ω.1) * tip (b ω.1).2 (b ω.1).2 - (W ω.2 + H ω.1) * tip (b ω.1).2 j = W ω.2 + H ω.1 := by rw [← mul_sub, h3, mul_one]
  linarith

end MNL
