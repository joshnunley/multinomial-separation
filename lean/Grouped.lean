import Likelihood

/-! **Losses of one group of labels.** A coercive problem with a unique best fit for the conditional law of a group gives
one for all rows, where the loss is charged only for labels of the group. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {s η κ G : Type} [Fintype s] [DecidableEq s] [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ] [Fintype G] [DecidableEq G] [Nonempty G]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {A : Matrix G G ℝ} {L : Matrix η G ℝ} {f : G → κ}
  {r : (G → ℝ) × Row η G → G → ℝ} {g : G → (G → ℝ) → ℝ}

/-- The mean of a loss that is charged only for a group. -/
theorem only_int {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {b : Ω → Row η κ} (hb : MeasurePreserving b P ρ) (hp : 0 < mass ρ f) (g : G → (G → ℝ) → ℝ) (Y : Ω → G → ℝ) :
    ∫ ω, only f g (b ω).2 (Y ω) ∂P = mass ρ f * ∫ ω, g (rename (Function.invFun f) (b ω)).2 (Y ω) ∂(P[|b ⁻¹' within f]) := by
  classical
  have mE : MeasurableSet (b ⁻¹' within f) := hb.measurable (inside_meas f)
  have pE : P (b ⁻¹' within f) = ρ (within f) := hb.measure_preimage (inside_meas f).nullMeasurableSet
  have e : ∀ ω, only f g (b ω).2 (Y ω) = (b ⁻¹' within f).indicator (fun ω => g (rename (Function.invFun f) (b ω)).2 (Y ω)) ω := fun ω => by
    unfold only
    by_cases h : (b ω).2 ∈ range f
    · rw [if_pos h, indicator_of_mem (show ω ∈ b ⁻¹' within f from h)]; rfl
    · rw [if_neg h, indicator_of_notMem (show ω ∉ b ⁻¹' within f from h)]
  simp only [e]
  rw [integral_indicator mE]
  unfold ProbabilityTheory.cond
  rw [integral_smul_measure, ENNReal.toReal_inv, pE, smul_eq_mul, ← mul_assoc]
  have : mass ρ f * (ρ (within f)).toReal⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  rw [this, one_mul]

/-- The conditional displacement, extended by zero to the other rows. -/
def stretch (f : G → κ) (r : (s → ℝ) × Row η G → s → ℝ) (a : (s → ℝ) × Row η κ) : s → ℝ := by
  classical
  exact if a.2 ∈ within f then r (a.1, rename (Function.invFun f) a.2) else 0

theorem stretch_in {r : (s → ℝ) × Row η G → s → ℝ} {a : (s → ℝ) × Row η κ} (h : a.2 ∈ within f) : stretch f r a = r (a.1, rename (Function.invFun f) a.2) := if_pos h
theorem stretch_out {r : (s → ℝ) × Row η G → s → ℝ} {a : (s → ℝ) × Row η κ} (h : a.2 ∉ within f) : stretch f r a = 0 := if_neg h

theorem stretch_meas {r : (s → ℝ) × Row η G → s → ℝ} (h : Measurable r) : Measurable (stretch f r) := by
  classical
  exact Measurable.ite (measurable_snd (inside_meas f)) (h.comp (measurable_id.prodMap (rename_meas _))) measurable_const

/-- **A conditional fit gives a fit for all rows.** -/
theorem Fit.stretch {B : Matrix s s ℝ} {r : (s → ℝ) × Row η G → s → ℝ} (hp : 0 < mass ρ f) (h : Fit (part ρ f) (δ / mass ρ f) B r) : Fit ρ δ B (MNL.stretch f r) := by
  have pr := part_prob hp
  obtain ⟨R, h1, h2, h3⟩ := h.extend hp
  rw [mul_div_cancel₀ _ hp.ne'] at h1
  have k := h3 (fun x => x.2 = r (seen B x.1)) (measurableSet_eq_fun measurable_snd ((h.1.comp (seen_law (part ρ f) B).measurable).comp measurable_fst)) (Eventually.of_forall fun _ => rfl)
  have e : ∀ᵐ ω ∂(base s ρ), R ω = MNL.stretch f r (seen B ω) := k.mono fun ω hω => by
    by_cases hi : ω.2 ∈ within f
    · rw [stretch_in (a := seen B ω) hi]; exact hω hi
    · rw [stretch_out (a := seen B ω) hi]; exact h2 ω hi
  have m := stretch_meas (f := f) h.1
  refine ⟨m, h1.psd, h1.mN, h1.mb, m.comp (seen_law ρ B).measurable, h1.law, h1.sq.ae_eq e, fun v => (le_of_eq ?_).trans (h1.budget v)⟩
  exact integral_congr_ae (e.mono fun ω hω => by simp only [hω])

theorem cond_base (ρ : Measure (Row η κ)) [IsProbabilityMeasure ρ] (f : G → κ) : (base s ρ)[|Prod.snd ⁻¹' within f] = (gv s).prod (ρ[|within f]) := by
  have mp : (base s ρ) (Prod.snd ⁻¹' within f) = ρ (within f) := (measurePreserving_snd (μ := gv s) (ν := ρ)).measure_preimage (inside_meas f).nullMeasurableSet
  unfold ProbabilityTheory.cond
  rw [mp]
  unfold base
  have : (Prod.snd ⁻¹' within f : Set ((s → ℝ) × Row η κ)) = univ ×ˢ within f := by ext ω; simp
  rw [Measure.prod_smul_right, this, ← Measure.prod_restrict, Measure.restrict_univ]

/-- The part of the base law on the rows of a group. -/
theorem part_base (hp : 0 < mass ρ f) : MeasurePreserving (fun ω : (s → ℝ) × Row η κ => (ω.1, rename (Function.invFun f) ω.2)) ((base s ρ)[|Prod.snd ⁻¹' within f]) (base s (part ρ f)) := by
  have pc := cond_prob' hp
  have pr := part_prob hp
  rw [cond_base]
  exact (MeasurePreserving.id (gv s)).prod ⟨rename_meas _, rfl⟩

/-- **The loss of the extended fit.** -/
theorem stretch_mean {C : ℝ} (T : Toll g C) (hρ : Model ρ o) (hf : Function.Injective f) {δ' : ℝ} (h : Fit (part ρ f) δ' A r) :
    mean (only f g) ρ A L (stretch f r) = mass ρ f * mean g (part ρ f) A L r := by
  have hp := hρ.mass_pos f
  have pr := part_prob hp
  unfold mean
  rw [only_int (P := base G ρ) (b := Prod.snd) measurePreserving_snd hp g (pred A L (stretch f r))]
  congr 1
  have mp := part_base (s := G) hp
  have mm := (T.int h.2.mb (h.2.score_meas L) (h.2.score_two (hρ.part hf).two L)).1
  change AEStronglyMeasurable (fun ω => g ω.2.2 (pred A L r ω)) _ at mm
  rw [← mp.map_eq] at mm ⊢
  rw [integral_map mp.measurable.aemeasurable mm]
  have mem : ∀ᵐ ω ∂((base G ρ)[|Prod.snd ⁻¹' within f]), ω ∈ (Prod.snd ⁻¹' within f : Set ((G → ℝ) × Row η κ)) := ae_cond_mem (measurable_snd (inside_meas f))
  refine integral_congr_ae (mem.mono fun ω hω => ?_)
  have : pred A L (stretch f r) ω = pred A L r (ω.1, rename (Function.invFun f) ω.2) := by
    unfold pred
    rw [stretch_in (a := seen A ω) hω]; rfl
  simp only [this]

/-- **Coercivity passes to all rows.** -/
theorem Steep.lift (hρ : Model ρ o) (S : Steep (part ρ f) (δ / mass ρ f) g) : Steep ρ δ (only f g) := by
  classical
  have hp := hρ.mass_pos f
  have pr := part_prob hp
  obtain ⟨C, C0, T⟩ := S.toll
  obtain ⟨h, C', h₀, T', hom, le, p0, low⟩ := S.floor
  have T'' : Toll h (max C' 0) := ⟨T'.conv, T'.nonneg, fun l y y' => (T'.lip l y y').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))⟩
  refine ⟨⟨C, C0, T.only C0.le f⟩, fun l y => ?_, only f h, max C' 0, mass ρ f * h₀, T''.only (le_max_right _ _) f, fun l y t t0 => ?_, fun l y => ?_, mul_pos hp p0, fun A L r m k => ?_⟩
  · unfold only; split_ifs
    · exact S.gaps _ _
    · rfl
  · unfold only; split_ifs
    · exact hom _ _ _ t0
    · rw [mul_zero]
  · unfold only; split_ifs
    · exact le _ _
    · exact le_rfl
  · obtain ⟨q0, k'⟩ := k.2.restrict hp
    have pc : IsProbabilityMeasure ((base G ρ)[|Prod.snd ⁻¹' within f]) := cond_isProbabilityMeasure q0
    unfold mean
    rw [only_int (P := base G ρ) (b := Prod.snd) measurePreserving_snd hp h (pred A L r)]
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    have m2 := (hρ.two)
    have two : MemLp (fun b : Row η G => b.1) 2 (part ρ f) := by
      refine (memLp_map_measure_iff (g := fun b : Row η G => b.1) measurable_fst.aestronglyMeasurable (rename_meas _).aemeasurable).2 ?_
      have : MemLp (fun b : Row η κ => b.1) 2 (ρ.restrict (within f)) := hρ.two.restrict _
      exact this.smul_measure (ENNReal.inv_ne_top.2 (inside_ne hp))
    obtain ⟨r', h1, h2, -⟩ := T'.standard two k' L
    exact (low A L r' m h1).trans h2

/-- **A unique best fit passes to all rows.** The displacement vanishes on the other rows. -/
theorem Best.lift {C : ℝ} (T : Toll g C) (hρ : Model ρ o) (hf : Function.Injective f) (h : Best (part ρ f) (δ / mass ρ f) g A L r) :
    Best ρ δ (MNL.only f g) A L (MNL.stretch f r) := by
  have pr := part_prob (hρ.mass_pos f)
  have hp := hρ.mass_pos f
  have val := stretch_mean (L := L) T hρ hf h.fit
  -- any fit, restricted to the group
  have core : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N R : Ω → G → ℝ} {b : Ω → Row η κ} {A' : Matrix G G ℝ} (L' : Matrix η G ℝ), Fits ρ δ A' P N b R →
      ∫ ω, MNL.only f g (b ω).2 (N ω + L'ᵀ *ᵥ (b ω).1 + R ω) ∂P = mass ρ f * ∫ ω, g (rename (Function.invFun f) (b ω)).2 (N ω + L'ᵀ *ᵥ (rename (Function.invFun f) (b ω)).1 + R ω) ∂(P[|b ⁻¹' within f]) :=
    fun {Ω} _ {P} _ {N R b A'} L' k => only_int (measurePreserving_snd.comp k.seen_law) hp g _
  refine ⟨h.fit.stretch hp, h.flatA, h.flatL, fun A' L' r' fA fL k => ?_, fun {Ω} _ {P} _ {N R b A' L'} k fA fL le => ?_⟩
  · obtain ⟨q0, k'⟩ := k.2.restrict hp
    have pc : IsProbabilityMeasure ((base G ρ)[|Prod.snd ⁻¹' within f]) := cond_isProbabilityMeasure q0
    obtain ⟨r₁, h1, h2, -⟩ := T.standard (hρ.part hf).two k' L'
    rw [val]
    refine (mul_le_mul_of_nonneg_left ((h.least A' L' r₁ fA fL h1).trans h2) hp.le).trans (le_of_eq ?_)
    exact (core L' k.2).symm
  · obtain ⟨q0, k'⟩ := k.restrict hp
    have pc : IsProbabilityMeasure (P[|b ⁻¹' within f]) := cond_isProbabilityMeasure q0
    rw [core L' k, val] at le
    obtain ⟨e1, e2, e3, e4⟩ := h.only k' fA fL (le_of_mul_le_mul_left le hp)
    have mE : MeasurableSet (b ⁻¹' within f) := k.mb (inside_meas f)
    have pE : P (b ⁻¹' within f) = ρ (within f) := (measurePreserving_snd.comp k.seen_law).measure_preimage (inside_meas f).nullMeasurableSet
    have inE : ∀ u : G → ℝ, ∫ ω in b ⁻¹' within f, (u ⬝ᵥ R ω) ^ 2 ∂P = δ * (u ⬝ᵥ A' *ᵥ u) := fun u => by
      have := e4 u
      unfold ProbabilityTheory.cond at this
      rw [integral_smul_measure, ENNReal.toReal_inv, pE, smul_eq_mul] at this
      change (mass ρ f)⁻¹ * _ = _ at this
      field_simp at this
      linarith
    have ti : ∀ u : G → ℝ, Integrable (fun ω => (u ⬝ᵥ R ω) ^ 2) P := fun u => (dot_memLp k.sq u).integrable_sq
    have outE : ∀ u : G → ℝ, ∫ ω in (b ⁻¹' within f)ᶜ, (u ⬝ᵥ R ω) ^ 2 ∂P = 0 := fun u => by
      have a := integral_add_compl mE (ti u)
      have b1 := k.budget u
      rw [inE] at a
      exact le_antisymm (by linarith) (integral_nonneg fun _ => sq_nonneg _)
    have zero : ∀ᵐ ω ∂P, ω ∈ (b ⁻¹' within f)ᶜ → R ω = 0 := by
      have a : ∀ i : G, ∀ᵐ ω ∂P, ω ∈ (b ⁻¹' within f)ᶜ → R ω i = 0 := fun i => by
        have z := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (ti (Pi.single i 1)).integrableOn).1 (outE (Pi.single i 1))
        refine ((ae_restrict_iff' mE.compl).1 z).mono fun ω hω hi => ?_
        have : (Pi.single i 1 ⬝ᵥ R ω) ^ 2 = 0 := hω hi
        rw [single_one_dotProduct] at this
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      filter_upwards [ae_all_iff.2 a] with ω hω hi
      exact funext fun i => hω i hi
    refine ⟨e1, e2, ?_, fun u => ?_⟩
    · have e3' : ∀ᵐ ω ∂P, ω ∈ b ⁻¹' within f → R ω = r (N ω, rename (Function.invFun f) (b ω)) := by
        refine (ae_restrict_iff' mE).1 ?_
        have : P.restrict (b ⁻¹' within f) = P (b ⁻¹' within f) • P[|b ⁻¹' within f] := by
          unfold ProbabilityTheory.cond
          rw [smul_smul, ENNReal.mul_inv_cancel q0 (measure_ne_top _ _), one_smul]
        rw [this]
        exact Measure.ae_smul_measure e3 _
      filter_upwards [e3', zero] with ω a1 a2
      by_cases hi : b ω ∈ within f
      · rw [stretch_in (a := (N ω, b ω)) hi]; exact a1 hi
      · rw [stretch_out (a := (N ω, b ω)) hi]; exact a2 hi
    · rw [← integral_add_compl mE (ti u), inE, outE, add_zero]

/-- The average loss of a group on the sample. -/
theorem only_bill (f : G → κ) {n d : ℕ} (x : Sample η κ n d) (Q : Matrix (Fin d) G ℝ) (L : Matrix η G ℝ) : bill (only f nll) x.1 (predictor x Q L) = (n : ℝ)⁻¹ * groupLoss f x Q L := by
  classical
  unfold bill groupLoss only
  rw [Finset.sum_filter]
  rfl

/-- A problem with one label is trivial. -/
theorem single_best [Subsingleton G] {ρ : Measure (Row η G)} [IsProbabilityMeasure ρ] (δ0 : 0 ≤ δ) :
    Steep ρ δ (nll : G → (G → ℝ) → ℝ) ∧ Best ρ δ nll (0 : Matrix G G ℝ) (0 : Matrix η G ℝ) (fun _ => 0) ∧ mean nll ρ (0 : Matrix G G ℝ) (0 : Matrix η G ℝ) (fun _ => 0) = 0 := by
  have fz : ∀ {ι : Type} (M : Matrix ι G ℝ), Flat M → M = 0 := fun {ι} M hM => by
    ext i j
    have := hM.sum i
    rwa [Fintype.sum_eq_single j fun k hk => absurd (Subsingleton.elim k j) hk] at this
  have nz : ∀ (l : G) (y : G → ℝ), nll l y = 0 := fun l y => by
    unfold nll loss MNL.normal
    rw [Fintype.sum_eq_single l fun i hi => absurd (Subsingleton.elim i l) hi, sub_self, Real.exp_zero, Real.log_one]
  have mz : ∀ A L r, mean nll ρ A L r = 0 := fun A L r => by unfold mean; simp only [nz, integral_zero]
  refine ⟨⟨⟨2, two_pos, nll_toll⟩, nll_cent, hinge, 2, 1, hinge_toll, fun l y t t0 => hinge_smul l y t0, hinge_loss, one_pos, fun A L r m _ => ?_⟩, ⟨zero_fit δ0 PosSemidef.zero, zero_mulVec _, zero_mulVec _, fun A' L' r' _ _ _ => by rw [mz, mz],
    fun {Ω} _ {P} _ {N R b A' L'} k fA fL _ => ?_⟩, mz _ _ _⟩
  · have := m.2
    rw [show A = 0 from fz A m.1.1, show L = 0 from fz L m.1.2] at this
    simp [sqn] at this
  · have e1 := fz A' fA
    have e2 := fz L' fL
    subst e1 e2
    have z : ∀ᵐ ω ∂P, R ω = 0 := by
      have a : ∀ i : G, ∀ᵐ ω ∂P, R ω i = 0 := fun i => by
        have b := k.budget (Pi.single i 1)
        rw [zero_mulVec, dotProduct_zero, mul_zero] at b
        refine (sq_zero (dot_memLp k.sq _) b).mono fun ω hω => ?_
        rwa [single_one_dotProduct] at hω
      exact (ae_all_iff.2 a).mono fun ω hω => funext hω
    refine ⟨rfl, rfl, z, fun u => ?_⟩
    rw [zero_mulVec, dotProduct_zero, mul_zero]
    exact integral_eq_zero_of_ae (z.mono fun ω hω => by
      change (u ⬝ᵥ R ω) ^ 2 = 0
      rw [hω, dotProduct_zero]; norm_num)

end MNL
