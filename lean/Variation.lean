import Likely

/-! **First order conditions at the optimal fit.** Directions of the displacement whose first order effect on the budget
is not positive are paid for by fresh noise of second order. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ} {r : (κ → ℝ) × Row η κ → κ → ℝ}

theorem grad_joint : Continuous fun p : κ × (κ → ℝ) => grad p.1 p.2 := continuous_prod_of_discrete_left.2 fun l => grad_cont l

theorem grad_abs (l : κ) (y : κ → ℝ) (i : κ) : |grad l y i| ≤ 1 := by
  unfold grad
  have h1 := soft_pos y i
  have h2 := soft_le y i
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

section general
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {b : Ω → Row η κ} {Y Y' : Ω → κ → ℝ}

theorem grad_meas (mb : Measurable b) (mY : Measurable Y) : Measurable fun ω => grad (b ω).2 (Y ω) :=
  grad_joint.measurable.comp ((measurable_snd.comp mb).prodMk mY)

theorem grad_two (mb : Measurable b) (mY : Measurable Y) : MemLp (fun ω => grad (b ω).2 (Y ω)) 2 P :=
  MemLp.of_bound (grad_meas mb mY).aestronglyMeasurable 1 (Eventually.of_forall fun _ => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => grad_abs _ _ i)

theorem dot_int {f g : Ω → κ → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) : Integrable (fun ω => f ω ⬝ᵥ g ω) P := by
  unfold dotProduct
  exact integrable_finsetSum _ fun i _ => (memLp_pi_iff.1 hf i).integrable_mul (memLp_pi_iff.1 hg i)

/-- **The first order condition.** If the loss does not decrease along a direction, the gradient has nonnegative mean product with it. -/
theorem first_order (mb : Measurable b) (mY : Measurable Y) (mY' : Measurable Y') (h1 : MemLp Y 2 P) (h2 : MemLp Y' 2 P) {v : ℝ} (e : ∫ ω, nll (b ω).2 (Y ω) ∂P ≤ v)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → v ≤ ∫ ω, nll (b ω).2 (Y ω + t • Y' ω) ∂P) : 0 ≤ ∫ ω, grad (b ω).2 (Y ω) ⬝ᵥ Y' ω ∂P := by
  have mt : ∀ t : ℝ, Measurable fun ω => Y ω + t • Y' ω := fun t => mY.add (mY'.const_smul t)
  have pos : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ ∫ ω, grad (b ω).2 (Y ω + t • Y' ω) ⬝ᵥ Y' ω ∂P := fun t t0 t1 => by
    have ht2 : MemLp (fun ω => t • Y' ω) 2 P := h2.const_smul t
    have i1 := nll_toll.int mb mY h1
    have i2 := nll_toll.int mb (mt t) (h1.add ht2)
    have i3 : Integrable (fun ω => t * (grad (b ω).2 (Y ω + t • Y' ω) ⬝ᵥ Y' ω)) P := (dot_int (grad_two mb (mt t)) h2).const_mul t
    have le : ∫ ω, (nll (b ω).2 (Y ω + t • Y' ω) - nll (b ω).2 (Y ω)) ∂P ≤ ∫ ω, t * (grad (b ω).2 (Y ω + t • Y' ω) ⬝ᵥ Y' ω) ∂P :=
      integral_mono (i2.sub i1) i3 fun ω => by
        have := loss_tangent (b ω).2 (Y ω + t • Y' ω) (Y ω)
        rw [sub_add_cancel_left, dotProduct_neg, dotProduct_smul, smul_eq_mul] at this
        change loss _ _ - loss _ _ ≤ _
        linarith
    rw [integral_sub i2 i1, integral_const_mul] at le
    have := h t t0 t1
    exact nonneg_of_mul_nonneg_right (show 0 ≤ t * _ by linarith) t0
  have lim : Tendsto (fun n : ℕ => ∫ ω, grad (b ω).2 (Y ω + (1 / ((n : ℝ) + 1)) • Y' ω) ⬝ᵥ Y' ω ∂P) atTop (𝓝 (∫ ω, grad (b ω).2 (Y ω) ⬝ᵥ Y' ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => ∑ i, |Y' ω i|) (fun n => (dot_int (grad_two mb (mt _)) h2).1) ?_ (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)
    · exact integrable_finsetSum _ fun i _ => ((memLp_pi_iff.1 h2 i).integrable one_le_two).abs
    · rw [Real.norm_eq_abs]
      unfold dotProduct
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (grad_abs _ _ i) (abs_nonneg _)).trans (le_of_eq (one_mul _))
    · have c : Continuous fun t : ℝ => grad (b ω).2 (Y ω + t • Y' ω) ⬝ᵥ Y' ω := by
        have : Continuous fun t : ℝ => grad (b ω).2 (Y ω + t • Y' ω) := (grad_cont _).comp (by fun_prop)
        unfold dotProduct
        exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp this).mul continuous_const
      have := (c.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [Function.comp_def] using this
  refine ge_of_tendsto lim (Eventually.of_forall fun n => pos _ (by positivity) ?_)
  rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]

end general

theorem Likely.value (_ : Likely ρ δ A L r) : ∫ ω, nll ω.2.2 (out A L r ω) ∂(base κ ρ) ≤ mean nll ρ A L r := le_rfl

/-- **Variation of the mark coefficients.** -/
theorem Likely.vary_marks (hρ : MemLp (fun b : Row η κ => b.1) 2 ρ) (h : Likely ρ δ A L r) (L' : Matrix η κ ℝ) : 0 ≤ ∫ ω, grad ω.2.2 (out A L r ω) ⬝ᵥ (L'ᵀ *ᵥ ω.2.1) ∂(base κ ρ) := by
  refine first_order (b := fun ω : (κ → ℝ) × Row η κ => ω.2) measurable_snd (h.fit.2.score_meas L) ((mulVec_cont _).measurable.comp (measurable_fst.comp measurable_snd)) (h.fit.2.score_two hρ L)
    (memLp_mulVec _ (h.fit.2.marks_two hρ)) h.value fun t _ _ => ?_
  refine (h.all hρ h.fit.2 (L' := L + t • L')).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun ω => congrArg _ ?_)))
  unfold out
  simp only [transpose_add, transpose_smul, add_mulVec, smul_mulVec]
  abel

/-- **Variation by a linear map** of the noise and the displacement together. -/
theorem Likely.vary_both (hρ : MemLp (fun b : Row η κ => b.1) 2 ρ) (h : Likely ρ δ A L r) (B : Matrix κ κ ℝ) :
    0 ≤ ∫ ω, grad ω.2.2 (out A L r ω) ⬝ᵥ (B *ᵥ (root A *ᵥ ω.1 + r (seen A ω))) ∂(base κ ρ) := by
  refine first_order (b := fun ω : (κ → ℝ) × Row η κ => ω.2) measurable_snd (h.fit.2.score_meas L) ((mulVec_cont _).measurable.comp (h.fit.2.mN.add h.fit.2.mR)) (h.fit.2.score_two hρ L)
    (memLp_mulVec _ (h.fit.2.noise_two.add h.fit.2.sq)) h.value fun t _ _ => ?_
  refine (h.all hρ (h.fit.2.push (1 + t • B)) (L' := L)).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun ω => congrArg _ ?_)))
  unfold out
  simp only [add_mulVec, one_mulVec, smul_mulVec, mulVec_add, smul_add]
  abel

/-- **Variation of the displacement.** A direction whose mixed moment with the displacement is not positive needs budget of
second order only, which fresh noise provides at no first order cost. -/
theorem Likely.vary (hρ : MemLp (fun b : Row η κ => b.1) 2 ρ) (δ0 : 0 < δ) (h : Likely ρ δ A L r) {Z : (κ → ℝ) × Row η κ → κ → ℝ} (mZ : Measurable Z) (Z2 : MemLp Z 2 (base κ ρ))
    (hZ : ∀ v : κ → ℝ, ∫ ω, (v ⬝ᵥ r (seen A ω)) * (v ⬝ᵥ Z ω) ∂(base κ ρ) ≤ 0) : 0 ≤ ∫ ω, grad ω.2.2 (out A L r ω) ⬝ᵥ Z ω ∂(base κ ρ) := by
  obtain ⟨E, hE⟩ : ∃ E, E = ∫ ω, len (Z ω) ∂(base κ ρ) := ⟨_, rfl⟩
  have E0 : 0 ≤ E := by rw [hE]; exact integral_nonneg fun _ => len_nonneg _
  obtain ⟨c, hc⟩ : ∃ c, c = √(E / δ) := ⟨_, rfl⟩
  have c2 : δ * c ^ 2 = E := by rw [hc, Real.sq_sqrt (by positivity)]; field_simp
  have R2 := h.fit.2.sq
  have mp : MeasurePreserving (fun x : ((κ → ℝ) × Row η κ) × (κ → ℝ) => x.1) ((base κ ρ).prod (gv κ)) (base κ ρ) := measurePreserving_fst
  have mg : MeasurePreserving (fun x : ((κ → ℝ) × Row η κ) × (κ → ℝ) => x.2) ((base κ ρ).prod (gv κ)) (gv κ) := measurePreserving_snd
  have zb : ∀ v : κ → ℝ, ∫ ω, (v ⬝ᵥ Z ω) ^ 2 ∂(base κ ρ) ≤ E * len v := fun v => by
    have i := (len_int Z2).1
    rw [hE, ← integral_mul_const]
    refine integral_mono (dot_memLp Z2 v).integrable_sq (i.mul_const _) fun ω => ?_
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (Z ω)
    change (∑ i, v i * Z ω i) ^ 2 ≤ (∑ i, Z ω i * Z ω i) * ∑ i, v i * v i
    simp only [← sq]
    linarith
  have fits : ∀ t : ℝ, 0 < t → Fits ρ δ (A + ((t * c) • (1 : Matrix κ κ ℝ)) * ((t * c) • (1 : Matrix κ κ ℝ))ᵀ) ((base κ ρ).prod (gv κ))
      (fun x => root A *ᵥ x.1.1 + ((t * c) • (1 : Matrix κ κ ℝ)) *ᵥ x.2) (fun x => x.1.2) (fun x => r (seen A x.1) + t • Z x.1) := fun t t0 => by
    have psd2 : (((t * c) • (1 : Matrix κ κ ℝ)) * ((t * c) • (1 : Matrix κ κ ℝ))ᵀ).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose ((t * c) • (1 : Matrix κ κ ℝ))
    refine ⟨h.fit.2.psd.add psd2, ((mulVec_cont _).measurable.comp (measurable_fst.comp measurable_fst)).add ((mulVec_cont _).measurable.comp measurable_snd), measurable_snd.comp measurable_fst,
      (h.fit.2.mR.comp measurable_fst).add ((mZ.comp measurable_fst).const_smul t), noise_law h.fit.2.psd h.fit.2.seen_law _, ?_, fun v => ?_⟩
    · have a1 : MemLp (fun x : ((κ → ℝ) × Row η κ) × (κ → ℝ) => r (seen A x.1)) 2 ((base κ ρ).prod (gv κ)) := R2.comp_measurePreserving mp
      have a2 : MemLp (fun x : ((κ → ℝ) × Row η κ) × (κ → ℝ) => t • Z x.1) 2 ((base κ ρ).prod (gv κ)) := (Z2.comp_measurePreserving mp).const_smul t
      exact a1.add a2
    · have a1 := dot_memLp R2 v
      have a2 := dot_memLp Z2 v
      have a3 : MemLp (fun ω => v ⬝ᵥ r (seen A ω) + t * (v ⬝ᵥ Z ω)) 2 (base κ ρ) := a1.add (a2.const_mul t)
      have e1 : ∫ x, (v ⬝ᵥ (r (seen A x.1) + t • Z x.1)) ^ 2 ∂((base κ ρ).prod (gv κ)) = ∫ ω, (v ⬝ᵥ r (seen A ω) + t * (v ⬝ᵥ Z ω)) ^ 2 ∂(base κ ρ) := by
        rw [← moved mp a3]
        exact integral_congr_ae (Eventually.of_forall fun x => by simp only [dotProduct_add, dotProduct_smul, smul_eq_mul])
      have i1 := a1.integrable_sq
      have i2 : Integrable (fun ω => 2 * t * ((v ⬝ᵥ r (seen A ω)) * (v ⬝ᵥ Z ω))) (base κ ρ) := (a1.integrable_mul a2).const_mul _
      have i3 : Integrable (fun ω => t ^ 2 * (v ⬝ᵥ Z ω) ^ 2) (base κ ρ) := a2.integrable_sq.const_mul _
      have i12 : Integrable (fun ω => (v ⬝ᵥ r (seen A ω)) ^ 2 + 2 * t * ((v ⬝ᵥ r (seen A ω)) * (v ⬝ᵥ Z ω))) (base κ ρ) := i1.add i2
      have e2 : ∀ ω, (v ⬝ᵥ r (seen A ω) + t * (v ⬝ᵥ Z ω)) ^ 2 = (v ⬝ᵥ r (seen A ω)) ^ 2 + 2 * t * ((v ⬝ᵥ r (seen A ω)) * (v ⬝ᵥ Z ω)) + t ^ 2 * (v ⬝ᵥ Z ω) ^ 2 := fun ω => by ring
      rw [e1]
      simp only [e2]
      rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul]
      have b1 := h.fit.2.budget v
      have b2 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * t by positivity) (hZ v)
      have b3 := mul_le_mul_of_nonneg_left (zb v) (sq_nonneg t)
      have e3 : v ⬝ᵥ (A + ((t * c) • (1 : Matrix κ κ ℝ)) * ((t * c) • (1 : Matrix κ κ ℝ))ᵀ) *ᵥ v = v ⬝ᵥ A *ᵥ v + t ^ 2 * c ^ 2 * len v := by
        rw [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul, smul_smul, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
        unfold len; ring
      rw [e3]
      have : t ^ 2 * (E * len v) = δ * (t ^ 2 * c ^ 2 * len v) := by rw [← c2]; ring
      linarith
  -- the direction with fresh noise
  have mO : Measurable fun x : ((κ → ℝ) × Row η κ) × (κ → ℝ) => out A L r x.1 := (h.fit.2.score_meas L).comp measurable_fst
  have O2 : MemLp (fun x : ((κ → ℝ) × Row η κ) × (κ → ℝ) => out A L r x.1) 2 ((base κ ρ).prod (gv κ)) := (h.fit.2.score_two hρ L).comp_measurePreserving mp
  have Z2' : MemLp (fun x : ((κ → ℝ) × Row η κ) × (κ → ℝ) => Z x.1) 2 ((base κ ρ).prod (gv κ)) := Z2.comp_measurePreserving mp
  have g2 : MemLp (fun x : ((κ → ℝ) × Row η κ) × (κ → ℝ) => c • x.2) 2 ((base κ ρ).prod (gv κ)) := (gv_two.comp_measurePreserving mg).const_smul c
  have mb : Measurable fun x : ((κ → ℝ) × Row η κ) × (κ → ℝ) => x.1.2 := measurable_snd.comp measurable_fst
  have fo := first_order (P := (base κ ρ).prod (gv κ)) (b := fun x => x.1.2) (Y := fun x => out A L r x.1) (Y' := fun x => c • x.2 + Z x.1) (v := mean nll ρ A L r) mb mO
    ((measurable_snd.const_smul c).add (mZ.comp measurable_fst)) O2 (g2.add Z2') (le_of_eq (by
      have mm := (nll_toll.int h.fit.2.mb (h.fit.2.score_meas L) (h.fit.2.score_two hρ L)).1
      unfold mean
      rw [← mp.map_eq] at mm
      have := integral_map mp.measurable.aemeasurable mm
      rw [mp.map_eq] at this
      exact this.symm)) fun t t0 _ => (h.all hρ (fits t t0) (L' := L)).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun x => congrArg _ (by
        unfold out
        simp only [smul_mulVec, one_mulVec, smul_add, smul_smul]
        abel))))
  have gr : MemLp (fun x : ((κ → ℝ) × Row η κ) × (κ → ℝ) => grad x.1.2.2 (out A L r x.1)) 2 ((base κ ρ).prod (gv κ)) := grad_two mb mO
  simp only [dotProduct_add] at fo
  rw [integral_add (dot_int gr g2) (dot_int gr Z2')] at fo
  have z1 : ∫ x : ((κ → ℝ) × Row η κ) × (κ → ℝ), grad x.1.2.2 (out A L r x.1) ⬝ᵥ (c • x.2) ∂((base κ ρ).prod (gv κ)) = 0 := by
    rw [integral_prod _ (dot_int gr g2)]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun ω => ?_)
    simp only [dotProduct_smul, smul_eq_mul]
    rw [integral_const_mul, gv_mean, mul_zero]; rfl
  have z2 : ∫ x : ((κ → ℝ) × Row η κ) × (κ → ℝ), grad x.1.2.2 (out A L r x.1) ⬝ᵥ Z x.1 ∂((base κ ρ).prod (gv κ)) = ∫ ω, grad ω.2.2 (out A L r ω) ⬝ᵥ Z ω ∂(base κ ρ) := by
    have i := (dot_int (grad_two (P := base κ ρ) (b := fun ω : (κ → ℝ) × Row η κ => ω.2) measurable_snd (h.fit.2.score_meas L)) Z2).1
    rw [← mp.map_eq] at i
    have := integral_map mp.measurable.aemeasurable i
    rw [mp.map_eq] at this
    exact this.symm
  rw [z1, z2, zero_add] at fo
  exact fo

end MNL
