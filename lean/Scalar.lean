import Turn

/-! **The scalar test.** With symmetric classes a scalar noise and a multiple of `T` pass the matrix test exactly
when one mean squared distance passes. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {o : Option η} {B : Matrix κ η ℝ} {δ : ℝ}

/-- The point `Z + b T`, where `Z` is the standard normal vector with sum zero. -/
def spot (B : Matrix κ η ℝ) (b : ℝ) (ω : (κ → ℝ) × Row η κ) : κ → ℝ := cent κ *ᵥ ω.1 + b • (B *ᵥ ω.2.1)

/-- The mean squared distance `(1/r) E dist²(Z + b T, K_l(t))`, with `r = k - 1`. -/
def meanDist (ρ : Measure (Row η κ)) (B : Matrix κ η ℝ) (b t : ℝ) : ℝ := (∫ ω, near t ω.2.2 (spot B b ω) ∂(base κ ρ)) / (Fintype.card κ - 1)

theorem spot_sum (h : Exchangeable ρ o B) (b : ℝ) (ω : (κ → ℝ) × Row η κ) : ∑ i, spot B b ω i = 0 := by
  unfold spot
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_cent, h.sum, mul_zero, add_zero]

theorem spot_meas (B : Matrix κ η ℝ) (b : ℝ) : Measurable (spot B b) :=
  ((mulVec_cont _).measurable.comp measurable_fst).add (((mulVec_cont _).measurable.comp (measurable_fst.comp measurable_snd)).const_smul b)

theorem spot_two (h : Exchangeable ρ o B) (b : ℝ) : MemLp (spot B b) 2 (base κ ρ) := by
  have b2 := base_two (s := κ) h.two
  have m1 : MemLp (fun ω : (κ → ℝ) × Row η κ => cent κ *ᵥ ω.1) 2 (base κ ρ) := memLp_mulVec _ b2.1
  have m2 : MemLp (fun ω : (κ → ℝ) × Row η κ => B *ᵥ ω.2.1) 2 (base κ ρ) := memLp_mulVec _ b2.2
  exact m1.add (m2.const_smul b)

/-- The displacement of the point to its projection. -/
def pull (B : Matrix κ η ℝ) (b t : ℝ) (ω : (κ → ℝ) × Row η κ) : κ → ℝ := foot t ω.2.2 (spot B b ω) - spot B b ω

theorem foot_joint (t : ℝ) : Continuous fun p : κ × (κ → ℝ) => foot t p.1 p.2 := continuous_prod_of_discrete_left.2 fun l => foot_cont t l

theorem pull_meas (B : Matrix κ η ℝ) (b t : ℝ) : Measurable (pull B b t) :=
  ((foot_joint t).measurable.comp ((measurable_snd.comp measurable_snd).prodMk (spot_meas B b))).sub (spot_meas B b)

theorem near_pull (b t : ℝ) (ω : (κ → ℝ) × Row η κ) : near t ω.2.2 (spot B b ω) = len (pull B b t ω) := near_eq _ _ _

theorem pull_two (h : Exchangeable ρ o B) (b t : ℝ) : MemLp (pull B b t) 2 (base κ ρ) := by
  have s2 := spot_two h b
  have j := (len_int s2).1
  refine memLp_pi_iff.2 fun i => ?_
  have m : Measurable fun ω => pull B b t ω i := (measurable_pi_apply i).comp (pull_meas B b t)
  refine (memLp_two_iff_integrable_sq m.aestronglyMeasurable).2 ?_
  refine (((integrable_const (2 * t ^ 2)).add (j.const_mul 2)) : Integrable (fun ω => 2 * t ^ 2 + 2 * len (spot B b ω)) (base κ ρ)).mono' (m.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  have ne : Nonempty κ := ⟨i⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have a1 : pull B b t ω i ^ 2 ≤ len (pull B b t ω) := by
    unfold len dotProduct
    refine le_trans (le_of_eq (sq _)) (Finset.single_le_sum (f := fun i => pull B b t ω i * pull B b t ω i) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))
  have a2 := near_le (spot B b ω) (tip_mem t ω.2.2)
  rw [near_pull] at a2
  have a3 : len (tip' t ω.2.2) ≤ t ^ 2 := by
    refine (len_cent_le _).trans (le_of_eq ?_)
    unfold len; rw [single_dotProduct, Pi.single_eq_same]; ring
  have a4 : len (tip' t ω.2.2 - spot B b ω) ≤ 2 * len (tip' t ω.2.2) + 2 * len (spot B b ω) := by
    have := len_nonneg (tip' t ω.2.2 + spot B b ω)
    unfold len at this ⊢
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add] at this ⊢
    linarith
  change _ ≤ 2 * t ^ 2 + 2 * len (spot B b ω)
  linarith

theorem near_int (h : Exchangeable ρ o B) (b t : ℝ) : Integrable (fun ω => near t ω.2.2 (spot B b ω)) (base κ ρ) := by
  simp only [near_pull]; exact (len_int (pull_two h b t)).1

/-- The second moments of a random vector. -/
theorem second_quad {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {R : Ω → κ → ℝ} (h : MemLp R 2 P) (v : κ → ℝ) :
    v ⬝ᵥ (Matrix.of fun j k => ∫ ω, R ω j * R ω k ∂P) *ᵥ v = ∫ ω, (v ⬝ᵥ R ω) ^ 2 ∂P := by
  have i1 : ∀ j k, Integrable (fun ω => v j * (v k * (R ω j * R ω k))) P := fun j k =>
    (((memLp_pi_iff.1 h j).integrable_mul (memLp_pi_iff.1 h k)).const_mul _).const_mul _
  have e : ∀ ω, (v ⬝ᵥ R ω) ^ 2 = ∑ j, ∑ k, v j * (v k * (R ω j * R ω k)) := fun ω => by
    rw [sq, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => i1 j k]
  unfold dotProduct mulVec dotProduct
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => i1 j k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_const_mul]
  change v j * ((∫ ω, R ω j * R ω k ∂P) * v k) = _
  ring

/-- Permuting the normal vector and the row. -/
theorem Exchangeable.both (h : Exchangeable ρ o B) (σ : Equiv.Perm κ) :
    MeasurePreserving (fun ω : (κ → ℝ) × Row η κ => (reads σ *ᵥ ω.1, permute B σ ω.2)) (base κ ρ) (base κ ρ) := by
  have g : MeasurePreserving (fun z : κ → ℝ => reads σ *ᵥ z) (gv κ) (gv κ) := by
    refine ⟨(mulVec_cont _).measurable, ?_⟩
    have p1 : (1 : Matrix κ κ ℝ).PosSemidef := PosSemidef.one
    have e1 := image_normal p1 (reads σ : Matrix κ κ ℝ) (mul_eq_one_comm.1 (reads_gram σ))
    have e2 := image_normal p1 (1 : Matrix κ κ ℝ) (by rw [transpose_one, Matrix.mul_one])
    simp only [one_mulVec] at e2
    rw [e1, ← e2]
    exact Measure.map_id
  exact g.prod (h.turn_mp σ)

theorem trace_cent [Nonempty κ] : (cent κ).trace = Fintype.card κ - 1 := by
  have : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold cent
  rw [trace_sub, trace_one]
  simp only [Matrix.trace, diag_apply, of_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_inv_cancel₀ this]

/-- **The second moments of the displacement are scalar.** -/
theorem pull_moment (h : Exchangeable ρ o B) (hκ : 2 ≤ Fintype.card κ) (b t : ℝ) (v : κ → ℝ) :
    ∫ ω, (v ⬝ᵥ pull B b t ω) ^ 2 ∂(base κ ρ) = meanDist ρ B b t * (v ⬝ᵥ cent κ *ᵥ v) := by
  have ne : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  have p2 := pull_two h b t
  obtain ⟨M, hM⟩ : ∃ M : Matrix κ κ ℝ, M = Matrix.of fun j k => ∫ ω, pull B b t ω j * pull B b t ω k ∂(base κ ρ) := ⟨_, rfl⟩
  have int : ∀ j k, Integrable (fun ω => pull B b t ω j * pull B b t ω k) (base κ ρ) := fun j k => (memLp_pi_iff.1 p2 j).integrable_mul (memLp_pi_iff.1 p2 k)
  have mv : ∀ (σ : Equiv.Perm κ) (ω : (κ → ℝ) × Row η κ), pull B b t (reads σ *ᵥ ω.1, permute B σ ω.2) = pull B b t ω ∘ σ := fun σ ω => by
    have s : spot B b (reads σ *ᵥ ω.1, permute B σ ω.2) = spot B b ω ∘ σ := by
      unfold spot
      rw [h.mark σ ω.2, mulVec_mulVec, reads_cent, ← mulVec_mulVec, reads_comp]
      rfl
    unfold pull
    rw [s]
    change foot t (σ.symm ω.2.2) _ - _ = _
    rw [foot_perm]
    rfl
  have inv : ∀ (σ : Equiv.Perm κ) i j, M (σ i) (σ j) = M i j := fun σ i j => by
    rw [hM, of_apply, of_apply, ← expect (h.both σ) (int i j).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [mv]; rfl
  have fl : Flat M := by
    unfold Flat
    ext i
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply]
    rw [hM]
    simp only [of_apply]
    rw [← integral_finsetSum _ fun j _ => int i j]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun ω => ?_)
    have s : ∑ j, pull B b t ω j = 0 := by
      unfold pull
      simp only [Pi.sub_apply]
      rw [Finset.sum_sub_distrib, (foot_mem t ω.2.2 _).1, spot_sum h, sub_zero]
    simp only [← Finset.mul_sum, s, mul_zero, Pi.zero_apply]
  obtain ⟨c, hc⟩ := scalar_of inv fl
  have tr : M.trace = ∫ ω, near t ω.2.2 (spot B b ω) ∂(base κ ρ) := by
    simp only [near_pull]
    rw [(len_int p2).2, hM]
    unfold Matrix.trace
    simp only [diag_apply, of_apply, sq]
  have r0 : (Fintype.card κ : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hκ
    exact ne_of_gt (by linarith)
  have ec : c = meanDist ρ B b t := by
    rw [hc, trace_smul, trace_cent, smul_eq_mul] at tr
    unfold meanDist
    rw [← tr, mul_div_cancel_right₀ _ r0]
  rw [← second_quad p2 v, ← hM, hc, ec, smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem psd_scale {c : ℝ} (c0 : 0 ≤ c) [Nonempty κ] : (c • cent κ).PosSemidef := psd_cent.smul c0

theorem root_scale [Nonempty κ] {q : ℝ} (q0 : 0 ≤ q) : root (q ^ 2 • cent κ) = q • cent κ := by
  have h1 : (q • cent κ) * (q • cent κ) = q ^ 2 • cent κ := by
    rw [Matrix.smul_mul, Matrix.mul_smul, cent_sq, smul_smul, sq]
  have h2 : (0 : Matrix κ κ ℝ) ≤ q • cent κ := nonneg_iff_posSemidef.mpr (psd_scale q0)
  have h3 : (0 : Matrix κ κ ℝ) ≤ q ^ 2 • cent κ := nonneg_iff_posSemidef.mpr (psd_scale (sq_nonneg q))
  exact (CFC.sqrt_eq_iff _ _ h3 h2).2 h1

theorem signal (B : Matrix κ η ℝ) (c : ℝ) (x : η → ℝ) : (c • Bᵀ)ᵀ *ᵥ x = c • (B *ᵥ x) := by
  rw [transpose_smul, transpose_transpose, smul_mulVec]

/-- The fit whose training scores are `q Π(Z + b T)`. -/
theorem scalar_fit (h : Exchangeable ρ o B) (hκ : 2 ≤ Fintype.card κ) {q b t : ℝ} (hm : meanDist ρ B b t ≤ δ) :
    Fits ρ δ (q ^ 2 • cent κ) (base κ ρ) (fun ω => (q • cent κ) *ᵥ ω.1) Prod.snd (fun ω => q • pull B b t ω) := by
  have ne : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  have psd : (q ^ 2 • cent κ).PosSemidef := psd_scale (sq_nonneg q)
  refine ⟨psd, (mulVec_cont _).measurable.comp measurable_fst, measurable_snd, (pull_meas B b t).const_smul q, ?_, (pull_two h b t).const_smul q, fun v => ?_⟩
  · have g : MeasurePreserving (fun z : κ → ℝ => (q • cent κ) *ᵥ z) (gv κ) (gauss (q ^ 2 • cent κ)) :=
      ⟨(mulVec_cont _).measurable, image_normal psd _ (by rw [transpose_smul, cent_symm, Matrix.smul_mul, Matrix.mul_smul, cent_sq, smul_smul, sq])⟩
    exact (g.prod (MeasurePreserving.id ρ)).map_eq
  · have e : ∀ ω, (v ⬝ᵥ q • pull B b t ω) ^ 2 = q ^ 2 * (v ⬝ᵥ pull B b t ω) ^ 2 := fun ω => by rw [dotProduct_smul, smul_eq_mul]; ring
    simp only [e]
    rw [integral_const_mul, pull_moment h hκ, smul_mulVec, dotProduct_smul, smul_eq_mul]
    have c0 := cent_nonneg (κ := κ) v
    have := mul_le_mul_of_nonneg_right hm c0
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg q)]

/-- The training scores of this fit. -/
theorem scalar_out (q b t : ℝ) (ω : (κ → ℝ) × Row η κ) :
    (q • cent κ) *ᵥ ω.1 + ((q * b) • Bᵀ)ᵀ *ᵥ ω.2.1 + q • pull B b t ω = q • foot t ω.2.2 (spot B b ω) := by
  rw [signal, smul_mulVec]
  unfold pull spot
  module

/-- **The scalar test is sufficient.** -/
theorem scalar_passes (h : Exchangeable ρ o B) (hκ : 2 ≤ Fintype.card κ) {q b t : ℝ} (q0 : 0 ≤ q) (hm : meanDist ρ B b t ≤ δ) :
    Passes ρ δ (even κ (q * t)) (q ^ 2 • cent κ) ((q * b) • Bᵀ) := by
  refine (scalar_fit h hκ (q := q) hm).passes (Eventually.of_forall fun ω => ?_)
  rw [scalar_out]
  exact Keeps.smul (m := even κ t) (foot_mem t ω.2.2 (spot B b ω)).2 q0

/-- **The scalar test is necessary.** -/
theorem scalar_needs (h : Exchangeable ρ o B) (hκ : 2 ≤ Fintype.card κ) {q b t : ℝ} (q0 : 0 < q)
    (hp : Passes ρ δ (even κ (q * t)) (q ^ 2 • cent κ) ((q * b) • Bᵀ)) : meanDist ρ B b t ≤ δ := by
  have ne : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨r, h1, h2⟩ := hp
  have r0 : 0 < (Fintype.card κ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hκ
    linarith
  have li := len_int h1.2.sq
  have a1 : ∀ᵐ ω ∂(base κ ρ), near t ω.2.2 (spot B b ω) ≤ (q ^ 2)⁻¹ * len (r (seen (q ^ 2 • cent κ) ω)) := by
    filter_upwards [h2] with ω hω
    rw [root_scale q0.le, signal, smul_mulVec] at hω
    have hω := hω.smul (inv_nonneg.2 q0.le)
    have e1 : (fun i j => q⁻¹ * even κ (q * t) i j) = even κ t := by
      funext i j; change q⁻¹ * (q * t) = t; rw [← mul_assoc, inv_mul_cancel₀ q0.ne', one_mul]
    rw [e1] at hω
    refine (near_keeps (spot_sum h b ω) hω).trans (le_of_eq ?_)
    have e2 : q⁻¹ • (q • cent κ *ᵥ ω.1 + (q * b) • B *ᵥ ω.2.1 + r (seen (q ^ 2 • cent κ) ω)) - spot B b ω = q⁻¹ • r (seen (q ^ 2 • cent κ) ω) := by
      unfold spot
      rw [smul_add, smul_add, smul_smul, smul_smul, ← mul_assoc, inv_mul_cancel₀ q0.ne', one_mul, one_smul, add_sub_cancel_left]
    rw [e2]
    unfold len
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, sq, mul_inv]
  have a2 := integral_mono_ae (near_int h b t) (li.1.const_mul _) a1
  rw [integral_const_mul, li.2] at a2
  have a3 : ∑ i, ∫ ω, r (seen (q ^ 2 • cent κ) ω) i ^ 2 ∂(base κ ρ) ≤ δ * (q ^ 2 * (Fintype.card κ - 1)) := by
    have : ∀ i, ∫ ω, r (seen (q ^ 2 • cent κ) ω) i ^ 2 ∂(base κ ρ) ≤ δ * (q ^ 2 • cent κ) i i := fun i => by
      have b := h1.2.budget (Pi.single i 1)
      simp only [single_one_dotProduct, mulVec_single_one] at b
      exact b
    refine (Finset.sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
    rw [← Finset.mul_sum]
    congr 1
    have : ∑ i, (q ^ 2 • cent κ) i i = (q ^ 2 • cent κ).trace := rfl
    rw [this, trace_smul, trace_cent, smul_eq_mul]
  unfold meanDist
  rw [div_le_iff₀ r0]
  have q2 : 0 < q ^ 2 := pow_pos q0 2
  refine a2.trans ((mul_le_mul_of_nonneg_left a3 (inv_nonneg.2 q2.le)).trans (le_of_eq ?_))
  field_simp

/-- The cost of the scalar parameters. -/
theorem scalar_cost (h : Exchangeable ρ o B) (hκ : 2 ≤ Fintype.card κ) {a c : ℝ} (hc : B = 0 → c = 0) :
    cost o (a • cent κ) (c • Bᵀ) = (Fintype.card κ - 1) * (a + c ^ 2) := by
  have ne : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  unfold cost
  rw [pen_frame h.frame h.span, trace_smul, trace_cent, Matrix.mul_smul, sqn_smul, smul_eq_mul]
  rcases h.span with hB | hB
  · rw [hB, sqn_trace, cent_symm, cent_sq, trace_cent]; ring
  · rw [hc hB]; ring

theorem flat_scale [Nonempty κ] (a : ℝ) : Flat (a • cent κ) := cent_flat.smul a

theorem flat_signal (h : Exchangeable ρ o B) (c : ℝ) : Flat (c • Bᵀ) := (frame_flat h.span).smul c

end MNL
