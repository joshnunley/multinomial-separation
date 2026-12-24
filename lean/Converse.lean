import Balance
import Halves

/-! **The equations determine the optimal fit.** Every solution of the equations is an optimal fit, so the solution is
unique, and there is none at or above the first split. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

section mirror
variable {s t B : Type} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t] [MeasurableSpace B] {ρ : Measure B} [IsProbabilityMeasure ρ]

/-- An orthogonal map preserves the standard normal law. -/
theorem ortho_law {S : Matrix s s ℝ} (h : S * Sᵀ = 1) : MeasurePreserving (fun z : s → ℝ => S *ᵥ z) (gv s) (gv s) :=
  ⟨(mulVec_cont _).measurable, (image_normal PosSemidef.one S h).trans normal_one⟩

/-- An integral that changes sign under a measure preserving map vanishes. -/
theorem odd_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → Ω} (h : MeasurePreserving g P P) {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) (e : ∀ ω, f (g ω) = -f ω) :
    ∫ ω, f ω ∂P = 0 := by
  have hf' := hf
  rw [← h.map_eq] at hf'
  have q := integral_map h.measurable.aemeasurable hf'
  rw [h.map_eq] at q
  simp only [e] at q
  rw [integral_neg] at q
  linarith

theorem reflect {w : s → ℝ} (hw : w ≠ 0) : ∃ S : Matrix s s ℝ, S * Sᵀ = 1 ∧ (∀ M : Matrix s s ℝ, M *ᵥ w = 0 → M * S = M) ∧ ∀ z, w ⬝ᵥ S *ᵥ z = -(w ⬝ᵥ z) := by
  have l0 : len w ≠ 0 := fun h => hw (dotProduct_self_eq_zero.1 h)
  obtain ⟨c, hc⟩ : ∃ c, c = 2 / len w := ⟨_, rfl⟩
  have c1 : c * len w = 2 := by rw [hc]; field_simp
  obtain ⟨V, hV⟩ : ∃ V, V = c • vecMulVec w w := ⟨_, rfl⟩
  have sV : Vᵀ = V := by rw [hV, transpose_smul, transpose_vecMulVec]
  have VV : V * V = (2 : ℝ) • V := by
    ext i j
    rw [hV]
    change ∑ k, c * (w i * w k) * (c * (w k * w j)) = 2 * (c * (w i * w j))
    have : ∀ k, c * (w i * w k) * (c * (w k * w j)) = c * (w i * w j) * (c * (w k * w k)) := fun k => by ring
    simp only [this]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    change c * (w i * w j) * (c * len w) = _
    rw [c1]; ring
  refine ⟨1 - V, ?_, fun M hM => ?_, fun z => ?_⟩
  · rw [transpose_sub, transpose_one, sV, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, VV, two_smul]; abel
  · have : M * V = 0 := by
      rw [hV, Matrix.mul_smul, mul_vecMulVec, hM]
      ext i j; simp [vecMulVec]
    rw [Matrix.mul_sub, Matrix.mul_one, this, sub_zero]
  · have e : w ⬝ᵥ V *ᵥ z = 2 * (w ⬝ᵥ z) := by
      rw [hV, outer_mul, dotProduct_smul, smul_eq_mul]
      change c * (w ⬝ᵥ z) * len w = _
      linear_combination (w ⬝ᵥ z) * c1
    rw [sub_mulVec, one_mulVec, dotProduct_sub, e]; ring

end mirror

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {A J : Matrix κ κ ℝ} {L : Matrix η κ ℝ} {r : (κ → ℝ) × Row η κ → κ → ℝ}

theorem root_flat (hA : A.PosSemidef) (fA : Flat A) : root A *ᵥ 1 = 0 := by
  have := root_len hA 1
  rw [show A *ᵥ 1 = 0 from fA, dotProduct_zero] at this
  exact dotProduct_self_eq_zero.1 this

theorem const_split (w : κ → ℝ) : w = cent κ *ᵥ w + ((∑ i, w i) * (Fintype.card κ : ℝ)⁻¹) • (1 : κ → ℝ) := by
  funext i
  unfold cent
  rw [sub_mulVec, one_mulVec]
  change w i = (w i - ∑ j, (Fintype.card κ : ℝ)⁻¹ * w j) + _ * 1
  rw [← Finset.mul_sum]; ring

theorem Solves.fit (h : Solves ρ δ A L J r) : Fit ρ δ A r :=
  ⟨h.meas, h.psdA, (mulVec_cont _).measurable.comp measurable_fst, measurable_snd, h.meas.comp (MNL.seen_law ρ A).measurable, (MNL.seen_law ρ A).map_eq, h.two, fun v => le_of_eq (by
    have := mom_form h.two h.two v v
    rw [h.gram, smul_mulVec, dotProduct_smul, smul_eq_mul] at this
    rw [this]
    exact integral_congr_ae (Eventually.of_forall fun ω => sq _))⟩

/-- The moments of the displacement with the standard noise. -/
theorem Solves.standard (h : Solves ρ δ A L J r) (a w : κ → ℝ) : ∫ ω, (a ⬝ᵥ r (seen A ω)) * (w ⬝ᵥ ω.1) ∂(base κ ρ) = -(δ * (a ⬝ᵥ root A *ᵥ w)) := by
  have ne : Nonempty κ := ⟨(ρ.nonempty_of_neZero.some).2⟩
  have R2 := h.two
  have Z2 : MemLp (fun ω : (κ → ℝ) × Row η κ => ω.1) 2 (base κ ρ) := gv_two.comp_measurePreserving measurePreserving_fst
  have r1 := root_flat h.psdA h.flatA
  have z1 : ∫ ω, (a ⬝ᵥ r (seen A ω)) * ((1 : κ → ℝ) ⬝ᵥ ω.1) ∂(base κ ρ) = 0 := by
    obtain ⟨S, s1, s2, s3⟩ := reflect (one_ne_zero (α := κ → ℝ))
    refine odd_zero (g := Prod.map (fun z => S *ᵥ z) id) ((ortho_law s1).prod (MeasurePreserving.id ρ)) (prod_int (dot_memLp R2 a) (dot_memLp Z2 1)).1 fun ω => ?_
    have e : seen A (Prod.map (fun z => S *ᵥ z) id ω) = seen A ω := by
      unfold seen
      change (root A *ᵥ (S *ᵥ ω.1), ω.2) = _
      rw [mulVec_mulVec, s2 _ r1]
    rw [e]
    change _ * ((1 : κ → ℝ) ⬝ᵥ S *ᵥ ω.1) = _
    rw [s3]; ring
  obtain ⟨v, hv⟩ := solve (root_symm A) (a := cent κ *ᵥ w) fun x hx => by
    have a1 : A *ᵥ x = 0 := by rw [← root_sq h.psdA, ← mulVec_mulVec, hx, mulVec_zero]
    have a2 : A *ᵥ (cent κ *ᵥ x) = 0 := by
      have := const_split x
      rw [this, mulVec_add, mulVec_smul, show A *ᵥ 1 = 0 from h.flatA, smul_zero, add_zero] at a1
      exact a1
    rw [cent_dot, h.firmA.kernel (cent_out x) a2, dotProduct_zero]
  have e1 : ∫ ω, (a ⬝ᵥ r (seen A ω)) * ((cent κ *ᵥ w) ⬝ᵥ ω.1) ∂(base κ ρ) = -(δ * (a ⬝ᵥ root A *ᵥ w)) := by
    have := mom_form R2 (noise_L2 A) a v
    rw [h.noise, neg_mulVec, dotProduct_neg, smul_mulVec, dotProduct_smul, smul_eq_mul] at this
    have e2 : root A *ᵥ w = A *ᵥ v := by
      rw [const_split w, mulVec_add, mulVec_smul, r1, smul_zero, add_zero, ← hv, mulVec_mulVec, root_sq h.psdA]
    rw [e2, this, ← hv]
    simp only [root_dot]
  have k : ∀ ω : (κ → ℝ) × Row η κ, (a ⬝ᵥ r (seen A ω)) * (w ⬝ᵥ ω.1) =
      (a ⬝ᵥ r (seen A ω)) * ((cent κ *ᵥ w) ⬝ᵥ ω.1) + ((∑ i, w i) * (Fintype.card κ : ℝ)⁻¹) * ((a ⬝ᵥ r (seen A ω)) * ((1 : κ → ℝ) ⬝ᵥ ω.1)) := fun ω => by
    conv_lhs => rw [const_split w, add_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  simp only [k]
  rw [integral_add (prod_int (dot_memLp R2 a) (dot_memLp Z2 _)) ((prod_int (dot_memLp R2 a) (dot_memLp Z2 1)).const_mul _), integral_const_mul, z1, mul_zero, add_zero, e1]

/-- **Every solution of the equations is an optimal fit.** -/
theorem Solves.likely (hρ : MemLp (fun b : Row η κ => b.1) 2 ρ) (δ0 : 0 < δ) (h : Solves ρ δ A L J r) : Likely ρ δ A L r := by
  refine ⟨h.fit, h.flatA, h.flatL, fun A' L' r' _ _ f => ?_⟩
  have sJ : Jᵀ = J := by have := h.psdJ.isHermitian; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  obtain ⟨C, z, mz, ⟨K, hC, hz⟩, cross, -⟩ := couple δ0 h.fit f
  have mp1 : MeasurePreserving (fun ω : Twin κ κ (Row η κ) => (ω.1.1, ω.2)) (twin κ κ ρ) (base κ ρ) := fst_law
  have R1 : MemLp (fun ω : Twin κ κ (Row η κ) => r (seen A (ω.1.1, ω.2))) 2 (twin κ κ ρ) := h.two.comp_measurePreserving mp1
  have R2 : MemLp (fun ω : Twin κ κ (Row η κ) => r' (seen A' (z ω, ω.2))) 2 (twin κ κ ρ) := f.2.sq.comp_measurePreserving mz
  have N1 : MemLp (fun ω : Twin κ κ (Row η κ) => root A *ᵥ ω.1.1) 2 (twin κ κ ρ) := (noise_L2 A).comp_measurePreserving mp1
  have N2 : MemLp (fun ω : Twin κ κ (Row η κ) => root A' *ᵥ z ω) 2 (twin κ κ ρ) := (noise_L2 A').comp_measurePreserving mz
  have T2 : MemLp (fun ω : Twin κ κ (Row η κ) => ω.2.1) 2 (twin κ κ ρ) := (marks_L2 hρ).comp_measurePreserving mp1
  have pull : ∀ {t : Type} [Fintype t] {F : (κ → ℝ) × Row η κ → κ → ℝ} {H : (κ → ℝ) × Row η κ → t → ℝ}, MemLp F 2 (base κ ρ) → MemLp H 2 (base κ ρ) →
      mom (twin κ κ ρ) (fun ω => F (ω.1.1, ω.2)) (fun ω => H (ω.1.1, ω.2)) = mom (base κ ρ) F H := fun {t} _ {F H} hF hH => by
    ext i j
    have m := (prod_int (memLp_pi_iff.1 hF i) (memLp_pi_iff.1 hH j)).1
    rw [← mp1.map_eq] at m
    have := integral_map mp1.measurable.aemeasurable m
    rw [mp1.map_eq] at this
    exact this.symm
  have m1 : mom (twin κ κ ρ) (fun ω => r (seen A (ω.1.1, ω.2))) (fun ω => r (seen A (ω.1.1, ω.2))) = δ • A := (pull h.two h.two).trans h.gram
  have m2 : mom (twin κ κ ρ) (fun ω => r (seen A (ω.1.1, ω.2))) (fun ω => root A *ᵥ ω.1.1) = -(δ • A) := (pull h.two (noise_L2 A)).trans h.noise
  have m3 : mom (twin κ κ ρ) (fun ω => r (seen A (ω.1.1, ω.2))) (fun ω => ω.2.1) = 0 :=
    (pull h.two (marks_L2 hρ)).trans (by rw [← mom_trans, h.marks, transpose_zero])
  have m4 : mom (twin κ κ ρ) (fun ω => r (seen A (ω.1.1, ω.2))) (fun ω => r' (seen A' (z ω, ω.2))) = δ • C :=
    mom_ext R1 R2 fun u v => by rw [cross, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have m5 : mom (twin κ κ ρ) (fun ω => r (seen A (ω.1.1, ω.2))) (fun ω => root A' *ᵥ z ω) = -(δ • C) := by
    refine mom_ext R1 N2 fun u v => ?_
    have Z1 : MemLp (fun ω : Twin κ κ (Row η κ) => ω.1.1) 2 (twin κ κ ρ) := gv_two.comp_measurePreserving (measurePreserving_fst.comp measurePreserving_fst)
    have Z2 : MemLp (fun ω : Twin κ κ (Row η κ) => ω.1.2) 2 (twin κ κ ρ) := gv_two.comp_measurePreserving (measurePreserving_snd.comp measurePreserving_fst)
    obtain ⟨p, hp⟩ : ∃ p, p = K *ᵥ (root A' *ᵥ v) := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = root (1 - Kᵀ * K) *ᵥ (root A' *ᵥ v) := ⟨_, rfl⟩
    have e : ∀ ω : Twin κ κ (Row η κ), v ⬝ᵥ root A' *ᵥ z ω = p ⬝ᵥ ω.1.1 + q ⬝ᵥ ω.1.2 := fun ω => by
      rw [root_dot, hz]
      unfold turn
      rw [dotProduct_add, root_dot, ← hq, dotProduct_mulVec _ Kᵀ, vecMul_transpose, ← hp]
    have i1 := prod_int (dot_memLp R1 u) (dot_memLp Z1 p)
    have i2 := prod_int (dot_memLp R1 u) (dot_memLp Z2 q)
    simp only [e, mul_add]
    rw [integral_add i1 i2]
    have z2 : ∫ ω : Twin κ κ (Row η κ), (u ⬝ᵥ r (seen A (ω.1.1, ω.2))) * (q ⬝ᵥ ω.1.2) ∂(twin κ κ ρ) = 0 := by
      have on : (-(1 : Matrix κ κ ℝ)) * (-(1 : Matrix κ κ ℝ))ᵀ = 1 := by rw [transpose_neg, transpose_one, neg_mul_neg, Matrix.one_mul]
      refine odd_zero (g := Prod.map (Prod.map id fun z => (-(1 : Matrix κ κ ℝ)) *ᵥ z) id) (((MeasurePreserving.id _).prod (ortho_law on)).prod (MeasurePreserving.id ρ)) i2.1 fun ω => ?_
      change _ * (q ⬝ᵥ (-(1 : Matrix κ κ ℝ)) *ᵥ ω.1.2) = _
      rw [neg_mulVec, one_mulVec, dotProduct_neg, mul_neg]; rfl
    have z1 : ∫ ω : Twin κ κ (Row η κ), (u ⬝ᵥ r (seen A (ω.1.1, ω.2))) * (p ⬝ᵥ ω.1.1) ∂(twin κ κ ρ) = -(δ * (u ⬝ᵥ root A *ᵥ p)) := by
      rw [← h.standard u p]
      have m := (prod_int (dot_memLp h.two u) (dot_memLp ((gv_two (s := κ)).comp_measurePreserving (measurePreserving_fst (μ := gv κ) (ν := ρ))) p)).1
      change AEStronglyMeasurable _ (base κ ρ) at m
      rw [← mp1.map_eq] at m
      have := integral_map mp1.measurable.aemeasurable m
      rw [mp1.map_eq] at this
      exact this.symm
    rw [z1, z2, add_zero, hp, hC, neg_mulVec, dotProduct_neg, smul_mulVec, dotProduct_smul, smul_eq_mul]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  -- the gradient has no mean product with the difference of the scores
  have JR : MemLp (fun ω : Twin κ κ (Row η κ) => (-J) *ᵥ r (seen A (ω.1.1, ω.2))) 2 (twin κ κ ρ) := memLp_mulVec _ R1
  have kill : ∀ {H : Twin κ κ (Row η κ) → κ → ℝ}, MemLp H 2 (twin κ κ ρ) → mom (twin κ κ ρ) (fun ω => r (seen A (ω.1.1, ω.2))) H = 0 →
      ∫ ω, ((-J) *ᵥ r (seen A (ω.1.1, ω.2))) ⬝ᵥ H ω ∂(twin κ κ ρ) = 0 := fun {H} hH h0 => by
    rw [mom_trace JR hH, mom_left R1 hH, h0, Matrix.mul_zero, trace_zero]
  have S1 : MemLp (fun ω : Twin κ κ (Row η κ) => root A *ᵥ ω.1.1 + r (seen A (ω.1.1, ω.2))) 2 (twin κ κ ρ) := N1.add R1
  have S2 : MemLp (fun ω : Twin κ κ (Row η κ) => root A' *ᵥ z ω + r' (seen A' (z ω, ω.2))) 2 (twin κ κ ρ) := N2.add R2
  have k1 := kill S1 (by rw [mom_add R1 N1 R1, m1, m2, neg_add_cancel])
  have k2 := kill S2 (by rw [mom_add R1 N2 R2, m4, m5, neg_add_cancel])
  have k3 := kill (memLp_mulVec (L' - L)ᵀ T2) (by rw [mom_right R1 T2, m3, Matrix.zero_mul])
  have mb : Measurable fun ω : Twin κ κ (Row η κ) => ω.2 := measurable_snd
  have my1 : Measurable fun ω : Twin κ κ (Row η κ) => out A L r (ω.1.1, ω.2) := (h.fit.2.score_meas L).comp mp1.measurable
  have my2 : Measurable fun ω : Twin κ κ (Row η κ) => out A' L' r' (z ω, ω.2) := (f.2.score_meas L').comp mz.measurable
  have ty1 : MemLp (fun ω : Twin κ κ (Row η κ) => out A L r (ω.1.1, ω.2)) 2 (twin κ κ ρ) := (h.fit.2.score_two hρ L).comp_measurePreserving mp1
  have ty2 : MemLp (fun ω : Twin κ κ (Row η κ) => out A' L' r' (z ω, ω.2)) 2 (twin κ κ ρ) := (f.2.score_two hρ L').comp_measurePreserving mz
  have i1 := nll_toll.int mb my1 ty1
  have i2 := nll_toll.int mb my2 ty2
  have q1 : ∫ ω : Twin κ κ (Row η κ), nll ω.2.2 (out A L r (ω.1.1, ω.2)) ∂(twin κ κ ρ) = mean nll ρ A L r := by
    have mm := (nll_toll.int h.fit.2.mb (h.fit.2.score_meas L) (h.fit.2.score_two hρ L)).1
    unfold mean
    rw [← mp1.map_eq] at mm ⊢
    exact (integral_map mp1.measurable.aemeasurable mm).symm
  have q2 : ∫ ω : Twin κ κ (Row η κ), nll ω.2.2 (out A' L' r' (z ω, ω.2)) ∂(twin κ κ ρ) = mean nll ρ A' L' r' := by
    have mm := (nll_toll.int f.2.mb (f.2.score_meas L') (f.2.score_two hρ L')).1
    unfold mean
    rw [← mz.map_eq] at mm ⊢
    exact (integral_map mz.measurable.aemeasurable mm).symm
  have j1 := dot_int JR S1
  have j2 := dot_int JR S2
  have j3 := dot_int JR (memLp_mulVec (L' - L)ᵀ T2)
  have j4 : Integrable (fun ω : Twin κ κ (Row η κ) => ((-J) *ᵥ r (seen A (ω.1.1, ω.2))) ⬝ᵥ (root A' *ᵥ z ω + r' (seen A' (z ω, ω.2))) - ((-J) *ᵥ r (seen A (ω.1.1, ω.2))) ⬝ᵥ (root A *ᵥ ω.1.1 + r (seen A (ω.1.1, ω.2)))) (twin κ κ ρ) := j2.sub j1
  have j5 : Integrable (fun ω : Twin κ κ (Row η κ) => ((-J) *ᵥ r (seen A (ω.1.1, ω.2))) ⬝ᵥ (root A' *ᵥ z ω + r' (seen A' (z ω, ω.2))) - ((-J) *ᵥ r (seen A (ω.1.1, ω.2))) ⬝ᵥ (root A *ᵥ ω.1.1 + r (seen A (ω.1.1, ω.2))) +
      ((-J) *ᵥ r (seen A (ω.1.1, ω.2))) ⬝ᵥ ((L' - L)ᵀ *ᵥ ω.2.1)) (twin κ κ ρ) := j4.add j3
  have le := integral_mono_ae (i1.add j5) i2 ((mp1.quasiMeasurePreserving.ae h.prox).mono fun ω hω => by
    have g := prox_eq sJ h.flatJ hω
    have t := loss_tangent ω.2.2 (out A L r (ω.1.1, ω.2)) (out A' L' r' (z ω, ω.2))
    have g : grad ω.2.2 (out A L r (ω.1.1, ω.2)) = (-J) *ᵥ r (seen A (ω.1.1, ω.2)) := by rw [neg_mulVec]; exact eq_neg_of_add_eq_zero_left g
    rw [g] at t
    refine le_trans (le_of_eq ?_) t
    change loss (out A L r (ω.1.1, ω.2)) ω.2.2 + (((-J) *ᵥ r (seen A (ω.1.1, ω.2))) ⬝ᵥ (root A' *ᵥ z ω + r' (seen A' (z ω, ω.2))) - ((-J) *ᵥ r (seen A (ω.1.1, ω.2))) ⬝ᵥ (root A *ᵥ ω.1.1 + r (seen A (ω.1.1, ω.2))) +
      ((-J) *ᵥ r (seen A (ω.1.1, ω.2))) ⬝ᵥ ((L' - L)ᵀ *ᵥ ω.2.1)) = _
    rw [← dotProduct_sub, ← dotProduct_add]
    congr 2
    unfold out
    rw [transpose_sub, sub_mulVec]
    abel)
  have s1 := integral_add i1 j5
  have s2 := integral_add j4 j3
  have s3 := integral_sub j2 j1
  simp only [Pi.add_apply] at le
  rw [s1, s2, s3, k1, k2, k3, q1, q2, sub_zero, add_zero, add_zero] at le
  exact le

/-- **The solution is unique.** -/
theorem Solves.unique (hρ : Model ρ o) (δ0 : 0 < δ) (δ1 : δ < 1) (h : Solves ρ δ A L J r) {A' J' : Matrix κ κ ℝ} {L' : Matrix η κ ℝ} {r' : (κ → ℝ) × Row η κ → κ → ℝ} (h' : Solves ρ δ A' L' J' r') :
    A' = A ∧ L' = L ∧ J' = J ∧ ∀ᵐ ω ∂(base κ ρ), r' (seen A ω) = r (seen A ω) := by
  have l := h.likely hρ.two δ0
  have l' := h'.likely hρ.two δ0
  obtain ⟨e1, e2, e3, -⟩ := l.unique hρ δ0 δ1 l'.fit.2 l'.flatA l'.flatL (l'.least _ _ _ l.flatA l.flatL l.fit)
  subst e1 e2
  refine ⟨rfl, rfl, ?_, e3⟩
  have sJ : Jᵀ = J := by have := h.psdJ.isHermitian; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have sJ' : J'ᵀ = J' := by have := h'.psdJ.isHermitian; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have key : ∀ v : κ → ℝ, J' *ᵥ v = J *ᵥ v := fun v => by
    have z := l.displaced hρ δ0 (v := J' *ᵥ v - J *ᵥ v) (by
      rw [dotProduct_sub, sym_dot sJ', sym_dot sJ, show J' *ᵥ 1 = 0 from h'.flatJ, show J *ᵥ 1 = 0 from h.flatJ, sub_self]) (by
      filter_upwards [e3, h.prox, h'.prox] with ω a1 a2 a3
      have a1 : r' (seen A' ω) = r (seen A' ω) := a1
      rw [a1] at a3
      have b1 := prox_eq sJ h.flatJ a2
      have b2 := prox_eq sJ' h'.flatJ a3
      have b3 : J' *ᵥ r (seen A' ω) = J *ᵥ r (seen A' ω) := add_left_cancel (b2.trans b1.symm)
      rw [sub_dotProduct, dotProduct_comm, sym_dot sJ', b3, dotProduct_comm (J *ᵥ v), sym_dot sJ _ v, sub_self])
    exact sub_eq_zero.1 z
  ext i j
  have := congrFun (key (Pi.single j 1)) i
  rwa [mulVec_single_one, mulVec_single_one] at this

/-- Adding scores that keep the label largest lowers the loss, strictly unless they are constant. -/
theorem loss_drop {l : κ} {y w : κ → ℝ} (h : Keeps (even κ 0) l w) : loss (y + w) l ≤ loss y l ∧ ((1 : κ → ℝ) ⬝ᵥ w = 0 → loss (y + w) l = loss y l → w = 0) := by
  have g : ∀ i, w i - w l ≤ 0 := fun i => by
    by_cases hi : i = l
    · rw [hi, sub_self]
    · have := h i hi; unfold even at this; linarith
  have e := log_shift l y (y + w)
  have e2 : loss (y + w) l - loss y l = Real.log (∑ i, soft y i * Real.exp (w i - w l)) := by
    rw [e]
    have p : 0 < ∑ i, soft y i * Real.exp (w i) := Finset.sum_pos (fun i _ => mul_pos (soft_pos _ _) (Real.exp_pos _)) ⟨l, Finset.mem_univ l⟩
    have : ∑ i, soft y i * Real.exp (w i - w l) = (∑ i, soft y i * Real.exp (w i)) * Real.exp (-w l) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [sub_eq_add_neg, Real.exp_add]; ring
    rw [this, Real.log_mul p.ne' (Real.exp_pos _).ne', Real.log_exp]
    simp only [Pi.add_apply, add_sub_cancel_left]
    ring
  have p : 0 < ∑ i, soft y i * Real.exp (w i - w l) := Finset.sum_pos (fun i _ => mul_pos (soft_pos _ _) (Real.exp_pos _)) ⟨l, Finset.mem_univ l⟩
  have t : ∀ i, soft y i * Real.exp (w i - w l) ≤ soft y i := fun i =>
    (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (g i)) (soft_pos y i).le).trans (le_of_eq (mul_one _))
  have le : ∑ i, soft y i * Real.exp (w i - w l) ≤ 1 := (Finset.sum_le_sum fun i _ => t i).trans (le_of_eq (soft_sum y l))
  refine ⟨by have := Real.log_nonpos p.le le; linarith, fun h1 h2 => ?_⟩
  rw [h2, sub_self] at e2
  have one : ∑ i, soft y i * Real.exp (w i - w l) = 1 := by
    rcases Real.log_eq_zero.1 e2.symm with a | a | a
    · exact absurd a p.ne'
    · exact a
    · linarith
  have z := (Finset.sum_eq_sum_iff_of_le fun i _ => t i).1 (one.trans (soft_sum y l).symm)
  have c : ∀ i, w i = 0 - (0 - w l) := fun i => by
    have k := z i (Finset.mem_univ i)
    have k2 : Real.exp (w i - w l) = 1 := mul_left_cancel₀ (soft_pos y i).ne' (by rw [k, mul_one])
    have := (Real.exp_eq_one_iff _).1 k2
    linarith
  exact gaps_eq h1 (by simp) (l := l) (y' := 0) fun i => by rw [c i]; simp

/-- The first split has a weak witness. -/
theorem weak_at (hρ : Model ρ o) (hκ : 2 ≤ Fintype.card κ) : ∃ A L, Weak ρ (weakThr ρ) A L := by
  have ne : {δ | 0 < δ ∧ ∃ A L, Weak ρ δ A L}.Nonempty := by
    obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.1 (by omega : 1 < Fintype.card κ)
    obtain ⟨δ, d0, A, L, w, -⟩ := pair_nonempty hρ hij
    exact ⟨δ, d0, A, L, w⟩
  obtain ⟨d, -, d2, d3⟩ := exists_seq_tendsto_sInf ne weak_bdd
  choose d0 An Ln w using d3
  obtain ⟨φ, A, L, hφ, lA, lL⟩ := params_compact (fun n => (w n).pass.psd) fun n => (w n).unit.le
  have hd : Tendsto (fun n => d (φ n)) atTop (𝓝 (weakThr ρ)) := d2.comp hφ.tendsto_atTop
  have m : (A, L) ∈ sphere η κ := sphere_closed.mem_of_tendsto (lA.prodMk_nhds lL) (Eventually.of_forall fun n => ⟨⟨(w (φ n)).flatA, (w (φ n)).flatL⟩, (w (φ n)).unit⟩)
  exact ⟨A, L, m.1.1, m.1.2, Passes.limit hρ.two (fun n => (w (φ n)).pass) lA lL hd fun i j => tendsto_const_nhds, m.2⟩

/-- **At and above the first split every fit can be improved.** -/
theorem improve (hρ : Model ρ o) (hκ : 2 ≤ Fintype.card κ) (h : weakThr ρ ≤ δ) (f : Fit ρ δ A r) (L : Matrix η κ ℝ) :
    ∃ A' L' r', Fit ρ δ A' r' ∧ mean nll ρ A' L' r' < mean nll ρ A L r := by
  have t0 := weakThr_pos hρ hκ
  have δ0 := t0.trans_le h
  have t1 : weakThr ρ < 1 := by
    obtain ⟨a, i, j, hij, b⟩ := weakThr_min hρ hκ
    have := (allThr_max hρ hκ).1 i j hij
    have := allThr_half hρ hκ
    linarith
  obtain ⟨Aw, Lw, w⟩ := weak_at hρ hκ
  obtain ⟨rw', w1, w2⟩ := w.pass
  have w3 : Fit ρ δ Aw rw' := ⟨w1.1, w1.2.psd, w1.2.mN, w1.2.mb, w1.2.mR, w1.2.law, w1.2.sq, fun v => (w1.2.budget v).trans (mul_le_mul_of_nonneg_right h (quad_nonneg w1.2.psd v))⟩
  obtain ⟨C, z, mz, -, -, hc⟩ := couple δ0 f w3
  have g := hc κ 1 1
  have mp1 : MeasurePreserving (fun ω : Twin κ κ (Row η κ) => (ω.1.1, ω.2)) (twin κ κ ρ) (base κ ρ) := fst_law
  obtain ⟨r', h1, h2, -⟩ := nll_toll.standard hρ.two g (L + Lw)
  refine ⟨_, _, r', h1, lt_of_le_of_lt h2 ?_⟩
  have mb : Measurable fun ω : Twin κ κ (Row η κ) => ω.2 := measurable_snd
  have my1 : Measurable fun ω : Twin κ κ (Row η κ) => out A L r (ω.1.1, ω.2) := (f.2.score_meas L).comp mp1.measurable
  have ty1 : MemLp (fun ω : Twin κ κ (Row η κ) => out A L r (ω.1.1, ω.2)) 2 (twin κ κ ρ) := (f.2.score_two hρ.two L).comp_measurePreserving mp1
  have i1 := nll_toll.int mb my1 ty1
  have i2 := nll_toll.int g.mb (g.score_meas (L + Lw)) (g.score_two hρ.two (L + Lw))
  have q1 : ∫ ω : Twin κ κ (Row η κ), nll ω.2.2 (out A L r (ω.1.1, ω.2)) ∂(twin κ κ ρ) = mean nll ρ A L r := by
    have mm := (nll_toll.int f.2.mb (f.2.score_meas L) (f.2.score_two hρ.two L)).1
    unfold mean
    rw [← mp1.map_eq] at mm ⊢
    exact (integral_map mp1.measurable.aemeasurable mm).symm
  rw [← q1]
  have e : ∀ ω : Twin κ κ (Row η κ), (1 : Matrix κ κ ℝ) *ᵥ (root A *ᵥ ω.1.1) + (1 : Matrix κ κ ℝ) *ᵥ (root Aw *ᵥ z ω) + (L + Lw)ᵀ *ᵥ ω.2.1 +
      ((1 : Matrix κ κ ℝ) *ᵥ r (seen A (ω.1.1, ω.2)) + (1 : Matrix κ κ ℝ) *ᵥ rw' (seen Aw (z ω, ω.2))) = out A L r (ω.1.1, ω.2) + out Aw Lw rw' (z ω, ω.2) := fun ω => by
    unfold out
    simp only [one_mulVec, transpose_add, add_mulVec]
    abel
  simp only [e] at i2 ⊢
  have dr : ∀ᵐ ω ∂(twin κ κ ρ), Keeps (even κ 0) ω.2.2 (out Aw Lw rw' (z ω, ω.2)) := mz.quasiMeasurePreserving.ae w2
  refine lt_of_le_of_ne (integral_mono_ae i2 i1 (dr.mono fun ω hω => (loss_drop hω).1)) fun eq => ?_
  have ae := (integral_eq_iff_of_ae_le i2 i1 (dr.mono fun ω hω => (loss_drop hω).1)).1 eq
  have fl : ∀ᵐ ω ∂(twin κ κ ρ), (1 : κ → ℝ) ⬝ᵥ out Aw Lw rw' (z ω, ω.2) = 0 := mz.quasiMeasurePreserving.ae (w1.2.flatY w.flatA w.flatL)
  have z1 : ∀ᵐ ω ∂(twin κ κ ρ), out Aw Lw rw' (z ω, ω.2) = 0 := by
    filter_upwards [ae, dr, fl] with ω a1 a2 a3
    exact (loss_drop a2).2 a3 a1
  have z2 : ∀ᵐ ω ∂(base κ ρ), out Aw Lw rw' ω = 0 := by
    rw [← mz.map_eq]
    exact (ae_map_iff mz.measurable.aemeasurable (measurableSet_eq_fun (w1.2.score_meas Lw) measurable_const)).2 z1
  obtain ⟨a1, a2⟩ := w1.2.still_zero hρ t1 z2
  have u := w.unit
  rw [a1, a2, trace_zero] at u
  simp [sqn] at u

/-- **No solution at or above the first split.** -/
theorem Solves.below (hρ : Model ρ o) (hκ : 2 ≤ Fintype.card κ) (δ0 : 0 < δ) (h : Solves ρ δ A L J r) : δ < weakThr ρ := by
  by_contra hc
  obtain ⟨A', L', r', f, lt⟩ := improve hρ hκ (not_lt.1 hc) h.fit L
  exact absurd ((h.likely hρ.two δ0).all hρ.two f.2 (L' := L')) (not_le.2 lt)

/-- **Existence and uniqueness for the equations.** They have a solution exactly below the first split, and only one. -/
theorem solves_iff (hρ : Model ρ o) (hκ : 2 ≤ Fintype.card κ) (δ0 : 0 < δ) : (∃ A L J r, Solves ρ δ A L J r) ↔ δ < weakThr ρ := by
  refine ⟨fun ⟨A, L, J, r, h⟩ => h.below hρ hκ δ0, fun h => ?_⟩
  obtain ⟨A, L, r, l⟩ := likely_exists hρ δ0 h
  have t1 : weakThr ρ < 1 := by
    obtain ⟨a, i, j, hij, b⟩ := weakThr_min hρ hκ
    have := (allThr_max hρ hκ).1 i j hij
    have := allThr_half hρ hκ
    linarith
  obtain ⟨J, s⟩ := l.solves hρ δ0 (h.trans t1)
  exact ⟨A, L, J, r, s⟩

end MNL
