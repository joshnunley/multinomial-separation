import Equate

/-! **The system of equations** of the limiting likelihood fit, and its solution by the optimal fit. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {A J : Matrix κ κ ℝ} {L : Matrix η κ ℝ} {r : (κ → ℝ) × Row η κ → κ → ℝ}

theorem outer_mul {s t : Type} [Fintype t] (a : ℝ) (u : s → ℝ) (v x : t → ℝ) : (a • vecMulVec u v) *ᵥ x = (a * (v ⬝ᵥ x)) • u := by
  funext i
  change ∑ j, a * (u i * v j) * x j = a * (∑ j, v j * x j) * u i
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The displaced loss with a quadratic price. -/
def priced (J : Matrix κ κ ℝ) (l : κ) (y x : κ → ℝ) : ℝ := loss (y + x) l + (x ⬝ᵥ J *ᵥ x) / 2

/-- `x` is the unique minimizer of the priced loss among the vectors with sum zero. -/
def Prox (J : Matrix κ κ ℝ) (l : κ) (y x : κ → ℝ) : Prop :=
  (1 : κ → ℝ) ⬝ᵥ x = 0 ∧ ∀ x' : κ → ℝ, (1 : κ → ℝ) ⬝ᵥ x' = 0 → x' ≠ x → priced J l y x < priced J l y x'

theorem sym_dot {J : Matrix κ κ ℝ} (s : Jᵀ = J) (u v : κ → ℝ) : u ⬝ᵥ J *ᵥ v = v ⬝ᵥ J *ᵥ u := by
  rw [dotProduct_mulVec, ← mulVec_transpose, s, dotProduct_comm]

/-- The minimizer is described by its first order condition. -/
theorem prox_of (s : Jᵀ = J) (f : Firm J) {l : κ} {y x : κ → ℝ} (h1 : (1 : κ → ℝ) ⬝ᵥ x = 0) (h : grad l (y + x) + J *ᵥ x = 0) : Prox J l y x := by
  refine ⟨h1, fun x' h2 ne => ?_⟩
  have t := loss_tangent l (y + x) (y + x')
  have e : y + x' - (y + x) = x' - x := by abel
  rw [e, eq_neg_of_add_eq_zero_left h, neg_dotProduct, dotProduct_comm] at t
  have p := f (x' - x) (by rw [dotProduct_sub, h1, h2, sub_zero]) (sub_ne_zero.2 ne)
  simp only [sub_dotProduct, dotProduct_sub, mulVec_sub] at t p
  rw [sym_dot s x x'] at p
  unfold priced
  linarith

theorem prox_eq (s : Jᵀ = J) (hJ : Flat J) {l : κ} {y x : κ → ℝ} (h : Prox J l y x) : grad l (y + x) + J *ᵥ x = 0 := by
  have ne : Nonempty κ := ⟨l⟩
  have key : ∀ d : κ → ℝ, (1 : κ → ℝ) ⬝ᵥ d = 0 → 0 ≤ (grad l (y + x) + J *ᵥ x) ⬝ᵥ d := fun d hd => by
    have st : ∀ t : ℝ, 0 < t → 0 ≤ grad l (y + x + t • d) ⬝ᵥ d + (J *ᵥ x) ⬝ᵥ d + t * (d ⬝ᵥ J *ᵥ d) / 2 := fun t t0 => by
      by_cases d0 : d = 0
      · rw [d0]; simp
      have a := (h.2 (x + t • d) (by rw [dotProduct_add, h.1, dotProduct_smul, hd, smul_zero, add_zero]) (fun e => (smul_ne_zero t0.ne' d0) (by simpa using e))).le
      have b := loss_tangent l (y + x + t • d) (y + x)
      rw [sub_add_cancel_left, dotProduct_neg, dotProduct_smul, smul_eq_mul] at b
      unfold priced at a
      rw [← add_assoc] at a
      simp only [add_dotProduct, dotProduct_add, mulVec_add, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at a
      rw [sym_dot s x d, dotProduct_comm d (J *ᵥ x)] at a
      have k : 0 ≤ t * (grad l (y + x + t • d) ⬝ᵥ d + (J *ᵥ x) ⬝ᵥ d + t * (d ⬝ᵥ J *ᵥ d) / 2) := by linarith
      exact nonneg_of_mul_nonneg_right k t0
    have c : Continuous fun t : ℝ => grad l (y + x + t • d) ⬝ᵥ d + (J *ᵥ x) ⬝ᵥ d + t * (d ⬝ᵥ J *ᵥ d) / 2 := by
      have c1 : Continuous fun t : ℝ => grad l (y + x + t • d) := (grad_cont _).comp (by fun_prop)
      have c2 : Continuous fun t : ℝ => grad l (y + x + t • d) ⬝ᵥ d := by
        unfold dotProduct
        exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp c1).mul continuous_const
      fun_prop
    have lim := (c.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have := ge_of_tendsto lim (Eventually.of_forall fun n => st _ (by positivity))
    simpa [add_dotProduct] using this
  obtain ⟨w, hw⟩ : ∃ w, w = grad l (y + x) + J *ᵥ x := ⟨_, rfl⟩
  have w1 : (1 : κ → ℝ) ⬝ᵥ w = 0 := by
    rw [hw, dotProduct_add, grad_out, dotProduct_mulVec, ← mulVec_transpose, s, show J *ᵥ 1 = 0 from hJ, zero_dotProduct, add_zero]
  have := key (-w) (by rw [dotProduct_neg, w1, neg_zero])
  rw [← hw, dotProduct_neg] at this
  rw [← hw]
  exact dotProduct_self_eq_zero.1 (le_antisymm (by linarith) (len_nonneg w))

/-- **The equations of the limit.** The noise `N` has covariance `A` and is independent of the marks `T` and the label.
The displacement `R` is the unique minimizer of the loss at `N + LᵀT + x` with the quadratic price `J`, and its
moments with itself, the noise and the marks are `δ A`, `-δ A` and `0`. -/
structure Solves (ρ : Measure (Row η κ)) (δ : ℝ) (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) (J : Matrix κ κ ℝ) (r : (κ → ℝ) × Row η κ → κ → ℝ) : Prop where
  psdA : A.PosSemidef
  flatA : Flat A
  firmA : Firm A
  flatL : Flat L
  psdJ : J.PosSemidef
  flatJ : Flat J
  firmJ : Firm J
  meas : Measurable r
  two : MemLp (fun ω => r (seen A ω)) 2 (base κ ρ)
  prox : ∀ᵐ ω ∂(base κ ρ), Prox J ω.2.2 (root A *ᵥ ω.1 + Lᵀ *ᵥ ω.2.1) (r (seen A ω))
  gram : mom (base κ ρ) (fun ω => r (seen A ω)) (fun ω => r (seen A ω)) = δ • A
  noise : mom (base κ ρ) (fun ω => r (seen A ω)) (fun ω => root A *ᵥ ω.1) = -(δ • A)
  marks : mom (base κ ρ) (fun ω => ω.2.1) (fun ω => r (seen A ω)) = 0

theorem noise_L2 (A : Matrix κ κ ℝ) : MemLp (fun ω : (κ → ℝ) × Row η κ => root A *ᵥ ω.1) 2 (base κ ρ) :=
  memLp_mulVec _ (gv_two.comp_measurePreserving measurePreserving_fst)

theorem marks_L2 (hρ : MemLp (fun b : Row η κ => b.1) 2 ρ) : MemLp (fun ω : (κ → ℝ) × Row η κ => ω.2.1) 2 (base κ ρ) :=
  hρ.comp_measurePreserving measurePreserving_snd

/-- Trace against a form that is firm on contrasts: a flat vector killed by the form vanishes. -/
theorem Firm.cols {t : Type} {M : Matrix κ t ℝ} (f : Firm J) (h1 : ∀ j, (1 : κ → ℝ) ⬝ᵥ (fun i => M i j) = 0) (h2 : J * M = 0) : M = 0 := by
  ext i j
  have := f.kernel (h1 j) (funext fun k => congrFun (congrFun h2 k) j)
  exact congrFun this i

/-- **The optimal fit solves the equations.** -/
theorem Likely.solves (hρ : Model ρ o) (δ0 : 0 < δ) (δ1 : δ < 1) (h : Likely ρ δ A L r) : ∃ J, Solves ρ δ A L J r := by
  have ne : Nonempty κ := ⟨(ρ.nonempty_of_neZero.some).2⟩
  have G2 := h.fit.tilt_two L
  have R2 : MemLp (fun ω => r (seen A ω)) 2 (base κ ρ) := h.fit.2.sq
  have mR : Measurable fun ω => r (seen A ω) := h.fit.2.mR
  have N2 : MemLp (fun ω : (κ → ℝ) × Row η κ => root A *ᵥ ω.1) 2 (base κ ρ) := noise_L2 A
  have T2 := marks_L2 hρ.two
  have fR := h.fit.2.flatR h.flatA
  have hb : MeasurePreserving (fun ω : (κ → ℝ) × Row η κ => ω.2) (base κ ρ) ρ := measurePreserving_snd
  obtain ⟨B, hB⟩ := h.linear hρ.two δ0
  obtain ⟨J, hJ⟩ : ∃ J, J = -(cent κ * B * cent κ) := ⟨_, rfl⟩
  have fJ : Flat J := by unfold Flat; rw [hJ, neg_mulVec, ← mulVec_mulVec, show cent κ *ᵥ 1 = 0 from cent_flat, mulVec_zero, neg_zero]
  have fJ' : Flat Jᵀ := by
    unfold Flat
    rw [hJ, transpose_neg, transpose_mul, transpose_mul, cent_symm, neg_mulVec, ← Matrix.mul_assoc, ← mulVec_mulVec, show cent κ *ᵥ 1 = 0 from cent_flat, mulVec_zero, neg_zero]
  have key : ∀ᵐ ω ∂(base κ ρ), tilt A L r ω = -(J *ᵥ r (seen A ω)) := by
    filter_upwards [hB, fR] with ω a1 a2
    rw [hJ, neg_mulVec, neg_neg, ← mulVec_mulVec, cent_still a2, ← mulVec_mulVec, ← a1]
    exact (cent_still (grad_out _ _)).symm
  obtain ⟨M, hM⟩ : ∃ M, M = mom (base κ ρ) (fun ω => r (seen A ω)) (fun ω => r (seen A ω)) := ⟨_, rfl⟩
  have sM : Mᵀ = M := by rw [hM, mom_trans]
  have fM : ∀ w : κ → ℝ, M *ᵥ w = 0 → cent κ *ᵥ w = 0 := fun w hw => by
    rw [hM] at hw
    refine h.displaced hρ δ0 (cent_out _) ?_
    filter_upwards [mom_zero R2 hw, fR] with ω a1 a2
    rwa [cent_dot, cent_still a2]
  -- the sign of the pairing with directions
  have pair : ∀ S : Matrix κ κ ℝ, Flat S → (∀ v, v ⬝ᵥ S *ᵥ v ≤ 0) → (J * Sᵀ).trace ≤ 0 := fun S fS hS => by
    have col : ∀ i, ∃ c : κ → ℝ, M *ᵥ c = S i := fun i => solve sM fun w hw => by
      have e : S *ᵥ w = 0 := by
        have k : w = cent κ *ᵥ w + ((∑ i, w i) * (Fintype.card κ : ℝ)⁻¹) • (1 : κ → ℝ) := by
          funext i
          unfold cent
          rw [sub_mulVec, one_mulVec]
          change w i = (w i - ∑ j, (Fintype.card κ : ℝ)⁻¹ * w j) + _ * 1
          rw [← Finset.mul_sum]; ring
        rw [k, fM w hw, zero_add, mulVec_smul, show S *ᵥ 1 = 0 from fS, smul_zero]
      exact congrFun e i
    choose T hT using col
    have eT : Matrix.of T * M = S := by
      ext i j
      have := congrFun (hT i) j
      rw [← sM, mulVec_transpose] at this
      exact this
    have Z2 : MemLp (fun ω => Matrix.of T *ᵥ r (seen A ω)) 2 (base κ ρ) := memLp_mulVec _ R2
    have eS : mom (base κ ρ) (fun ω => Matrix.of T *ᵥ r (seen A ω)) (fun ω => r (seen A ω)) = S := by rw [mom_left R2 R2, ← hM, eT]
    have v := h.vary hρ.two δ0 ((mulVec_cont _).measurable.comp mR) Z2 fun v => by
      refine le_trans (le_of_eq ?_) (hS v)
      rw [← eS, mom_form Z2 R2]
      exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
    have JR : MemLp (fun ω => (-J) *ᵥ r (seen A ω)) 2 (base κ ρ) := memLp_mulVec _ R2
    have e : ∫ ω, grad ω.2.2 (out A L r ω) ⬝ᵥ (Matrix.of T *ᵥ r (seen A ω)) ∂(base κ ρ) = -(J * Sᵀ).trace := by
      rw [integral_congr_ae (g := fun ω => ((-J) *ᵥ r (seen A ω)) ⬝ᵥ (Matrix.of T *ᵥ r (seen A ω))) (key.mono fun ω hω => by
        have hω : grad ω.2.2 (out A L r ω) = _ := hω
        simp only [hω, neg_mulVec])]
      rw [mom_trace JR Z2, mom_left R2 Z2, ← mom_trans, eS, Matrix.neg_mul, trace_neg]
    change 0 ≤ ∫ ω, grad ω.2.2 (out A L r ω) ⬝ᵥ (Matrix.of T *ᵥ r (seen A ω)) ∂(base κ ρ) at v
    rw [e] at v
    linarith
  have sJ : Jᵀ = J := by
    have a := pair (J - Jᵀ) (by unfold Flat at *; rw [sub_mulVec, fJ, fJ', sub_zero]) fun v => le_of_eq (by
      rw [sub_mulVec, dotProduct_sub, mulVec_transpose, dotProduct_comm v (v ᵥ* J), ← dotProduct_mulVec, sub_self])
    have e : (J * (J - Jᵀ)ᵀ).trace = sqn (J - Jᵀ) / 2 := by
      have t1 : (Jᵀ * J).trace = (J * Jᵀ).trace := trace_mul_comm _ _
      have t2 : (Jᵀ * Jᵀ).trace = (J * J).trace := by rw [← transpose_mul, trace_transpose]
      rw [sqn_trace]
      simp only [transpose_sub, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, trace_sub, t1, t2]
      ring
    rw [e] at a
    have z : sqn (J - Jᵀ) = 0 := le_antisymm (by linarith) (sqn_nonneg _)
    exact (sub_eq_zero.1 (sqn_zero z)).symm
  have pJ : ∀ u : κ → ℝ, 0 ≤ u ⬝ᵥ J *ᵥ u := fun u => by
    have a := pair (-(vecMulVec (cent κ *ᵥ u) (cent κ *ᵥ u))) (by
      unfold Flat; rw [neg_mulVec, vecMulVec_mulVec, dotProduct_comm, cent_out]; simp) fun v => by
      rw [neg_mulVec, vecMulVec_mulVec, dotProduct_neg]
      have : v ⬝ᵥ MulOpposite.op ((cent κ *ᵥ u) ⬝ᵥ v) • (cent κ *ᵥ u) = ((cent κ *ᵥ u) ⬝ᵥ v) ^ 2 := by
        rw [dotProduct_smul, dotProduct_comm v, sq]; rfl
      rw [this]
      linarith [sq_nonneg ((cent κ *ᵥ u) ⬝ᵥ v)]
    rw [transpose_neg, transpose_vecMulVec, Matrix.mul_neg, trace_neg, mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at a
    have e : (cent κ *ᵥ u) ⬝ᵥ J *ᵥ (cent κ *ᵥ u) = u ⬝ᵥ J *ᵥ u := by
      have k : cent κ * J * cent κ = J := by
        rw [hJ]
        simp only [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, cent_sq]
        rw [Matrix.mul_assoc (cent κ * B), cent_sq]
      conv_rhs => rw [← k]
      rw [cent_dot, ← mulVec_mulVec, ← mulVec_mulVec]
    rw [e] at a
    linarith
  have psJ : J.PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, sJ]) fun x => by simpa using pJ x
  have iJ : Firm J := fun v h1 h2 => by
    refine lt_of_le_of_ne (pJ v) fun h0 => h2 ?_
    have z : J *ᵥ v = 0 := by
      have := (psJ.dotProduct_mulVec_zero_iff v).1 (by simpa using h0.symm)
      exact this
    refine grad_spans hρ hb (out A L r) h1 (key.mono fun ω hω => ?_)
    have hω : grad ω.2.2 (out A L r ω) = _ := hω
    rw [hω, dotProduct_neg, sym_dot sJ, z, dotProduct_zero, neg_zero]
  have flatcol : ∀ {t : Type} [Fintype t] {H : (κ → ℝ) × Row η κ → t → ℝ}, MemLp H 2 (base κ ρ) → ∀ j, (1 : κ → ℝ) ⬝ᵥ (fun i => mom (base κ ρ) (fun ω => r (seen A ω)) H i j) = 0 := fun {t} _ {H} hH j => by
    classical
    have := mom_form R2 hH 1 (Pi.single j 1)
    rw [mulVec_single_one] at this
    refine this.trans (integral_eq_zero_of_ae (fR.mono fun ω hω => ?_))
    change _ * _ = (0 : ℝ)
    rw [hω, zero_mul]
  have GR : ∀ {t : Type} [Fintype t] {H : (κ → ℝ) × Row η κ → t → ℝ}, MemLp H 2 (base κ ρ) → mom (base κ ρ) (tilt A L r) H = -(J * mom (base κ ρ) (fun ω => r (seen A ω)) H) := fun {t} _ {H} hH => by
    rw [mom_congr (F' := fun ω => (-J) *ᵥ r (seen A ω)) (key.mono fun ω hω => by rw [hω, neg_mulVec]), mom_left R2 hH, Matrix.neg_mul]
  -- the marks
  have m1 : mom (base κ ρ) (fun ω => r (seen A ω)) (fun ω => ω.2.1) = 0 := by
    refine iJ.cols (flatcol T2) ?_
    rw [← neg_eq_zero, ← GR T2]
    refine mom_ext G2 T2 fun u v => ?_
    rw [zero_mulVec, dotProduct_zero]
    have e : ∀ a : ℝ, ∀ ω : (κ → ℝ) × Row η κ, grad ω.2.2 (out A L r ω) ⬝ᵥ ((a • vecMulVec v u)ᵀ *ᵥ ω.2.1) = a * ((u ⬝ᵥ tilt A L r ω) * (v ⬝ᵥ ω.2.1)) := fun a ω => by
      have : (a • vecMulVec v u)ᵀ *ᵥ ω.2.1 = (a * (v ⬝ᵥ ω.2.1)) • u := by
        rw [transpose_smul, transpose_vecMulVec, outer_mul]
      rw [this, dotProduct_smul, smul_eq_mul, dotProduct_comm _ u]; unfold tilt; ring
    have s : ∀ a : ℝ, 0 ≤ a * ∫ ω, (u ⬝ᵥ tilt A L r ω) * (v ⬝ᵥ ω.2.1) ∂(base κ ρ) := fun a => by
      have := h.vary_marks hρ.two (a • vecMulVec v u)
      simp only [e] at this
      rwa [integral_const_mul] at this
    have a1 := s 1; have a2 := s (-1); linarith
  -- the budget is met with equality
  have g1 : M = δ • A := by
    rw [hM]
    have sat := (h.unique hρ δ0 δ1 h.fit.2 h.flatA h.flatL h.value).2.2.2
    have sA : Aᵀ = A := by have := h.fit.2.psd.isHermitian; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    refine mom_ext R2 R2 fun u v => ?_
    have a1 := sat (u + v); have a2 := sat u; have a3 := sat v
    have i1 := (dot_memLp R2 u).integrable_sq
    have i2 := (dot_memLp R2 v).integrable_sq
    have i3 := (prod_int (dot_memLp R2 u) (dot_memLp R2 v)).const_mul 2
    have i12 : Integrable (fun ω => (u ⬝ᵥ r (seen A ω)) ^ 2 + 2 * ((u ⬝ᵥ r (seen A ω)) * (v ⬝ᵥ r (seen A ω)))) (base κ ρ) := i1.add i3
    have e : ∀ ω, ((u + v) ⬝ᵥ r (seen A ω)) ^ 2 = (u ⬝ᵥ r (seen A ω)) ^ 2 + 2 * ((u ⬝ᵥ r (seen A ω)) * (v ⬝ᵥ r (seen A ω))) + (v ⬝ᵥ r (seen A ω)) ^ 2 := fun ω => by rw [add_dotProduct]; ring
    simp only [e] at a1
    rw [integral_add i12 i2, integral_add i1 i3, integral_const_mul, a2, a3] at a1
    simp only [add_dotProduct, mulVec_add, dotProduct_add] at a1
    rw [sym_dot sA v u] at a1
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    linarith
  -- the noise
  have n1 : mom (base κ ρ) (fun ω => r (seen A ω)) (fun ω => root A *ᵥ ω.1 + r (seen A ω)) = 0 := by
    have H2 : MemLp (fun ω => root A *ᵥ ω.1 + r (seen A ω)) 2 (base κ ρ) := N2.add R2
    refine iJ.cols (flatcol H2) ?_
    rw [← neg_eq_zero, ← GR H2]
    refine mom_ext G2 H2 fun u v => ?_
    rw [zero_mulVec, dotProduct_zero]
    have e : ∀ a : ℝ, ∀ ω : (κ → ℝ) × Row η κ, grad ω.2.2 (out A L r ω) ⬝ᵥ ((a • vecMulVec u v) *ᵥ (root A *ᵥ ω.1 + r (seen A ω))) = a * ((u ⬝ᵥ tilt A L r ω) * (v ⬝ᵥ (root A *ᵥ ω.1 + r (seen A ω)))) := fun a ω => by
      have : (a • vecMulVec u v) *ᵥ (root A *ᵥ ω.1 + r (seen A ω)) = (a * (v ⬝ᵥ (root A *ᵥ ω.1 + r (seen A ω)))) • u := outer_mul _ _ _ _
      rw [this, dotProduct_smul, smul_eq_mul, dotProduct_comm _ u]; unfold tilt; ring
    have s : ∀ a : ℝ, 0 ≤ a * ∫ ω, (u ⬝ᵥ tilt A L r ω) * (v ⬝ᵥ (root A *ᵥ ω.1 + r (seen A ω))) ∂(base κ ρ) := fun a => by
      have := h.vary_both hρ.two (a • vecMulVec u v)
      simp only [e] at this
      rwa [integral_const_mul] at this
    have a1 := s 1; have a2 := s (-1); linarith
  rw [mom_add R2 N2 R2, ← hM, g1] at n1
  refine ⟨J, h.fit.2.psd, h.flatA, h.firm hρ δ0, h.flatL, psJ, fJ, iJ, h.fit.1, R2, ?_, by rw [← hM, g1], eq_neg_of_add_eq_zero_left n1, by rw [← mom_trans, m1, transpose_zero]⟩
  filter_upwards [key, fR] with ω a1 a2
  refine prox_of sJ iJ a2 ?_
  have a1 : grad ω.2.2 (out A L r ω) = _ := a1
  unfold out at a1
  rw [a1, neg_add_cancel]

end MNL
