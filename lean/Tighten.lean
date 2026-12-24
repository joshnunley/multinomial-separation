import Cost
import Repair

/-! **A strict budget.** Scaling a witness and shrinking its displacement leaves a strictly smaller
ratio and a little room in every margin. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

section general
variable {s Ω : Type} [Fintype s] [DecidableEq s] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The second moment in a direction is a quadratic form. -/
theorem quad_int {f : Ω → s → ℝ} (h : MemLp f 2 P) : ∃ M : Matrix s s ℝ, ∀ v : s → ℝ, ∫ ω, (v ⬝ᵥ f ω) ^ 2 ∂P = v ⬝ᵥ M *ᵥ v := by
  refine ⟨Matrix.of fun j k => ∫ ω, f ω j * f ω k ∂P, fun v => ?_⟩
  have i1 : ∀ j k, Integrable (fun ω => v j * (v k * (f ω j * f ω k))) P := fun j k =>
    (((memLp_pi_iff.1 h j).integrable_mul (memLp_pi_iff.1 h k)).const_mul _).const_mul _
  have e : ∀ ω, (v ⬝ᵥ f ω) ^ 2 = ∑ j, ∑ k, v j * (v k * (f ω j * f ω k)) := fun ω => by
    rw [sq, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => i1 j k]
  unfold dotProduct mulVec dotProduct
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => i1 j k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_const_mul]
  change _ = v j * ((∫ ω, f ω j * f ω k ∂P) * v k)
  ring

/-- Shrinking by a factor below one on every row makes the budget strict. -/
theorem strict_budget {δ : ℝ} (δ0 : 0 < δ) {A : Matrix s s ℝ} (hA : A.PosSemidef) {R : Ω → s → ℝ} (h2 : MemLp R 2 P)
    (h : ∀ v : s → ℝ, ∫ ω, (v ⬝ᵥ R ω) ^ 2 ∂P ≤ δ * (v ⬝ᵥ A *ᵥ v)) {q : Ω → ℝ} (mq : Measurable q) (q0 : ∀ ω, 0 ≤ q ω) (q1 : ∀ ω, q ω < 1) :
    MemLp (fun ω => q ω • R ω) 2 P ∧ ∃ δ', 0 < δ' ∧ δ' < δ ∧ ∀ v : s → ℝ, ∫ ω, (v ⬝ᵥ (q ω • R ω)) ^ 2 ∂P ≤ δ' * (v ⬝ᵥ A *ᵥ v) := by
  have shrink : ∀ {f : Ω → s → ℝ}, MemLp f 2 P → MemLp (fun ω => q ω • f ω) 2 P := fun {f} hf => by
    refine hf.of_le (mq.aestronglyMeasurable.smul hf.1) (Eventually.of_forall fun ω => ?_)
    rw [norm_smul, Real.norm_of_nonneg (q0 ω)]
    exact mul_le_of_le_one_left (norm_nonneg _) (q1 ω).le
  refine ⟨shrink h2, ?_⟩
  obtain ⟨W, a1, a2, a3⟩ := whiten δ0.le hA h2 h
  let F : Ω → s → ℝ := fun ω => W *ᵥ R ω
  obtain ⟨M, hM⟩ := quad_int (shrink a2)
  have small : ∀ u : s → ℝ, len u = 1 → u ⬝ᵥ M *ᵥ u < δ := fun u hu => by
    rw [← hM]
    have i1 := (dot_memLp a2 u).integrable_sq
    have i2 := (dot_memLp (shrink a2) u).integrable_sq
    have le1 := a3 u
    rw [hu, mul_one] at le1
    have pt : ∀ ω, (u ⬝ᵥ (q ω • (W *ᵥ R ω))) ^ 2 ≤ (u ⬝ᵥ (W *ᵥ R ω)) ^ 2 := fun ω => by
      rw [dotProduct_smul, smul_eq_mul, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (q0 ω) (q1 ω).le)
    by_contra hcon
    have le2 := integral_mono i2 i1 pt
    have eq0 : ∫ ω, ((u ⬝ᵥ (W *ᵥ R ω)) ^ 2 - (u ⬝ᵥ (q ω • (W *ᵥ R ω))) ^ 2) ∂P = 0 := by
      rw [integral_sub i1 i2]
      linarith [not_lt.1 hcon]
    have z := (integral_eq_zero_iff_of_nonneg (fun ω => sub_nonneg.2 (pt ω)) (i1.sub i2)).1 eq0
    have z2 : ∫ ω, (u ⬝ᵥ (q ω • (W *ᵥ R ω))) ^ 2 ∂P = 0 := by
      refine integral_eq_zero_of_ae (z.mono fun ω hω => ?_)
      have hω : (u ⬝ᵥ (W *ᵥ R ω)) ^ 2 - (u ⬝ᵥ (q ω • (W *ᵥ R ω))) ^ 2 = 0 := hω
      rw [dotProduct_smul, smul_eq_mul, mul_pow] at hω
      have h1 : (1 - q ω ^ 2) * (u ⬝ᵥ (W *ᵥ R ω)) ^ 2 = 0 := by linarith
      have h2 : 0 < 1 - q ω ^ 2 := by
        have := pow_lt_one₀ (q0 ω) (q1 ω) two_ne_zero
        linarith
      have h3 := (mul_eq_zero.1 h1).resolve_left h2.ne'
      change (u ⬝ᵥ (q ω • (W *ᵥ R ω))) ^ 2 = 0
      rw [dotProduct_smul, smul_eq_mul, mul_pow, h3, mul_zero]
    rw [z2] at hcon
    exact hcon δ0
  have cq : Continuous fun u : s → ℝ => u ⬝ᵥ M *ᵥ u := by unfold dotProduct mulVec dotProduct; fun_prop
  have cl : Continuous fun u : s → ℝ => len u := by unfold len dotProduct; fun_prop
  obtain ⟨δ', d0, d1, hd⟩ : ∃ δ', 0 < δ' ∧ δ' < δ ∧ ∀ u : s → ℝ, len u = 1 → u ⬝ᵥ M *ᵥ u ≤ δ' := by
    have k : IsCompact {u : s → ℝ | len u = 1} := by
      refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq cl continuous_const) ?_
      refine (Metric.isBounded_closedBall (x := (0 : s → ℝ)) (r := 1)).subset fun w hw => ?_
      rw [mem_closedBall_zero_iff]
      refine (pi_norm_le_iff_of_nonneg one_pos.le).2 fun i => ?_
      have hw : len w = 1 := hw
      rw [Real.norm_eq_abs, ← Real.sqrt_one, ← hw]
      refine Real.abs_le_sqrt ?_
      rw [sq]
      exact Finset.single_le_sum (f := fun i => w i * w i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
    rcases ({u : s → ℝ | len u = 1}).eq_empty_or_nonempty with he | hne
    · exact ⟨δ / 2, by positivity, by linarith, fun u hu => absurd (show u ∈ {u : s → ℝ | len u = 1} from hu) (by rw [he]; exact notMem_empty u)⟩
    · obtain ⟨u₀, h0, hmax⟩ := k.exists_isMaxOn hne cq.continuousOn
      exact ⟨max (u₀ ⬝ᵥ M *ᵥ u₀) (δ / 2), lt_max_of_lt_right (by positivity), max_lt (small u₀ h0) (by linarith), fun u hu => (hmax hu).trans (le_max_left _ _)⟩
  have hom : ∀ u : s → ℝ, u ⬝ᵥ M *ᵥ u ≤ δ' * len u := fun u => by
    rcases (nm_nonneg u).eq_or_lt with h0 | h0
    · rw [nm_zero_iff h0.symm]; simp [len]
    · have h1 := hd ((nm u)⁻¹ • u) (by
        rw [← nm_sq, nm_smul, abs_of_pos (inv_pos.2 h0), inv_mul_cancel₀ h0.ne', one_pow])
      rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← mul_inv, inv_mul_le_iff₀ (by positivity), ← sq, nm_sq] at h1
      linarith
  refine ⟨δ', d0, d1, fun v => ?_⟩
  have e : ∫ ω, (v ⬝ᵥ (q ω • R ω)) ^ 2 ∂P = ∫ ω, ((root A *ᵥ v) ⬝ᵥ (q ω • (W *ᵥ R ω))) ^ 2 ∂P := by
    refine integral_congr_ae (a1.mono fun ω hω => ?_)
    change (v ⬝ᵥ (q ω • R ω)) ^ 2 = ((root A *ᵥ v) ⬝ᵥ (q ω • (W *ᵥ R ω))) ^ 2
    conv_lhs => rw [← hω]
    rw [dotProduct_smul, dotProduct_smul, dotProduct_mulVec v, ← mulVec_transpose, root_symm]
  rw [e, hM, ← root_len hA]
  exact hom _

end general

variable {η κ : Type} [Fintype η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ} {m : κ → κ → ℝ}

theorem abs_le_nm (y : κ → ℝ) (i : κ) : |y i| ≤ nm y := by
  refine Real.abs_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun i => y i * y i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem spread_le (y : κ → ℝ) (i j : κ) : y i - y j ≤ 2 * nm y := by
  have h1 := (abs_le.1 (abs_le_nm y i)).2
  have h2 := (abs_le.1 (abs_le_nm y j)).1
  linarith

theorem nm_meas : Measurable fun y : κ → ℝ => nm y := by
  have : Continuous fun y : κ → ℝ => nm y := by unfold nm len dotProduct; fun_prop
  exact this.measurable

/-- **A strict budget.** -/
theorem Passes.tighten (δ0 : 0 < δ) (h : Passes ρ δ m A L) {e : ℝ} (e0 : 0 < e) :
    ∃ δ', 0 < δ' ∧ δ' < δ ∧ Passes ρ δ' (fun i j => (1 + e) * m i j - e / 2) ((1 + e) ^ 2 • A) ((1 + e) • L) := by
  obtain ⟨r, h1, h2⟩ := h
  let R : (κ → ℝ) × Row η κ → κ → ℝ := fun ω => r (seen A ω)
  let θ : (κ → ℝ) × Row η κ → ℝ := fun ω => e / (4 * (1 + e) * (1 + nm (R ω)))
  have den : ∀ ω, 0 < 4 * (1 + e) * (1 + nm (R ω)) := fun ω => by have := nm_nonneg (R ω); positivity
  have θ0 : ∀ ω, 0 < θ ω := fun ω => div_pos e0 (den ω)
  have θ1 : ∀ ω, θ ω ≤ 1 := fun ω => by
    simp only [θ]
    rw [div_le_one (den ω)]
    have := nm_nonneg (R ω)
    nlinarith
  have θR : ∀ ω, (1 + e) * θ ω * nm (R ω) ≤ e / 4 := fun ω => by
    have p := nm_nonneg (R ω)
    have e1 : (1 + e) * θ ω * nm (R ω) = e / 4 * (nm (R ω) / (1 + nm (R ω))) := by simp only [θ]; field_simp
    rw [e1]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]
    linarith
  have mR : Measurable R := h1.2.mR
  have mθ : Measurable θ := measurable_const.div (((nm_meas.comp mR).const_add 1).const_mul _)
  obtain ⟨s2, δ', d0, d1, hb⟩ := strict_budget δ0 h1.2.psd h1.2.sq h1.2.budget (q := fun ω => 1 - θ ω) (measurable_const.sub mθ)
    (fun ω => sub_nonneg.2 (θ1 ω)) fun ω => by linarith [θ0 ω]
  refine ⟨δ', d0, d1, ?_⟩
  have f := h1.2.push ((1 + e) • (1 : Matrix κ κ ℝ))
  have e1 : ((1 + e) • (1 : Matrix κ κ ℝ)) * A * ((1 + e) • (1 : Matrix κ κ ℝ))ᵀ = (1 + e) ^ 2 • A := by
    rw [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, sq]
  rw [e1] at f
  let R' : (κ → ℝ) × Row η κ → κ → ℝ := fun ω => (1 + e) • ((1 - θ ω) • R ω)
  have f' : Fits ρ δ' ((1 + e) ^ 2 • A) (base κ ρ) (fun ω => ((1 + e) • (1 : Matrix κ κ ℝ)) *ᵥ (root A *ᵥ ω.1)) Prod.snd R' := by
    have mR' : Measurable R' := Measurable.const_smul (g := fun ω => (1 - θ ω) • R ω) ((measurable_const.sub mθ).smul mR) (1 + e)
    refine ⟨f.psd, f.mN, f.mb, mR', f.law, s2.const_smul (1 + e), fun v => ?_⟩
    have e2 : ∀ ω, (v ⬝ᵥ R' ω) ^ 2 = (1 + e) ^ 2 * (v ⬝ᵥ ((1 - θ ω) • R ω)) ^ 2 := fun ω => by
      simp only [R']
      rw [dotProduct_smul (1 + e), smul_eq_mul, mul_pow]
    simp only [e2]
    rw [integral_const_mul, smul_mulVec, dotProduct_smul, smul_eq_mul]
    have := mul_le_mul_of_nonneg_left (hb v) (sq_nonneg (1 + e))
    linarith
  refine f'.passes (h2.mono fun ω hω => ?_)
  intro j hj
  have k := hω j hj
  have g := spread_le (R ω) ω.2.2 j
  have t := θR ω
  have t0 : 0 ≤ (1 + e) * θ ω := by have := θ0 ω; positivity
  have g2 := mul_le_mul_of_nonneg_left g t0
  have k2 := mul_le_mul_of_nonneg_left k (show 0 ≤ 1 + e by positivity)
  have ex : ∀ i, (((1 + e) • (1 : Matrix κ κ ℝ)) *ᵥ (root A *ᵥ ω.1) + ((1 + e) • L)ᵀ *ᵥ ω.2.1 + R' ω) i =
      (1 + e) * (root A *ᵥ ω.1 + Lᵀ *ᵥ ω.2.1 + r (seen A ω)) i - (1 + e) * θ ω * R ω i := fun i => by
    simp only [R', R, smul_mulVec, one_mulVec, transpose_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [ex, ex]
  linarith

end MNL
