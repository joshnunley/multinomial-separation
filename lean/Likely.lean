import Lowest
import Midpoint

/-! **The optimal fit of the likelihood** exists below the first split and is unique. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ} {r : (κ → ℝ) × Row η κ → κ → ℝ}

/-- The multinomial loss by label. -/
def nll (l : κ) (y : κ → ℝ) : ℝ := loss y l

theorem nll_toll : Toll (nll : κ → (κ → ℝ) → ℝ) 2 := loss_toll

/-- **An optimal fit** for the expected loss, among all centered parameters. -/
structure Likely (ρ : Measure (Row η κ)) (δ : ℝ) (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) (r : (κ → ℝ) × Row η κ → κ → ℝ) : Prop where
  fit : Fit ρ δ A r
  flatA : Flat A
  flatL : Flat L
  least : ∀ A' L' r', Flat A' → Flat L' → Fit ρ δ A' r' → mean nll ρ A L r ≤ mean nll ρ A' L' r'

/-- **Existence below the first split.** -/
theorem likely_exists (hρ : Model ρ o) (δ0 : 0 < δ) (h : δ < weakThr ρ) : ∃ A L r, Likely ρ δ A L r := by
  obtain ⟨h₀, p0, low⟩ := hinge_floor hρ δ0 h
  have f0 : Fit ρ δ (0 : Matrix κ κ ℝ) (fun _ => 0) := zero_fit δ0.le PosSemidef.zero
  have z1 : Flat (0 : Matrix κ κ ℝ) := zero_mulVec _
  have z2 : Flat (0 : Matrix η κ ℝ) := zero_mulVec _
  obtain ⟨v₀, hv⟩ : ∃ v₀, v₀ = mean nll ρ (0 : Matrix κ κ ℝ) (0 : Matrix η κ ℝ) (fun _ => 0) := ⟨_, rfl⟩
  have v0 : 0 ≤ v₀ := by rw [hv]; exact integral_nonneg fun _ => nll_toll.nonneg _ _
  obtain ⟨K, hK⟩ : ∃ K, K = (v₀ / h₀) ^ 2 := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have s0 : sqn (0 : Matrix η κ ℝ) = 0 := by simp [sqn]
  have in0 : ((0 : Matrix κ κ ℝ), (0 : Matrix η κ ℝ)) ∈ disc η κ K := ⟨⟨z1, z2⟩, by
    change (0 : Matrix κ κ ℝ).trace + sqn (0 : Matrix η κ ℝ) ≤ K
    rw [trace_zero, s0, add_zero]; exact K0⟩
  obtain ⟨A, L, r, h1, h2, h3⟩ := attain nll_toll hρ.two (disc_closed K) (fun p hp => hp.2) ⟨0, 0, _, in0, f0⟩
  refine ⟨A, L, r, h2, h1.1.1, h1.1.2, fun A' L' r' a1 a2 a3 => ?_⟩
  by_cases hs : A'.trace + sqn L' ≤ K
  · exact h3 A' L' r' ⟨⟨a1, a2⟩, hs⟩ a3
  · have k1 := h3 _ _ _ in0 f0
    rw [← hv] at k1
    have k2 := low L' a1 a2 a3.2
    have k3 : ∫ ω, hinge ω.2.2 (root A' *ᵥ ω.1 + L'ᵀ *ᵥ ω.2.1 + r' (seen A' ω)) ∂(base κ ρ) ≤ mean nll ρ A' L' r' :=
      integral_mono (hinge_toll.int a3.2.mb (a3.2.score_meas L') (a3.2.score_two hρ.two L')) (nll_toll.int a3.2.mb (a3.2.score_meas L') (a3.2.score_two hρ.two L')) fun ω => hinge_loss _ _
    have k4 : v₀ / h₀ ≤ √(A'.trace + sqn L') := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [← hK]; exact (not_le.1 hs).le
    have k5 : v₀ ≤ h₀ * √(A'.trace + sqn L') := by
      rw [div_le_iff₀ p0] at k4; linarith
    exact k1.trans (k5.trans (k2.trans k3))

section all
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N R : Ω → κ → ℝ} {b : Ω → Row η κ}

theorem nll_cent (l : κ) (y : κ → ℝ) : nll l (cent κ *ᵥ y) = nll l y := loss_gaps l fun i => cent_gap y i l

/-- **No fit loses less**, also with extra randomness and without centering. -/
theorem Likely.all (hρ : MemLp (fun b : Row η κ => b.1) 2 ρ) (h : Likely ρ δ A L r) {A' : Matrix κ κ ℝ} {L' : Matrix η κ ℝ} (f : Fits ρ δ A' P N b R) :
    mean nll ρ A L r ≤ ∫ ω, nll (b ω).2 (N ω + L'ᵀ *ᵥ (b ω).1 + R ω) ∂P := by
  have ne : Nonempty κ := ⟨(ρ.nonempty_of_neZero.some).2⟩
  have g := f.push (cent κ)
  obtain ⟨r', h1, h2, -⟩ := nll_toll.standard hρ g (L' * cent κ)
  have c1 : Flat (cent κ * A' * (cent κ)ᵀ) := by
    unfold Flat; rw [cent_symm, ← mulVec_mulVec, show cent κ *ᵥ 1 = 0 from cent_flat, mulVec_zero]
  refine (h.least _ _ r' c1 (flat_cent _) h1).trans (h2.trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun ω => ?_))))
  change nll (b ω).2 (cent κ *ᵥ N ω + (L' * cent κ)ᵀ *ᵥ (b ω).1 + cent κ *ᵥ R ω) = nll (b ω).2 (N ω + L'ᵀ *ᵥ (b ω).1 + R ω)
  rw [← nll_cent _ (N ω + L'ᵀ *ᵥ (b ω).1 + R ω)]
  simp only [mulVec_add, transpose_mul, cent_symm, mulVec_mulVec]

end all

/-- **Uniqueness.** Any centered fit with the least expected loss has the same parameters, its displacement is the
same function of the noise and the row, and the budget is met with equality. -/
theorem Likely.unique (hρ : Model ρ o) (δ0 : 0 < δ) (δ1 : δ < 1) (h : Likely ρ δ A L r) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N R : Ω → κ → ℝ} {b : Ω → Row η κ}
    {A' : Matrix κ κ ℝ} {L' : Matrix η κ ℝ} (f : Fits ρ δ A' P N b R) (fA : Flat A') (fL : Flat L') (le : ∫ ω, nll (b ω).2 (N ω + L'ᵀ *ᵥ (b ω).1 + R ω) ∂P ≤ mean nll ρ A L r) :
    A' = A ∧ L' = L ∧ (∀ᵐ ω ∂P, R ω = r (N ω, b ω)) ∧ ∀ u : κ → ℝ, ∫ ω, (u ⬝ᵥ R ω) ^ 2 ∂P = δ * (u ⬝ᵥ A' *ᵥ u) := by
  obtain ⟨r₂, g1, g2, g3⟩ := nll_toll.standard hρ.two f L'
  obtain ⟨v, hv⟩ : ∃ v, v = mean nll ρ A L r := ⟨_, rfl⟩
  have m2 : mean nll ρ A' L' r₂ ≤ v := by rw [hv]; exact g2.trans le
  obtain ⟨C, z, mz, -, cross, hc⟩ := couple δ0 h.fit g1
  have mp1 : MeasurePreserving (fun ω : Twin κ κ (Row η κ) => (ω.1.1, ω.2)) (twin κ κ ρ) (base κ ρ) := fst_law
  obtain ⟨Y₁, hY₁⟩ : ∃ Y : Twin κ κ (Row η κ) → κ → ℝ, Y = fun ω => out A L r (ω.1.1, ω.2) := ⟨_, rfl⟩
  obtain ⟨Y₂, hY₂⟩ : ∃ Y : Twin κ κ (Row η κ) → κ → ℝ, Y = fun ω => out A' L' r₂ (z ω, ω.2) := ⟨_, rfl⟩
  have my1 : Measurable Y₁ := by rw [hY₁]; exact (h.fit.2.score_meas L).comp mp1.measurable
  have my2 : Measurable Y₂ := by rw [hY₂]; exact (g1.2.score_meas L').comp mz.measurable
  have ty1 : MemLp Y₁ 2 (twin κ κ ρ) := by rw [hY₁]; exact (h.fit.2.score_two hρ.two L).comp_measurePreserving mp1
  have ty2 : MemLp Y₂ 2 (twin κ κ ρ) := by rw [hY₂]; exact (g1.2.score_two hρ.two L').comp_measurePreserving mz
  have mb : Measurable fun ω : Twin κ κ (Row η κ) => ω.2 := measurable_snd
  have i1 := nll_toll.int mb my1 ty1
  have i2 := nll_toll.int mb my2 ty2
  have q1 : ∫ ω, nll ω.2.2 (Y₁ ω) ∂(twin κ κ ρ) = v := by
    have mm := (nll_toll.int h.fit.2.mb (h.fit.2.score_meas L) (h.fit.2.score_two hρ.two L)).1
    rw [hv, hY₁]
    unfold mean
    rw [← mp1.map_eq] at mm ⊢
    exact (integral_map mp1.measurable.aemeasurable mm).symm
  have q2 : ∫ ω, nll ω.2.2 (Y₂ ω) ∂(twin κ κ ρ) ≤ v := by
    have mm := (nll_toll.int g1.2.mb (g1.2.score_meas L') (g1.2.score_two hρ.two L')).1
    refine le_trans (le_of_eq ?_) m2
    rw [hY₂]
    unfold mean
    rw [← mz.map_eq] at mm ⊢
    exact (integral_map mz.measurable.aemeasurable mm).symm
  -- the middle of the two fits
  have q3 : v ≤ ∫ ω, nll ω.2.2 ((1 / 2 : ℝ) • (Y₁ ω + Y₂ ω)) ∂(twin κ κ ρ) := by
    rw [hv]
    refine (h.all hρ.two (hc κ ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1)) (L' := (1 / 2 : ℝ) • L + (1 / 2 : ℝ) • L')).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun ω => congrArg _ ?_)))
    rw [hY₁, hY₂]
    unfold out
    simp only [smul_mulVec, one_mulVec, transpose_add, transpose_smul, add_mulVec, smul_add]
    abel
  have i3 : Integrable (fun ω => nll ω.2.2 ((1 / 2 : ℝ) • (Y₁ ω + Y₂ ω))) (twin κ κ ρ) := by
    have t : MemLp (fun ω => (1 / 2 : ℝ) • (Y₁ ω + Y₂ ω)) 2 (twin κ κ ρ) := (ty1.add ty2).const_smul (1 / 2 : ℝ)
    exact nll_toll.int mb ((my1.add my2).const_smul (1 / 2 : ℝ)) t
  have half : ∀ ω i, ((1 / 2 : ℝ) • (Y₁ ω + Y₂ ω)) i = (Y₁ ω i + Y₂ ω i) / 2 := fun ω i => by
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have pt : ∀ ω, 0 ≤ nll ω.2.2 (Y₁ ω) + nll ω.2.2 (Y₂ ω) - 2 * nll ω.2.2 ((1 / 2 : ℝ) • (Y₁ ω + Y₂ ω)) := fun ω => sub_nonneg.2 (Block.mid _ _ _ _ (half ω)).1
  have i4 : Integrable (fun ω => nll ω.2.2 (Y₁ ω) + nll ω.2.2 (Y₂ ω)) (twin κ κ ρ) := i1.add i2
  have i5 : Integrable (fun ω => 2 * nll ω.2.2 ((1 / 2 : ℝ) • (Y₁ ω + Y₂ ω))) (twin κ κ ρ) := i3.const_mul 2
  have z0 : ∫ ω, (nll ω.2.2 (Y₁ ω) + nll ω.2.2 (Y₂ ω) - 2 * nll ω.2.2 ((1 / 2 : ℝ) • (Y₁ ω + Y₂ ω))) ∂(twin κ κ ρ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg pt)
    rw [integral_sub i4 i5, integral_add i1 i2, integral_const_mul, q1, sub_nonpos, two_mul]
    exact add_le_add q3 (q2.trans q3)
  have ae := (integral_eq_zero_iff_of_nonneg pt (i4.sub i5)).1 z0
  have f1 : ∀ᵐ ω ∂(twin κ κ ρ), (1 : κ → ℝ) ⬝ᵥ Y₁ ω = 0 := by rw [hY₁]; exact mp1.quasiMeasurePreserving.ae (h.fit.2.flatY h.flatA h.flatL)
  have f2 : ∀ᵐ ω ∂(twin κ κ ρ), (1 : κ → ℝ) ⬝ᵥ Y₂ ω = 0 := by rw [hY₂]; exact mz.quasiMeasurePreserving.ae (g1.2.flatY fA fL)
  have same : ∀ᵐ ω ∂(twin κ κ ρ), Y₁ ω = Y₂ ω := by
    filter_upwards [ae, f1, f2] with ω a1 a2 a3
    have a1 : nll ω.2.2 (Y₁ ω) + nll ω.2.2 (Y₂ ω) - 2 * nll ω.2.2 ((1 / 2 : ℝ) • (Y₁ ω + Y₂ ω)) = 0 := a1
    exact gaps_eq a2 a3 ((Block.mid _ _ _ _ (half ω)).2 (by unfold nll at a1; exact (sub_eq_zero.1 a1).symm))
  -- the difference of the two fits
  have d := hc κ ((1 : ℝ) • 1) ((-1 : ℝ) • 1)
  obtain ⟨z1, z2⟩ := d.still_zero (L := L - L') hρ δ1 (same.mono fun ω hω => by
    have e : ((1 : ℝ) • (1 : Matrix κ κ ℝ)) *ᵥ (root A *ᵥ ω.1.1) + ((-1 : ℝ) • (1 : Matrix κ κ ℝ)) *ᵥ (root A' *ᵥ z ω) + (L - L')ᵀ *ᵥ ω.2.1 +
        (((1 : ℝ) • (1 : Matrix κ κ ℝ)) *ᵥ r (seen A (ω.1.1, ω.2)) + ((-1 : ℝ) • (1 : Matrix κ κ ℝ)) *ᵥ r₂ (seen A' (z ω, ω.2))) = Y₁ ω - Y₂ ω := by
      rw [hY₁, hY₂]
      unfold out
      simp only [one_mulVec, transpose_sub, sub_mulVec, one_smul, neg_smul, neg_mulVec]
      abel
    rw [e, hω, sub_self])
  rw [cov_scalar] at z1
  obtain ⟨e1, e2, e3⟩ := agree h.fit g1 cross hc z1
  subst e1
  obtain ⟨e4, e5⟩ := carry h.fit g1 f g3 e2 e3
  exact ⟨rfl, (sub_eq_zero.1 z2).symm, e4, e5⟩

end MNL
