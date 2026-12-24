import Compact
import Access.Alignment

/-! **One rotation for pairs, first form.** If the primary output meets a compact set of pairs with
probability that is not exponentially small, then the independent rows shifted by one bounded
rotation of the second Gaussian matrix meet it too. The Gram matrix may vary over the set. -/

open MeasureTheory ProbabilityTheory Matrix Real Set Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {m d s t : Type} [Fintype m] [Fintype d] [Fintype s] [Fintype t] [DecidableEq s]

/-- Independent rows with the Gram matrix of `Q`, and a displacement by a rotation of `Hᵀ Q`. -/
def aux (Q : Matrix d s ℝ) (U : Matrix m s ℝ) (q : Matrix m s ℝ × Matrix d s ℝ) : Matrix m s ℝ :=
  q.1 * rt Q - U * q.2ᵀ * Q

theorem abs_norm_sub (A B : Matrix m s ℝ) : |√(sqn A) - √(sqn B)| ≤ √(sqn (A - B)) := by
  have h1 := sqrt_sqn_add_le (A - B) B
  have h2 := sqrt_sqn_add_le (B - A) A
  rw [sub_add_cancel] at h1 h2
  rw [sqn_sub_comm B A] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem norm_mul_le (A : Matrix m t ℝ) (B : Matrix t s ℝ) {c : ℝ} (c0 : 0 ≤ c) (h : sqn B ≤ c ^ 2) :
    √(sqn (A * B)) ≤ c * √(sqn A) := by
  rw [← sqrt_sq c0, ← sqrt_mul (sq_nonneg c)]
  refine sqrt_le_sqrt ((sqn_mul A B).trans ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h (sqn_nonneg _)

/-! ### Pieces with one Gram matrix -/

/-- The pairs of `Ω` whose root is near `R₀`, moved to the root `R₀`. -/
def cell (Ω : Set (Matrix d s ℝ × Matrix m s ℝ)) (C ρ : ℝ) (R₀ : Matrix s s ℝ) :
    Set (Matrix d s ℝ × Matrix m s ℝ) :=
  (fun z : Matrix d s ℝ × Matrix s s ℝ × Matrix m s ℝ => (z.1 * R₀, z.2.2)) ''
    {z | z.1 ∈ frames d s ∧ z.2.1 ∈ roots s C ∧ sqn (z.2.1 - R₀) ≤ ρ ^ 2 ∧ (z.1 * z.2.1, z.2.2) ∈ Ω}

theorem isCompact_cell {Ω : Set (Matrix d s ℝ × Matrix m s ℝ)} (hΩ : IsCompact Ω) (C ρ : ℝ)
    (R₀ : Matrix s s ℝ) : IsCompact (cell Ω C ρ R₀) := by
  have big : IsCompact ((frames d s) ×ˢ ((roots s C) ×ˢ (Prod.snd '' Ω))) :=
    isCompact_frames.prod ((isCompact_roots C).prod (hΩ.image continuous_snd))
  refine IsCompact.image (big.of_isClosed_subset ?_ ?_) ?_
  · refine (isClosed_frames.preimage continuous_fst).inter
      (((isCompact_roots C).isClosed.preimage (continuous_fst.comp continuous_snd)).inter
        ((isClosed_le (continuous_sqn.comp ((continuous_fst.comp continuous_snd).sub continuous_const))
          continuous_const).inter (hΩ.isClosed.preimage ?_)))
    exact (continuous_fst.matrix_mul (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)
  · rintro ⟨V, R, Y⟩ ⟨h1, h2, _, h4⟩
    exact ⟨h1, h2, _, h4, rfl⟩
  · exact (continuous_fst.matrix_mul continuous_const).prodMk (continuous_snd.comp continuous_snd)

theorem cell_gram {Ω : Set (Matrix d s ℝ × Matrix m s ℝ)} {C ρ b : ℝ} {R₀ : Matrix s s ℝ}
    (hb : ∀ p ∈ Ω, sqn p.2 ≤ b) : ∀ p ∈ cell Ω C ρ R₀, p.1ᵀ * p.1 = R₀ᵀ * R₀ ∧ sqn p.2 ≤ b := by
  rintro _ ⟨⟨V, R, Y⟩, ⟨h1, _, _, h4⟩, rfl⟩
  refine ⟨?_, hb (V * R, Y) h4⟩
  change (V * R₀)ᵀ * (V * R₀) = _
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, show Vᵀ * V = 1 from h1, Matrix.one_mul]

/-- The misfit of one pair and one rotation at a fixed root. -/
def off (R₀ : Matrix s s ℝ) (q : Matrix m s ℝ × Matrix d s ℝ)
    (z : (Matrix d s ℝ × Matrix m s ℝ) × Matrix m s ℝ) : ℝ := sqn (q.1 * R₀ - z.1.2 - z.2 * q.2ᵀ * z.1.1)

theorem off_cont (R₀ : Matrix s s ℝ) : Continuous fun x : (Matrix m s ℝ × Matrix d s ℝ) ×
    (Matrix d s ℝ × Matrix m s ℝ) × Matrix m s ℝ => off R₀ x.1 x.2 := by
  refine continuous_sqn.comp ((((continuous_fst.comp continuous_fst).matrix_mul continuous_const).sub
    (continuous_snd.comp (continuous_fst.comp continuous_snd))).sub ?_)
  exact ((continuous_snd.comp continuous_snd).matrix_mul
    (continuous_snd.comp continuous_fst).matrix_transpose).matrix_mul
      (continuous_fst.comp (continuous_fst.comp continuous_snd))

/-- The smallest misfit at a fixed root. -/
def least (R₀ : Matrix s s ℝ) (Ω : Set (Matrix d s ℝ × Matrix m s ℝ)) (q : Matrix m s ℝ × Matrix d s ℝ) : ℝ :=
  sInf (off R₀ q '' (Ω ×ˢ contractions m s))

section least
variable (R₀ : Matrix s s ℝ) {Ω : Set (Matrix d s ℝ × Matrix m s ℝ)} (hc : IsCompact Ω) (hn : Ω.Nonempty)
include hc

theorem least_cont : Continuous (least R₀ Ω) :=
  (hc.prod isCompact_contractions).continuous_sInf (off_cont R₀)

include hn

theorem least_att (q : Matrix m s ℝ × Matrix d s ℝ) :
    ∃ p ∈ Ω, ∃ U ∈ contractions m s, off R₀ q (p, U) = least R₀ Ω q := by
  have h := ((hc.prod isCompact_contractions).image ((off_cont R₀).comp (Continuous.prodMk_right q))).sInf_mem
    ((hn.prod ⟨0, zero_mem⟩).image _)
  obtain ⟨z, hz, h⟩ := h
  exact ⟨z.1, hz.1, z.2, hz.2, h⟩

theorem least_nonneg (q : Matrix m s ℝ × Matrix d s ℝ) : 0 ≤ least R₀ Ω q := by
  obtain ⟨p, _, U, _, h⟩ := least_att R₀ hc hn q
  rw [← h]
  exact sqn_nonneg _

theorem least_int : Integrable (least R₀ Ω) (two m d s) := by
  obtain ⟨p, hp⟩ := hn
  have dom : Integrable (fun q : Matrix m s ℝ × Matrix d s ℝ => 2 * (sqn q.1 * sqn R₀ + sqn p.2)) (two m d s) :=
    ((((mean_sqn (m := m) (s := s)).1.comp_fst (gmat d s)).mul_const _).add (integrable_const _)).const_mul 2
  refine dom.mono' (least_cont R₀ hc).measurable.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (least_nonneg R₀ hc ⟨p, hp⟩ q)]
  have h1 : least R₀ Ω q ≤ off R₀ q (p, 0) := csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; exact sqn_nonneg _⟩
    ⟨(p, 0), ⟨hp, zero_mem⟩, rfl⟩
  refine h1.trans ?_
  unfold off
  simp only [Matrix.zero_mul, sub_zero]
  refine (sqn_sub_le _ _).trans ?_
  linarith [sqn_mul q.1 R₀]

/-- A small mean of the smallest misfit gives a fit with high probability. -/
theorem from_mean {E a : ℝ} (a0 : 0 < a)
    (h : ∫ G, ∫ H, least R₀ Ω (G, H) ∂(gmat d s) ∂(gmat m s) ≤ E) :
    (two m d s).real {q | ¬∃ p ∈ Ω, ∃ U ∈ contractions m s, sqn (q.1 * R₀ - p.2 - U * q.2ᵀ * p.1) ≤ a} ≤ E / a := by
  have e : ∫ q, least R₀ Ω q ∂(two m d s) = ∫ G, ∫ H, least R₀ Ω (G, H) ∂(gmat d s) ∂(gmat m s) :=
    integral_prod _ (least_int R₀ hc hn)
  have hm := markov (least_nonneg R₀ hc hn) (least_int R₀ hc hn) a0
  rw [e] at hm
  refine le_trans (measureReal_mono fun q hq => ?_) (hm.trans (div_le_div_of_nonneg_right h a0.le))
  by_contra hlt
  have hlt : least R₀ Ω q < a := not_le.1 hlt
  obtain ⟨p, hp, U, hU, h2⟩ := least_att R₀ hc hn q
  exact hq ⟨p, hp, U, hU, by rw [← h2] at hlt; exact hlt.le⟩

end least

/-! ### The primary distance -/

/-- The smallest misfit of the primary output. -/
def miss (Ω : Set (Matrix d s ℝ × Matrix m s ℝ)) (X : Matrix m d ℝ) : ℝ :=
  ⨅ p : Ω, √(sqn (X * p.1.1 - p.1.2))

theorem miss_cont (X : Matrix m d ℝ) :
    Continuous fun p : Matrix d s ℝ × Matrix m s ℝ => √(sqn (X * p.1 - p.2)) := by
  refine (continuous_sqn.comp ?_).sqrt
  fun_prop

theorem miss_conc {Ω : Set (Matrix d s ℝ × Matrix m s ℝ)} (hc : IsCompact Ω) (hn : Ω.Nonempty) {C : ℝ}
    (C0 : 0 < C) (hC : ∀ p ∈ Ω, sqn p.1 ≤ C ^ 2) : Conc (gmat m d) (miss Ω) C := by
  have : CompactSpace Ω := isCompact_iff_compactSpace.1 hc
  have : Nonempty Ω := hn.to_subtype
  refine conc_one C0 fun X Y => inf_close ((miss_cont X).comp continuous_subtype_val)
    ((miss_cont Y).comp continuous_subtype_val) fun p => ?_
  refine (abs_norm_sub _ _).trans ?_
  have e : X * p.1.1 - p.1.2 - (Y * p.1.1 - p.1.2) = (X - Y) * p.1.1 := by
    rw [Matrix.sub_mul]; abel
  rw [e]
  exact norm_mul_le _ _ C0.le (hC _ p.2)

/-- A premise of probability `exp (-κ m)` puts the primary distance near zero with high probability. -/
theorem primary {C κ₀ : ℝ} (C0 : 0 < C) (κ0 : 0 < κ₀) : ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ, ∀ (m d : Type)
    [Fintype m] [Fintype d], N ≤ Fintype.card m → ∀ Ω : Set (Matrix d s ℝ × Matrix m s ℝ), IsCompact Ω →
    (∀ p ∈ Ω, sqn p.1 ≤ C ^ 2) →
    rexp (-(κ * Fintype.card m)) ≤ (gmat m d).real {X | ∃ p ∈ Ω, sqn (X * p.1 - p.2) ≤ κ ^ 2 * Fintype.card m} →
    (gmat m d).real {X | ¬∃ p ∈ Ω, √(sqn (X * p.1 - p.2)) ≤ κ₀ * √(Fintype.card m)} ≤ 1 / 4 := by
  obtain ⟨κ, hκ⟩ : ∃ z : ℝ, z = min (κ₀ / 4) ((κ₀ / (12 * C)) ^ 2) := ⟨_, rfl⟩
  have k0 : 0 < κ := by rw [hκ]; positivity
  have k1 : κ ≤ κ₀ / 4 := hκ ▸ min_le_left _ _
  have k2 : 3 * C * √κ ≤ κ₀ / 4 := by
    have h1 : √κ ≤ κ₀ / (12 * C) := by
      rw [← sqrt_sq (show 0 ≤ κ₀ / (12 * C) by positivity)]
      exact sqrt_le_sqrt (hκ ▸ min_le_right _ _)
    calc 3 * C * √κ ≤ 3 * C * (κ₀ / (12 * C)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = κ₀ / 4 := by field_simp; norm_num
  obtain ⟨N, hN⟩ := exists_nat_ge (max 1 (64 * C ^ 2 / κ₀ ^ 2))
  refine ⟨κ, k0, N, fun m d _ _ hm Ω hc hC hp => ?_⟩
  obtain ⟨M, hM⟩ : ∃ z : ℝ, z = Fintype.card m := ⟨_, rfl⟩
  have M1 : max 1 (64 * C ^ 2 / κ₀ ^ 2) ≤ M := hN.trans (hM ▸ by exact_mod_cast hm)
  have M0 : 0 < M := lt_of_lt_of_le one_pos ((le_max_left _ _).trans M1)
  have M2 : 64 * C ^ 2 / κ₀ ^ 2 ≤ M := (le_max_right _ _).trans M1
  rw [← hM] at hp ⊢
  have hn : Ω.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have e : {X : Matrix m d ℝ | ∃ p ∈ Ω, sqn (X * p.1 - p.2) ≤ κ ^ 2 * M} = ∅ := by
      ext X; simp [h]
    rw [e, measureReal_empty] at hp
    exact absurd hp (not_le.2 (Real.exp_pos _))
  have conc := miss_conc hc hn C0 hC
  have : CompactSpace Ω := isCompact_iff_compactSpace.1 hc
  have : Nonempty Ω := hn.to_subtype
  have r0 : 0 < √M := sqrt_pos.2 M0
  have cont : Continuous (miss Ω) := by
    refine inf_cont ((continuous_sqn.comp ?_).sqrt)
    fun_prop
  have mean : ∫ X, miss Ω X ∂(gmat m d) ≤ κ₀ / 2 * √M := by
    have h := conc.low {X | miss Ω X ≤ κ * √M} (κ * √M) (κ * M)
      (isClosed_le cont continuous_const).measurableSet (by positivity) (fun _ h => h) (hp.trans
        (measureReal_mono fun X ⟨p, hp, h⟩ => ?_))
    · rw [sqrt_mul k0.le] at h
      calc _ ≤ _ := h
        _ = (κ + 3 * C * √κ) * √M := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) r0.le
    · refine (inf_le ((miss_cont X).comp continuous_subtype_val) ⟨p, hp⟩).trans ?_
      change √(sqn (X * p.1 - p.2)) ≤ _
      rw [← sqrt_sq k0.le, ← sqrt_mul (sq_nonneg κ)]
      exact sqrt_le_sqrt h
  have hh := conc.high (t := κ₀ / 2 * √M) (by positivity)
  refine le_trans (measureReal_mono fun X hX => ?_) (hh.trans ?_)
  · by_contra hlt
    have hlt : miss Ω X < ∫ x, miss Ω x ∂(gmat m d) + κ₀ / 2 * √M := not_le.1 hlt
    obtain ⟨p, hp⟩ := inf_att ((miss_cont X).comp (continuous_subtype_val (p := (· ∈ Ω))))
    refine hX ⟨p.1, p.2, ?_⟩
    have : √(sqn (X * p.1.1 - p.1.2)) = miss Ω X := hp
    rw [this]
    linarith
  · rw [mul_pow, sq_sqrt M0.le, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at M2
    nlinarith

end MNL
