import Rotate

/-! **One rotation for pairs, with orthonormal frames.** A contraction is a frame times a positive
matrix. The positive matrix can be moved into the second Gaussian matrix, which stays Gaussian when
an independent part is added. The independent part hardly changes a product with bounded weights. -/

open MeasureTheory ProbabilityTheory Matrix Real Set Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {m d s t : Type} [Fintype m] [Fintype d] [Fintype s] [Fintype t] [DecidableEq s]

/-- The smallest misfit of the shifted output, over a set of pairs and all frames. -/
def gap (Ω : Set (Matrix d s ℝ × Matrix m s ℝ)) (q : Matrix m s ℝ × Matrix d s ℝ) : ℝ :=
  ⨅ z : Ω × frames m s, √(sqn (aux z.1.1.1 z.2.1 q - z.1.1.2))

theorem aux_cont : Continuous fun x : (Matrix m s ℝ × Matrix d s ℝ) × Matrix d s ℝ × Matrix m s ℝ =>
    aux x.2.1 x.2.2 x.1 := by
  refine ((continuous_fst.comp continuous_fst).matrix_mul
    (continuous_rt.comp (continuous_fst.comp continuous_snd))).sub ?_
  exact ((continuous_snd.comp continuous_snd).matrix_mul
    (continuous_snd.comp continuous_fst).matrix_transpose).matrix_mul (continuous_fst.comp continuous_snd)

/-- The shifted output is a Lipschitz function of the two Gaussian matrices. -/
theorem aux_lip {C : ℝ} (C0 : 0 ≤ C) {Q : Matrix d s ℝ} (hQ : sqn Q ≤ C ^ 2) {U : Matrix m s ℝ}
    (hU : U ∈ contractions m s) (p q : Matrix m s ℝ × Matrix d s ℝ) :
    √(sqn (aux Q U p - aux Q U q)) ≤ 2 * C * √(sqn (p.1 - q.1) + sqn (p.2 - q.2)) := by
  have e : aux Q U p - aux Q U q = (p.1 - q.1) * rt Q - U * ((p.2 - q.2)ᵀ * Q) := by
    unfold aux
    rw [transpose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
    abel
  rw [e, ← sqrt_sq (show 0 ≤ 2 * C by positivity), ← sqrt_mul (sq_nonneg _)]
  refine sqrt_le_sqrt ((sqn_sub_le _ _).trans ?_)
  have h1 := sqn_mul (p.1 - q.1) (rt Q)
  have h2 := (sqn_mul_le hU ((p.2 - q.2)ᵀ * Q)).trans (sqn_mul _ _)
  rw [sqn_rt] at h1
  rw [sqn_transpose] at h2
  have h3 := mul_le_mul_of_nonneg_left hQ (sqn_nonneg (p.1 - q.1))
  have h4 := mul_le_mul_of_nonneg_left hQ (sqn_nonneg (p.2 - q.2))
  nlinarith [mul_nonneg (sq_nonneg C) (sqn_nonneg (p.1 - q.1)), mul_nonneg (sq_nonneg C) (sqn_nonneg (p.2 - q.2))]

theorem fit_cont : Continuous fun x : (Matrix m s ℝ × Matrix d s ℝ) × (Matrix d s ℝ × Matrix m s ℝ) × Matrix m s ℝ =>
    √(sqn (aux x.2.1.1 x.2.2 x.1 - x.2.1.2)) := by
  have h1 : Continuous fun x : (Matrix m s ℝ × Matrix d s ℝ) × (Matrix d s ℝ × Matrix m s ℝ) × Matrix m s ℝ =>
      aux x.2.1.1 x.2.2 x.1 :=
    aux_cont.comp (f := fun x : (Matrix m s ℝ × Matrix d s ℝ) × (Matrix d s ℝ × Matrix m s ℝ) × Matrix m s ℝ =>
      (x.1, x.2.1.1, x.2.2)) (by fun_prop)
  have h2 : Continuous fun x : (Matrix m s ℝ × Matrix d s ℝ) × (Matrix d s ℝ × Matrix m s ℝ) × Matrix m s ℝ =>
      x.2.1.2 := by fun_prop
  exact (continuous_sqn.comp (h1.sub h2)).sqrt

theorem fit_cont' (Ω : Set (Matrix d s ℝ × Matrix m s ℝ)) :
    Continuous fun x : (Matrix m s ℝ × Matrix d s ℝ) × (Ω × frames m s) =>
      √(sqn (aux x.2.1.1.1 x.2.2.1 x.1 - x.2.1.1.2)) :=
  fit_cont.comp (f := fun x : (Matrix m s ℝ × Matrix d s ℝ) × (Ω × frames m s) => (x.1, x.2.1.1, x.2.2.1))
    (by fun_prop)

section gap
variable {Ω : Set (Matrix d s ℝ × Matrix m s ℝ)} (hc : IsCompact Ω) (hn : Ω.Nonempty)
  (hsm : Fintype.card s ≤ Fintype.card m)
include hc hn hsm

theorem gap_cont : Continuous (gap Ω) := by
  have : CompactSpace Ω := isCompact_iff_compactSpace.1 hc
  have : Nonempty Ω := hn.to_subtype
  have : Nonempty (frames m s) := (frames_nonempty hsm).to_subtype
  exact inf_cont (φ := fun (q : Matrix m s ℝ × Matrix d s ℝ) (z : Ω × frames m s) =>
    √(sqn (aux z.1.1.1 z.2.1 q - z.1.1.2))) (fit_cont' Ω)

theorem slice_cont (q : Matrix m s ℝ × Matrix d s ℝ) :
    Continuous fun z : Ω × frames m s => √(sqn (aux z.1.1.1 z.2.1 q - z.1.1.2)) :=
  (fit_cont' Ω).comp (f := fun z : Ω × frames m s => (q, z)) (by fun_prop)

theorem gap_le {p : Matrix d s ℝ × Matrix m s ℝ} (hp : p ∈ Ω) {U : Matrix m s ℝ} (hU : U ∈ frames m s)
    (q : Matrix m s ℝ × Matrix d s ℝ) : gap Ω q ≤ √(sqn (aux p.1 U q - p.2)) := by
  have : CompactSpace Ω := isCompact_iff_compactSpace.1 hc
  have : Nonempty Ω := hn.to_subtype
  have : Nonempty (frames m s) := (frames_nonempty hsm).to_subtype
  exact inf_le (slice_cont hc hn hsm q) (⟨p, hp⟩, ⟨U, hU⟩)

theorem gap_att (q : Matrix m s ℝ × Matrix d s ℝ) :
    ∃ p ∈ Ω, ∃ U ∈ frames m s, √(sqn (aux p.1 U q - p.2)) = gap Ω q := by
  have : CompactSpace Ω := isCompact_iff_compactSpace.1 hc
  have : Nonempty Ω := hn.to_subtype
  have : Nonempty (frames m s) := (frames_nonempty hsm).to_subtype
  obtain ⟨z, hz⟩ := inf_att (slice_cont hc hn hsm q)
  exact ⟨z.1.1, z.1.2, z.2.1, z.2.2, hz⟩

theorem gap_conc {C : ℝ} (C0 : 0 < C) (hC : ∀ p ∈ Ω, sqn p.1 ≤ C ^ 2) : Conc (two m d s) (gap Ω) (2 * C) := by
  have : CompactSpace Ω := isCompact_iff_compactSpace.1 hc
  have : Nonempty Ω := hn.to_subtype
  have : Nonempty (frames m s) := (frames_nonempty hsm).to_subtype
  refine conc_two (by positivity) (fun p q => inf_close (slice_cont hc hn hsm p) (slice_cont hc hn hsm q)
    fun z => ?_) (gap_cont hc hn hsm).measurable
  refine (abs_norm_sub _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  exact aux_lip C0.le (hC _ z.1.2) (frames_sub z.2.2) p q

end gap

/-- The pairs of weights with total square one. -/
def halfs (s : Type) [Fintype s] [DecidableEq s] : Set (Matrix s s ℝ × Matrix s s ℝ) :=
  {z | z.1ᵀ * z.1 + z.2ᵀ * z.2 = 1}

theorem halfs_size {z : Matrix s s ℝ × Matrix s s ℝ} (hz : z ∈ halfs s) :
    sqn z.1 + sqn z.2 = Fintype.card s := by
  rw [sqn_trace, sqn_trace, ← trace_add, show z.1ᵀ * z.1 + z.2ᵀ * z.2 = 1 from hz, trace_one]

theorem isCompact_halfs : IsCompact (halfs s) := by
  have b : IsCompact {A : Matrix s s ℝ | sqn A ≤ Fintype.card s} :=
    compact_sqn (isClosed_le continuous_sqn continuous_const) fun _ h => h
  refine (b.prod b).of_isClosed_subset (isClosed_eq ?_ continuous_const) fun z hz => ?_
  · exact (continuous_fst.matrix_transpose.matrix_mul continuous_fst).add
      (continuous_snd.matrix_transpose.matrix_mul continuous_snd)
  · have := halfs_size hz
    exact ⟨show sqn z.1 ≤ _ by linarith [sqn_nonneg z.2], show sqn z.2 ≤ _ by linarith [sqn_nonneg z.1]⟩

/-- A contraction is a frame times a positive matrix, which has a complement. -/
theorem split_contraction (hsm : Fintype.card s ≤ Fintype.card m) {U : Matrix m s ℝ}
    (hU : U ∈ contractions m s) : ∃ V ∈ frames m s, ∃ z ∈ halfs s, U = V * z.1ᵀ := by
  obtain ⟨V, hV, e⟩ := polar hsm U
  refine ⟨V, hV, (rt U, CFC.sqrt (1 - Uᵀ * U)), ?_, by rwa [rt_symm]⟩
  have p := room hU
  have h2 : (CFC.sqrt (1 - Uᵀ * U))ᵀ = CFC.sqrt (1 - Uᵀ * U) :=
    psd_symm (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _))
  change (rt U)ᵀ * rt U + (CFC.sqrt (1 - Uᵀ * U))ᵀ * CFC.sqrt (1 - Uᵀ * U) = 1
  rw [rt_gram, h2, CFC.sqrt_mul_sqrt_self _ (nonneg_iff_posSemidef.mpr p)]
  abel

theorem sqn_three_le (A B C : Matrix m s ℝ) : sqn (A + B + C) ≤ 3 * (sqn A + sqn B + sqn C) := sqn_three A B C

set_option maxHeartbeats 1600000 in
/-- **One rotation for pairs, with frames.** -/
theorem pair_frame (s : Type) [Fintype s] [DecidableEq s] {C Cd ε : ℝ} (C0 : 0 < C) (D0 : 0 < Cd) (ε0 : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ, ∀ (m d : Type) [Fintype m] [Fintype d], N ≤ Fintype.card m →
      Fintype.card s ≤ Fintype.card m → Fintype.card s ≤ Fintype.card d →
      (Fintype.card d : ℝ) ≤ Cd * Fintype.card m →
      ∀ Ω : Set (Matrix d s ℝ × Matrix m s ℝ), IsCompact Ω →
        (∀ p ∈ Ω, sqn p.1 ≤ C ^ 2 ∧ sqn p.2 ≤ C ^ 2 * Fintype.card m) →
        rexp (-(κ * Fintype.card m)) ≤
          (gmat m d).real {X | ∃ p ∈ Ω, sqn (X * p.1 - p.2) ≤ κ ^ 2 * Fintype.card m} →
        (two m d s).real {q | ¬∃ p ∈ Ω, ∃ U ∈ frames m s,
          sqn (aux p.1 U q - p.2) ≤ ε * Fintype.card m} ≤ ε := by
  classical
  obtain ⟨S, hS⟩ : ∃ z : ℝ, z = Fintype.card s := ⟨_, rfl⟩
  have S0 : 0 ≤ S := hS ▸ Nat.cast_nonneg _
  obtain ⟨B, hB⟩ : ∃ z : ℝ, z = 4 * (S + 1) * (1 + Cd) := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; positivity
  obtain ⟨ε₁, hε₁⟩ : ∃ z : ℝ, z = min (1 / 4) (ε / 36) := ⟨_, rfl⟩
  have ε₁0 : 0 < ε₁ := by rw [hε₁]; positivity
  have ε₁a : ε₁ ≤ 1 / 4 := hε₁ ▸ min_le_left _ _
  have ε₁b : ε₁ ≤ ε / 36 := hε₁ ▸ min_le_right _ _
  obtain ⟨κ, κ0, N₁, hN₁⟩ := pair_contr s C0 D0 ε₁0
  -- a net of weights
  obtain ⟨r, hr⟩ : ∃ z : ℝ, z = ε / (36 * B * C ^ 2) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  obtain ⟨T, hTs, hT⟩ := (isCompact_halfs (s := s)).elim_nhds_subcover
    (fun z => {z' | sqn (z'.1 - z.1) < r}) fun z _ =>
      (isOpen_lt (continuous_sqn.comp (continuous_fst.sub continuous_const)) continuous_const).mem_nhds (by
        change sqn (z.1 - z.1) < _
        rwa [sub_self, sqn_zero])
  have cover : ∀ z ∈ halfs s, ∃ z₀ ∈ T, sqn (z.1 - z₀.1) ≤ r := fun z hz => by
    obtain ⟨z₀, h1, h2⟩ := mem_iUnion₂.1 (hT hz)
    exact ⟨z₀, h1, le_of_lt h2⟩
  have Tn : T.Nonempty := by
    obtain ⟨z₀, h, _⟩ := cover (1, 0) (by simp [halfs])
    exact ⟨z₀, h⟩
  have card0 : (0 : ℝ) < T.card := by exact_mod_cast Tn.card_pos
  have card1 : (1 : ℝ) ≤ T.card := by exact_mod_cast Tn.card_pos
  obtain ⟨b, hb⟩ : ∃ z : ℝ, z = log (4 * T.card) := ⟨_, rfl⟩
  have b0 : 0 < b := by rw [hb]; exact log_pos (by linarith)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (max (max 1 (36 * (S * (2 * S * C ^ 2 + 1)) / ε))
    (max ((24 * C * √b) ^ 2 / ε) (256 * C ^ 2 / ε ^ 2)))
  refine ⟨κ, κ0, max N₁ N₂, fun m d _ _ hm hsm hsd hd Ω hc hΩ hp => ?_⟩
  obtain ⟨M, hM⟩ : ∃ z : ℝ, z = Fintype.card m := ⟨_, rfl⟩
  have M1 := hN₂.trans (show (N₂ : ℝ) ≤ M from hM ▸ by exact_mod_cast (le_max_right _ _).trans hm)
  have Ma : 1 ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans M1)
  have Mb : 36 * (S * (2 * S * C ^ 2 + 1)) / ε ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans M1)
  have Mc : (24 * C * √b) ^ 2 / ε ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans M1)
  have Md : 256 * C ^ 2 / ε ^ 2 ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans M1)
  have M0 : 0 < M := lt_of_lt_of_le one_pos Ma
  have dM : (Fintype.card d : ℝ) ≤ Cd * M := hM ▸ hd
  have first := hN₁ m d ((le_max_left _ _).trans hm) hsd hd Ω hc hΩ hp
  rw [← hM] at first ⊢
  have hn : Ω.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have e : {X : Matrix m d ℝ | ∃ p ∈ Ω, sqn (X * p.1 - p.2) ≤ κ ^ 2 * Fintype.card m} = ∅ := by
      ext X; simp [h]
    rw [e, measureReal_empty] at hp
    exact absurd hp (not_le.2 (Real.exp_pos _))
  have gc := gap_cont hc hn hsm
  have conc := gap_conc hc hn hsm C0 fun p h => (hΩ p h).1
  have size := two_size m d s (B := B * M) (by positivity)
  have size' : (Fintype.card m * Fintype.card s + Fintype.card d * Fintype.card s) / (B * M) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity), ← hM, ← hS, hB]
    have := mul_le_mul_of_nonneg_right dM S0
    nlinarith [mul_nonneg S0 M0.le, mul_nonneg D0.le M0.le]
  -- the good event and its image under one of the mixtures
  let μ := gmat d s
  let ν := (gmat m s).prod ((gmat d s).prod (gmat d s))
  let mixed (z : Matrix s s ℝ × Matrix s s ℝ) (x : Matrix m s ℝ × Matrix d s ℝ × Matrix d s ℝ) :
      Matrix m s ℝ × Matrix d s ℝ := (x.1, x.2.1 * z.1 + x.2.2 * z.2)
  let D : Set (Matrix m s ℝ × Matrix d s ℝ) := {q | gap Ω q ≤ √(ε * M) / 2}
  have mD : MeasurableSet D := (isClosed_le gc continuous_const).measurableSet
  have law (z) (hz : z ∈ halfs s) : MeasurePreserving (mixed z) ν (two m d s) :=
    (MeasurePreserving.id (gmat m s)).prod (mix_law hz)
  let W : Set ((Matrix m s ℝ × Matrix d s ℝ) × Matrix d s ℝ) :=
    {x | ∃ z ∈ T, mixed z (x.1.1, x.1.2, x.2) ∈ D}
  have mW : MeasurableSet W := by
    have e : W = ⋃ z ∈ T, (fun x : (Matrix m s ℝ × Matrix d s ℝ) × Matrix d s ℝ =>
        mixed z (x.1.1, x.1.2, x.2)) ⁻¹' D := by
      ext x; simp [W]
    rw [e]
    refine T.measurableSet_biUnion fun z _ => (Continuous.measurable ?_) mD
    refine (continuous_fst.comp continuous_fst).prodMk (Continuous.add ?_ ?_)
    · exact (continuous_snd.comp continuous_fst).matrix_mul continuous_const
    · exact continuous_snd.matrix_mul continuous_const
  have inner : ∀ q ∈ {q | ∃ p ∈ Ω, ∃ U ∈ contractions m s, sqn (aux p.1 U q - p.2) ≤ ε₁ * M} ∩
      {q | sqn q.1 + sqn q.2 < B * M}, 1 / 2 ≤ (gmat d s).real {H' | (q, H') ∈ W} := by
    rintro q ⟨⟨p, hp, U, hU, hfit⟩, hq⟩
    obtain ⟨V, hV, z, hz, eU⟩ := split_contraction hsm hU
    obtain ⟨z₀, hz₀, hnear⟩ := cover z hz
    have z₀h : z₀ ∈ halfs s := hTs z₀ hz₀
    have z₀2 : sqn z₀.2 ≤ S := by
      have := halfs_size z₀h
      rw [hS]
      linarith [sqn_nonneg z₀.1]
    have mk := markov (μ := gmat d s) (f := fun H => sqn (Hᵀ * p.1)) (fun H => sqn_nonneg _)
      (mean_mul p.1).1 (a := 2 * S * C ^ 2 + 1) (by positivity)
    rw [(mean_mul p.1).2, ← hS] at mk
    have mk2 : S * sqn p.1 / (2 * S * C ^ 2 + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left (hΩ p hp).1 S0
      linarith
    have sub : {H' : Matrix d s ℝ | 2 * S * C ^ 2 + 1 ≤ sqn (H'ᵀ * p.1)}ᶜ ⊆ {H' | (q, H') ∈ W} := by
      intro H' hH'
      have hH' : sqn (H'ᵀ * p.1) < 2 * S * C ^ 2 + 1 := not_le.1 hH'
      refine ⟨z₀, hz₀, ?_⟩
      change gap Ω (q.1, q.2 * z₀.1 + H' * z₀.2) ≤ √(ε * M) / 2
      refine (gap_le hc hn hsm hp hV _).trans ?_
      have e : aux p.1 V (q.1, q.2 * z₀.1 + H' * z₀.2) - p.2 = (aux p.1 U q - p.2) +
          V * ((z.1 - z₀.1)ᵀ * (q.2ᵀ * p.1)) + -(V * (z₀.2ᵀ * (H'ᵀ * p.1))) := by
        unfold aux
        simp only [eU, transpose_add, transpose_mul, transpose_sub, Matrix.mul_add, Matrix.add_mul,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
        abel
      have h1 : sqn (V * ((z.1 - z₀.1)ᵀ * (q.2ᵀ * p.1))) ≤ ε / 36 * M := by
        rw [frame_sqn hV]
        have a1 := sqn_mul (z.1 - z₀.1)ᵀ (q.2ᵀ * p.1)
        have a2 := sqn_mul q.2ᵀ p.1
        rw [sqn_transpose] at a1 a2
        have a3 : sqn q.2 ≤ B * M := by linarith [sqn_nonneg q.1, show sqn q.1 + sqn q.2 < B * M from hq]
        calc _ ≤ r * (B * M * C ^ 2) := a1.trans (mul_le_mul hnear (a2.trans
              (mul_le_mul a3 (hΩ p hp).1 (sqn_nonneg _) (by positivity))) (sqn_nonneg _) r0.le)
          _ = _ := by rw [hr]; field_simp
      have h2 : sqn (-(V * (z₀.2ᵀ * (H'ᵀ * p.1)))) ≤ ε / 36 * M := by
        rw [sqn_neg, frame_sqn hV]
        have a1 := sqn_mul z₀.2ᵀ (H'ᵀ * p.1)
        rw [sqn_transpose] at a1
        have a2 : S * (2 * S * C ^ 2 + 1) ≤ ε / 36 * M := by
          rw [div_le_iff₀ ε0] at Mb
          linarith
        exact (a1.trans (mul_le_mul z₀2 hH'.le (sqn_nonneg _) S0)).trans a2
      rw [show √(ε * M) / 2 = √(ε * M / 4) by
        rw [sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]]
      refine sqrt_le_sqrt ?_
      rw [e]
      refine (sqn_three _ _ _).trans ?_
      have := mul_le_mul_of_nonneg_right ε₁b M0.le
      linarith
    have := measureReal_mono (μ := gmat d s) sub
    have ms : MeasurableSet {H' : Matrix d s ℝ | 2 * S * C ^ 2 + 1 ≤ sqn (H'ᵀ * p.1)} := by
      refine (isClosed_le continuous_const (continuous_sqn.comp ?_)).measurableSet
      fun_prop
    rw [probReal_compl_eq_one_sub ms] at this
    linarith
  have good : 1 / 2 ≤ (two m d s).real ({q | ∃ p ∈ Ω, ∃ U ∈ contractions m s, sqn (aux p.1 U q - p.2) ≤ ε₁ * M} ∩
      {q | sqn q.1 + sqn q.2 < B * M}) := by
    have cov : (univ : Set (Matrix m s ℝ × Matrix d s ℝ)) ⊆
        ({q | ∃ p ∈ Ω, ∃ U ∈ contractions m s, sqn (aux p.1 U q - p.2) ≤ ε₁ * M} ∩
          {q | sqn q.1 + sqn q.2 < B * M}) ∪
        ({q | ¬∃ p ∈ Ω, ∃ U ∈ contractions m s, sqn (aux p.1 U q - p.2) ≤ ε₁ * M} ∪
          {q | B * M ≤ sqn q.1 + sqn q.2}) := fun q _ => by
      by_cases h1 : ∃ p ∈ Ω, ∃ U ∈ contractions m s, sqn (aux p.1 U q - p.2) ≤ ε₁ * M
      · by_cases h2 : B * M ≤ sqn q.1 + sqn q.2
        · exact .inr (.inr h2)
        · exact .inl ⟨h1, not_le.1 h2⟩
      · exact .inr (.inl h1)
    have h1 := measureReal_mono (μ := two m d s) cov
    rw [probReal_univ] at h1
    have h2 := h1.trans (measureReal_union_le _ _)
    have h3 := measureReal_union_le (μ := two m d s)
      {q | ¬∃ p ∈ Ω, ∃ U ∈ contractions m s, sqn (aux p.1 U q - p.2) ≤ ε₁ * M}
      {q | B * M ≤ sqn q.1 + sqn q.2}
    linarith
  have low := (mul_le_mul_of_nonneg_left good (show (0 : ℝ) ≤ 1 / 2 by norm_num)).trans
    (slices (μ := two m d s) (ν := gmat d s) mW (by norm_num) inner)
  have up : ((two m d s).prod (gmat d s)).real W ≤ T.card * (two m d s).real D := by
    have e : W = ⋃ z ∈ T, (fun x : (Matrix m s ℝ × Matrix d s ℝ) × Matrix d s ℝ =>
        mixed z (x.1.1, x.1.2, x.2)) ⁻¹' D := by
      ext x; simp [W]
    rw [e, ← nsmul_eq_mul, ← Finset.sum_const]
    refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun z hz => le_of_eq ?_)
    have mp : MeasurePreserving (fun x : (Matrix m s ℝ × Matrix d s ℝ) × Matrix d s ℝ => mixed z (x.1.1, x.1.2, x.2))
        ((two m d s).prod (gmat d s)) (two m d s) :=
      (law z (hTs z hz)).comp (measurePreserving_prodAssoc (gmat m s) (gmat d s) (gmat d s))
    exact mp.measureReal_preimage mD.nullMeasurableSet
  have pD : rexp (-b) ≤ (two m d s).real D := by
    rw [hb, Real.exp_neg, exp_log (by positivity), ← one_div, div_le_iff₀ (by positivity)]
    linarith
  have mean := conc.low D (√(ε * M) / 2) b mD b0 (fun _ h => h) pD
  have r1 : 0 < √(ε * M) := sqrt_pos.2 (by positivity)
  have hh := conc.high (t := √(ε * M) / 4) (by positivity)
  have c1 : 24 * C * √b ≤ √(ε * M) := by
    rw [← sqrt_sq (show 0 ≤ 24 * C * √b by positivity)]
    refine sqrt_le_sqrt ?_
    rw [div_le_iff₀ ε0] at Mc
    linarith
  refine le_trans (measureReal_mono fun q hq => ?_) (hh.trans ?_)
  · by_contra hlt
    have hlt : gap Ω q < ∫ x, gap Ω x ∂(two m d s) + √(ε * M) / 4 := not_le.1 hlt
    obtain ⟨p, hp, U, hU, h⟩ := gap_att hc hn hsm q
    refine hq ⟨p, hp, U, hU, ?_⟩
    have : √(sqn (aux p.1 U q - p.2)) ≤ √(ε * M) := by rw [h]; linarith
    exact (sqrt_le_sqrt_iff (by positivity)).1 this
  · rw [div_pow, sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at Md
    nlinarith

end MNL
