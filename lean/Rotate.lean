import Contract

/-! **One rotation for pairs, all Gram matrices.** The roots of the Gram matrices are covered by
finitely many small balls, whose size depends on the tolerance at each center. -/

open MeasureTheory ProbabilityTheory Matrix Real Set Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {m d s t : Type} [Fintype m] [Fintype d] [Fintype s] [Fintype t] [DecidableEq s]

/-- The change of the shifted output when the root moves. -/
theorem move_root {G : Matrix m s ℝ} {H V : Matrix d s ℝ} {U : Matrix m s ℝ} (hU : U ∈ contractions m s)
    (hV : V ∈ frames d s) (Δ : Matrix s s ℝ) :
    sqn (G * Δ - U * Hᵀ * V * Δ) ≤ 2 * (sqn G + sqn H) * sqn Δ := by
  refine (sqn_sub_le _ _).trans ?_
  have h1 := sqn_mul G Δ
  have h2 : sqn (U * Hᵀ * V * Δ) ≤ sqn H * sqn Δ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc U]
    refine (sqn_mul_le hU _).trans ((sqn_mul _ _).trans_eq ?_)
    rw [frame_sqn hV, sqn_transpose]
  linarith

theorem two_size (m d s : Type) [Fintype m] [Fintype d] [Fintype s] {B : ℝ} (B0 : 0 < B) :
    (two m d s).real {q | B ≤ sqn q.1 + sqn q.2} ≤
      (Fintype.card m * Fintype.card s + Fintype.card d * Fintype.card s) / B := by
  have i1 := (mean_sqn (m := m) (s := s)).1.comp_fst (gmat d s)
  have i2 := (mean_sqn (m := d) (s := s)).1.comp_snd (gmat m s)
  have h := markov (μ := two m d s) (f := fun q => sqn q.1 + sqn q.2)
    (fun q => add_nonneg (sqn_nonneg _) (sqn_nonneg _)) (i1.add i2) B0
  have e : ∫ q, (sqn q.1 + sqn q.2) ∂(two m d s) =
      Fintype.card m * Fintype.card s + Fintype.card d * Fintype.card s := by
    unfold two
    rw [integral_add i1 i2, integral_fun_fst (f := fun G : Matrix m s ℝ => sqn G),
      integral_fun_snd (f := fun G : Matrix d s ℝ => sqn G), mean_sqn.2, mean_sqn.2]
    simp
  rwa [e] at h

set_option maxHeartbeats 1600000 in
/-- **One rotation for pairs, with contractions.** -/
theorem pair_contr (s : Type) [Fintype s] [DecidableEq s] {C Cd ε : ℝ} (C0 : 0 < C) (D0 : 0 < Cd) (ε0 : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ, ∀ (m d : Type) [Fintype m] [Fintype d], N ≤ Fintype.card m →
      Fintype.card s ≤ Fintype.card d → (Fintype.card d : ℝ) ≤ Cd * Fintype.card m →
      ∀ Ω : Set (Matrix d s ℝ × Matrix m s ℝ), IsCompact Ω →
        (∀ p ∈ Ω, sqn p.1 ≤ C ^ 2 ∧ sqn p.2 ≤ C ^ 2 * Fintype.card m) →
        rexp (-(κ * Fintype.card m)) ≤
          (gmat m d).real {X | ∃ p ∈ Ω, sqn (X * p.1 - p.2) ≤ κ ^ 2 * Fintype.card m} →
        (two m d s).real {q | ¬∃ p ∈ Ω, ∃ U ∈ contractions m s,
          sqn (aux p.1 U q - p.2) ≤ ε * Fintype.card m} ≤ ε := by
  classical
  have core := fun R : Matrix s s ℝ => common_rotation (Rᵀ * R) R rfl C Cd (e := ε ^ 2 / 8) (by positivity)
  choose κ' κ'0 N' hκ' using core
  obtain ⟨S, hS⟩ : ∃ z : ℝ, z = Fintype.card s := ⟨_, rfl⟩
  have S0 : 0 ≤ S := hS ▸ Nat.cast_nonneg _
  obtain ⟨A, hA⟩ : ∃ z : ℝ, z = 256 * (1 + Cd) := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; positivity
  obtain ⟨B, hB⟩ : ∃ z : ℝ, z = 2 * (S + 1) * (1 + Cd) / ε := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; positivity
  -- the radius around each center
  have rad : ∀ R, ∃ ρ : ℝ, 0 < ρ ∧ A * ρ ^ 2 ≤ κ' R ^ 2 / 4 ∧ 2 * B * ρ ^ 2 ≤ ε / 8 := fun R => by
    have p1 : 0 < min (κ' R ^ 2 / 4 / A) (ε / 8 / (2 * B)) :=
      lt_min (div_pos (div_pos (pow_pos (κ'0 R) 2) (by norm_num)) A0) (by positivity)
    refine ⟨√(min (κ' R ^ 2 / 4 / A) (ε / 8 / (2 * B))), sqrt_pos.2 p1, ?_, ?_⟩
    · rw [sq_sqrt p1.le, mul_comm, ← le_div_iff₀ A0]
      exact min_le_left _ _
    · rw [sq_sqrt p1.le, mul_comm, ← le_div_iff₀ (by positivity)]
      exact min_le_right _ _
  choose ρ ρ0 hρA hρB using rad
  obtain ⟨T, hTs, hT⟩ := (isCompact_roots (s := s) C).elim_nhds_subcover
    (fun R => {R' | sqn (R' - R) < ρ R ^ 2}) fun R _ =>
      (isOpen_lt (continuous_sqn.comp (continuous_id.sub continuous_const)) continuous_const).mem_nhds (by
        change sqn (R - R) < _
        rw [sub_self, sqn_zero]
        exact pow_pos (ρ0 R) 2)
  have cover : ∀ R ∈ roots s C, ∃ R₀ ∈ T, sqn (R - R₀) ≤ ρ R₀ ^ 2 := fun R hR => by
    obtain ⟨R₀, h1, h2⟩ := mem_iUnion₂.1 (hT hR)
    exact ⟨R₀, h1, le_of_lt h2⟩
  have Tn : T.Nonempty := by
    obtain ⟨R₀, h, _⟩ := cover 0 (zero_mem_roots C)
    exact ⟨R₀, h⟩
  -- the smallest tolerance over the centers
  obtain ⟨R₁, hR₁, hmin⟩ := T.exists_min_image κ' Tn
  obtain ⟨κ₀, hκ₀⟩ : ∃ z : ℝ, z = κ' R₁ := ⟨_, rfl⟩
  have κ₀0 : 0 < κ₀ := hκ₀ ▸ κ'0 R₁
  obtain ⟨κ, κ0, N₁, prim⟩ := primary (s := s) C0 (show 0 < κ₀ / 2 by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (max 1 (log (2 * T.card) / κ₀))
  refine ⟨κ, κ0, max (max N₁ N₂) (T.sup N'), fun m d _ _ hm hsd hd Ω hc hΩ hp => ?_⟩
  obtain ⟨M, hM⟩ : ∃ z : ℝ, z = Fintype.card m := ⟨_, rfl⟩
  have m1 : N₁ ≤ Fintype.card m := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have m2 : N₂ ≤ Fintype.card m := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  have m3 : ∀ R ∈ T, N' R ≤ Fintype.card m := fun R hR =>
    (Finset.le_sup hR).trans ((le_max_right _ _).trans hm)
  have M1 : max 1 (log (2 * T.card) / κ₀) ≤ M := hN₂.trans (hM ▸ by exact_mod_cast m2)
  have M0 : 0 < M := lt_of_lt_of_le one_pos ((le_max_left _ _).trans M1)
  have r0 : 0 < √M := sqrt_pos.2 M0
  have dM : (Fintype.card d : ℝ) ≤ Cd * M := hM ▸ hd
  have near := prim m d m1 Ω hc (fun p h => (hΩ p h).1) hp
  obtain ⟨F, F0, iF, mF, hF⟩ := operator_bound m d
  have big : (gmat m d).real {X | A * M ≤ F X} ≤ 1 / 4 := by
    refine (markov F0 iF (by positivity)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    refine mF.trans ?_
    rw [hA, ← hM]
    linarith
  -- the pieces
  let E : Matrix s s ℝ → Set (Matrix m d ℝ) := fun R₀ =>
    {X | ∃ p ∈ cell Ω C (ρ R₀) R₀, sqn (X * p.1 - p.2) ≤ κ' R₀ ^ 2 * Fintype.card m}
  have all : (univ : Set (Matrix m d ℝ)) ⊆ ({X | ¬∃ p ∈ Ω, √(sqn (X * p.1 - p.2)) ≤ κ₀ / 2 * √(Fintype.card m)} ∪
      {X | A * M ≤ F X}) ∪ ⋃ R₀ ∈ T, E R₀ := by
    intro X _
    by_cases h1 : ∃ p ∈ Ω, √(sqn (X * p.1 - p.2)) ≤ κ₀ / 2 * √(Fintype.card m)
    · by_cases h2 : A * M ≤ F X
      · exact .inl (.inr h2)
      · refine .inr ?_
        obtain ⟨⟨Q, Y⟩, hQ, hd⟩ := h1
        obtain ⟨V, hV, eQ⟩ := polar hsd Q
        have rm : rt Q ∈ roots s C := ⟨rt_psd Q, by rw [sqn_rt]; exact (hΩ _ hQ).1⟩
        obtain ⟨R₀, hR₀, hr⟩ := cover _ rm
        refine mem_iUnion₂.2 ⟨R₀, hR₀, (V * R₀, Y), ⟨(V, rt Q, Y), ⟨hV, rm, hr, ?_⟩, rfl⟩, ?_⟩
        · change (V * rt Q, Y) ∈ Ω
          rwa [← eQ]
        · change sqn (X * (V * R₀) - Y) ≤ _
          have e : X * (V * R₀) - Y = (X * Q - Y) + X * (V * (R₀ - rt Q)) := by
            conv_rhs => rw [Matrix.mul_sub, ← eQ, Matrix.mul_sub]
            abel
          have k1 : κ₀ ≤ κ' R₀ := hκ₀ ▸ hmin R₀ hR₀
          have k0 := κ'0 R₀
          have b2 : √(sqn (X * (V * (R₀ - rt Q)))) ≤ κ' R₀ / 2 * √M := by
            rw [← sqrt_sq (show 0 ≤ κ' R₀ / 2 by positivity), ← sqrt_mul (sq_nonneg _)]
            refine sqrt_le_sqrt ((hF s X _).trans ?_)
            rw [frame_sqn hV, sqn_sub_comm]
            calc F X * sqn (rt Q - R₀) ≤ (A * M) * ρ R₀ ^ 2 :=
                  mul_le_mul (not_le.1 h2).le hr (sqn_nonneg _) (by positivity)
              _ = A * ρ R₀ ^ 2 * M := by ring
              _ ≤ κ' R₀ ^ 2 / 4 * M := mul_le_mul_of_nonneg_right (hρA R₀) M0.le
              _ = _ := by ring
          have b3 : √(sqn (X * (V * R₀) - Y)) ≤ κ' R₀ * √M := by
            rw [e]
            refine (sqrt_sqn_add_le _ _).trans ?_
            have b1 : √(sqn (X * Q - Y)) ≤ κ₀ / 2 * √M := by rw [hM]; exact hd
            have := mul_le_mul_of_nonneg_right k1 r0.le
            linarith
          rw [← sq_sqrt (sqn_nonneg (X * (V * R₀) - Y)), ← hM]
          calc _ ≤ (κ' R₀ * √M) ^ 2 := pow_le_pow_left₀ (sqrt_nonneg _) b3 2
            _ = _ := by rw [mul_pow, sq_sqrt M0.le]
    · exact .inl (.inl h1)
  have sum : 1 / 2 ≤ ∑ R₀ ∈ T, (gmat m d).real (E R₀) := by
    have h1 := measureReal_mono (μ := gmat m d) all
    have h2 := (measureReal_union_le (μ := gmat m d) ({X | ¬∃ p ∈ Ω, √(sqn (X * p.1 - p.2)) ≤ κ₀ / 2 * √(Fintype.card m)} ∪
      {X | A * M ≤ F X}) (⋃ R₀ ∈ T, E R₀))
    have h3 := (measureReal_union_le (μ := gmat m d) {X | ¬∃ p ∈ Ω, √(sqn (X * p.1 - p.2)) ≤ κ₀ / 2 * √(Fintype.card m)}
      {X | A * M ≤ F X})
    have h4 := measureReal_biUnion_finset_le (μ := gmat m d) T E
    rw [probReal_univ] at h1
    linarith
  have card0 : (0 : ℝ) < T.card := by exact_mod_cast Tn.card_pos
  obtain ⟨R₀, hR₀, hE⟩ : ∃ R₀ ∈ T, 1 / (2 * T.card) ≤ (gmat m d).real (E R₀) := by
    by_contra! h
    have := Finset.sum_lt_sum_of_nonempty Tn h
    rw [Finset.sum_const, nsmul_eq_mul] at this
    have e : (T.card : ℝ) * (1 / (2 * T.card)) = 1 / 2 := by field_simp
    linarith
  have k1 : κ₀ ≤ κ' R₀ := hκ₀ ▸ hmin R₀ hR₀
  have hprem : rexp (-(κ' R₀ * Fintype.card m)) ≤ (gmat m d).real (E R₀) := by
    refine le_trans ?_ hE
    rw [Real.exp_neg, ← one_div, ← hM]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [← Real.log_le_iff_le_exp (by positivity)]
    have := (le_max_right _ _).trans M1
    rw [div_le_iff₀ κ₀0] at this
    nlinarith
  have cc := isCompact_cell hc C (ρ R₀) R₀
  have cn : (cell Ω C (ρ R₀) R₀).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have e : E R₀ = ∅ := by
      ext X; simp [E, h]
    rw [e, measureReal_empty] at hprem
    exact absurd hprem (not_le.2 (Real.exp_pos _))
  have mean := hκ' R₀ m d (m3 R₀ hR₀) hd (cell Ω C (ρ R₀) R₀) cc cn (cell_gram fun p h => (hΩ p h).2) hprem
  have fit := from_mean R₀ cc cn (a := ε / 4 * M) (by positivity) mean
  have size := two_size m d s (B := B * M) (by positivity)
  have b1 : ε ^ 2 / 8 * Fintype.card m / (ε / 4 * M) = ε / 2 := by
    rw [← hM]; field_simp; norm_num
  have b2 : (Fintype.card m * Fintype.card s + Fintype.card d * Fintype.card s) / (B * M) ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity), ← hM, ← hS, hB]
    have : ε / 2 * (2 * (S + 1) * (1 + Cd) / ε * M) = (S + 1) * (1 + Cd) * M := by field_simp
    rw [this]
    have := mul_le_mul_of_nonneg_right dM S0
    nlinarith [mul_nonneg S0 M0.le, mul_nonneg D0.le M0.le]
  rw [b1] at fit
  refine le_trans (measureReal_mono (s₂ := {q | ¬∃ p ∈ cell Ω C (ρ R₀) R₀, ∃ U ∈ contractions m s,
      sqn (q.1 * R₀ - p.2 - U * q.2ᵀ * p.1) ≤ ε / 4 * M} ∪ {q | B * M ≤ sqn q.1 + sqn q.2}) ?_)
    ((measureReal_union_le _ _).trans (by linarith))
  intro q hq
  by_contra hcon
  rw [mem_union, not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h1 := not_not.1 h1
  have h2 : sqn q.1 + sqn q.2 < B * M := not_le.1 h2
  obtain ⟨_, ⟨⟨V, R, Y⟩, ⟨hV, hR, hr, hmem⟩, rfl⟩, U, hU, hfit⟩ := h1
  refine hq ⟨(V * R, Y), hmem, U, hU, ?_⟩
  change sqn (q.1 * R₀ - Y - U * q.2ᵀ * (V * R₀)) ≤ _ at hfit
  change sqn (q.1 * rt (V * R) - U * q.2ᵀ * (V * R) - Y) ≤ _
  rw [rt_frame hV hR.1]
  have e : q.1 * R - U * q.2ᵀ * (V * R) - Y =
      (q.1 * R₀ - Y - U * q.2ᵀ * (V * R₀)) + (q.1 * (R - R₀) - U * q.2ᵀ * V * (R - R₀)) := by
    simp only [Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [e]
  refine (sqn_add_le _ _).trans ?_
  have h3 : sqn (q.1 * (R - R₀) - U * q.2ᵀ * V * (R - R₀)) ≤ ε / 8 * M := by
    refine (move_root hU hV _).trans ?_
    calc 2 * (sqn q.1 + sqn q.2) * sqn (R - R₀) ≤ 2 * (B * M) * ρ R₀ ^ 2 :=
          mul_le_mul (by linarith) hr (sqn_nonneg _) (by positivity)
      _ = 2 * B * ρ R₀ ^ 2 * M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hρB R₀) M0.le
  rw [← hM]
  nlinarith

end MNL
