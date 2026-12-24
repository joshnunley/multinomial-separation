import Frames

/-! **One rotation for losses.** Every sublevel set of a Lipschitz loss is a compact set of pairs,
so the comparison for pairs gives a comparison of minima. The loss may depend on extra coordinates
in a compact space. -/

open MeasureTheory ProbabilityTheory Matrix Real Set Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {m d s t : Type} [Fintype m] [Fintype d] [Fintype s] [Fintype t] [DecidableEq s]

/-- A loss on a compact space of choices: it is continuous, its weights have size at most `C`, and
it is Lipschitz in the output, relative to the square root of the number of rows. -/
structure Loss (P : Type) [TopologicalSpace P] (Q : P → Matrix d s ℝ) (f : P → Matrix m s ℝ → ℝ) (C : ℝ) : Prop where
  contQ : Continuous Q
  size : ∀ p, sqn (Q p) ≤ C ^ 2
  cont : Continuous fun z : P × Matrix m s ℝ => f z.1 z.2
  lip : ∀ p A B, |f p A - f p B| ≤ C / √(Fintype.card m) * √(sqn (A - B))

namespace Loss
variable {P : Type} [TopologicalSpace P] [CompactSpace P] [Nonempty P] {Q : P → Matrix d s ℝ}
  {f : P → Matrix m s ℝ → ℝ} {C : ℝ} (h : Loss P Q f C)
include h

/-- The value on the primary side. -/
theorem prim_cont : Continuous fun x : Matrix m d ℝ × P => f x.2 (x.1 * Q x.2) :=
  h.cont.comp (f := fun x : Matrix m d ℝ × P => (x.2, x.1 * Q x.2))
    (continuous_snd.prodMk (continuous_fst.matrix_mul (h.contQ.comp continuous_snd)))

theorem prim_conc (C0 : 0 < C) (m0 : 0 < Fintype.card m) :
    Conc (gmat m d) (fun X => ⨅ p, f p (X * Q p)) (C / √(Fintype.card m) * C) := by
  have r0 : 0 < √(Fintype.card m : ℝ) := sqrt_pos.2 (by exact_mod_cast m0)
  refine conc_one (by positivity) fun X Y => inf_close (h.prim_cont.comp (Continuous.prodMk_right X))
    (h.prim_cont.comp (Continuous.prodMk_right Y)) fun p => ?_
  refine (h.lip p _ _).trans ?_
  rw [mul_assoc, ← Matrix.sub_mul]
  exact mul_le_mul_of_nonneg_left (norm_mul_le _ _ C0.le (h.size p)) (by positivity)

theorem aux_cont' : Continuous fun x : (Matrix m s ℝ × Matrix d s ℝ) × (P × frames m s) =>
    f x.2.1 (aux (Q x.2.1) x.2.2.1 x.1) := by
  have h1 : Continuous fun x : (Matrix m s ℝ × Matrix d s ℝ) × (P × frames m s) => aux (Q x.2.1) x.2.2.1 x.1 :=
    aux_cont.comp (f := fun x : (Matrix m s ℝ × Matrix d s ℝ) × (P × frames m s) => (x.1, Q x.2.1, x.2.2.1))
      (continuous_fst.prodMk ((h.contQ.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
  exact h.cont.comp (f := fun x : (Matrix m s ℝ × Matrix d s ℝ) × (P × frames m s) =>
    (x.2.1, aux (Q x.2.1) x.2.2.1 x.1)) ((continuous_fst.comp continuous_snd).prodMk h1)

theorem aux_slice (q : Matrix m s ℝ × Matrix d s ℝ) :
    Continuous fun z : P × frames m s => f z.1 (aux (Q z.1) z.2.1 q) :=
  h.aux_cont'.comp (f := fun z : P × frames m s => (q, z)) (Continuous.prodMk_right q)

theorem aux_conc (C0 : 0 < C) (m0 : 0 < Fintype.card m) (hsm : Fintype.card s ≤ Fintype.card m) :
    Conc (two m d s) (fun q => ⨅ z : P × frames m s, f z.1 (aux (Q z.1) z.2.1 q))
      (C / √(Fintype.card m) * (2 * C)) := by
  have r0 : 0 < √(Fintype.card m : ℝ) := sqrt_pos.2 (by exact_mod_cast m0)
  have : Nonempty (frames m s) := (frames_nonempty hsm).to_subtype
  refine conc_two (by positivity) (fun p q => inf_close (h.aux_slice p) (h.aux_slice q) fun z => ?_)
    (inf_cont (φ := fun (q : Matrix m s ℝ × Matrix d s ℝ) (z : P × frames m s) => f z.1 (aux (Q z.1) z.2.1 q))
      h.aux_cont').measurable
  refine (h.lip _ _ _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (aux_lip C0.le (h.size _) (frames_sub z.2.2) p q) (by positivity)

end Loss

/-- **One rotation for every test, equation (4).** -/
theorem rotate (s : Type) [Fintype s] [DecidableEq s] {C Cd ε : ℝ} (C0 : 0 < C) (D0 : 0 < Cd) (ε0 : 0 < ε) :
    ∃ N : ℕ, ∀ (m d : Type) [Fintype m] [Fintype d], N ≤ Fintype.card m → Fintype.card s ≤ Fintype.card d →
      (Fintype.card d : ℝ) ≤ Cd * Fintype.card m →
      ∀ (P : Type) [TopologicalSpace P] [CompactSpace P] [Nonempty P] (Q : P → Matrix d s ℝ)
        (f : P → Matrix m s ℝ → ℝ), Loss P Q f C →
        ∫ q, (⨅ z : P × frames m s, f z.1 (aux (Q z.1) z.2.1 q)) ∂(two m d s) ≤
          ∫ X, (⨅ p, f p (X * Q p)) ∂(gmat m d) + ε := by
  obtain ⟨A, hA⟩ : ∃ z : ℝ, z = 256 * (1 + Cd) := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; positivity
  obtain ⟨C', hC'⟩ : ∃ z : ℝ, z = (1 + A) * C := ⟨_, rfl⟩
  have C'0 : 0 < C' := by rw [hC']; positivity
  have CC : C ≤ C' := by rw [hC']; nlinarith
  have CA : A * C ^ 2 ≤ C' ^ 2 := by rw [hC']; nlinarith [mul_pos A0 (pow_pos C0 2), pow_pos A0 2, pow_pos C0 2]
  obtain ⟨e, he⟩ : ∃ z : ℝ, z = min (1 / 2) ((ε / (4 * C)) ^ 2) := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  have e1 : e ≤ 1 / 2 := he ▸ min_le_left _ _
  have e2 : C * √e ≤ ε / 4 := by
    have h1 : √e ≤ ε / (4 * C) := by
      rw [← sqrt_sq (show 0 ≤ ε / (4 * C) by positivity)]
      exact sqrt_le_sqrt (he ▸ min_le_right _ _)
    calc C * √e ≤ C * (ε / (4 * C)) := mul_le_mul_of_nonneg_left h1 C0.le
      _ = _ := by field_simp
  obtain ⟨κ, κ0, N₁, hN₁⟩ := pair_frame s C'0 D0 e0
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (max (max 1 (1 / κ)) ((16 * C ^ 2 / ε) ^ 2))
  refine ⟨max (max N₁ N₂) (Fintype.card s), fun m d _ _ hm hsd hd P _ _ _ Q f h => ?_⟩
  have hsm : Fintype.card s ≤ Fintype.card m := (le_max_right _ _).trans hm
  have hm1 : N₁ ≤ Fintype.card m := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have hm2 : N₂ ≤ Fintype.card m := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  obtain ⟨M, hM⟩ : ∃ z : ℝ, z = Fintype.card m := ⟨_, rfl⟩
  have M1 := hN₂.trans (show (N₂ : ℝ) ≤ M from hM ▸ by exact_mod_cast hm2)
  have Ma : 1 ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans M1)
  have Mb : 1 / κ ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans M1)
  have Mc : (16 * C ^ 2 / ε) ^ 2 ≤ M := (le_max_right _ _).trans M1
  have M0 : 0 < M := lt_of_lt_of_le one_pos Ma
  have r0 : 0 < √M := sqrt_pos.2 M0
  have rc : 16 * C ^ 2 / √M ≤ ε := by
    rw [div_le_iff₀ r0, mul_comm ε, ← div_le_iff₀ ε0, ← sqrt_sq (show 0 ≤ 16 * C ^ 2 / ε by positivity)]
    exact sqrt_le_sqrt Mc
  have m0 : 0 < Fintype.card m := by
    have : (0 : ℝ) < Fintype.card m := hM ▸ M0
    exact_mod_cast this
  have : Nonempty (frames m s) := (frames_nonempty hsm).to_subtype
  have c1 := h.prim_conc C0 m0
  have c2 := h.aux_conc C0 m0 hsm
  obtain ⟨a, ha⟩ : ∃ z : ℝ, z = ∫ X, (⨅ p, f p (X * Q p)) ∂(gmat m d) := ⟨_, rfl⟩
  rw [← ha]
  -- the compact set of pairs with a small loss
  let S : Set (P × Matrix m s ℝ) := {z | f z.1 z.2 ≤ a + ε / 4 ∧ sqn z.2 ≤ C' ^ 2 * M}
  have cS : IsCompact S := by
    have box : IsCompact {Y : Matrix m s ℝ | sqn Y ≤ C' ^ 2 * M} :=
      compact_sqn (isClosed_le continuous_sqn continuous_const) fun _ h => h
    refine (isCompact_univ.prod box).of_isClosed_subset ((isClosed_le h.cont continuous_const).inter
      (isClosed_le (continuous_sqn.comp continuous_snd) continuous_const)) fun z hz => ⟨mem_univ _, hz.2⟩
  let Ω : Set (Matrix d s ℝ × Matrix m s ℝ) := (fun z : P × Matrix m s ℝ => (Q z.1, z.2)) '' S
  have cΩ : IsCompact Ω := cS.image ((h.contQ.comp continuous_fst).prodMk continuous_snd)
  have bΩ : ∀ p ∈ Ω, sqn p.1 ≤ C' ^ 2 ∧ sqn p.2 ≤ C' ^ 2 * Fintype.card m := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨(h.size _).trans (pow_le_pow_left₀ C0.le CC 2), hM ▸ hz.2⟩
  obtain ⟨F, F0, iF, mF, hF⟩ := operator_bound m d
  have prem : rexp (-(κ * Fintype.card m)) ≤
      (gmat m d).real {X | ∃ p ∈ Ω, sqn (X * p.1 - p.2) ≤ κ ^ 2 * Fintype.card m} := by
    have big : (gmat m d).real {X | A * M ≤ F X} ≤ 1 / 4 := by
      refine (markov F0 iF (by positivity)).trans ?_
      rw [div_le_iff₀ (by positivity)]
      refine mF.trans ?_
      rw [hA, ← hM]
      have : (Fintype.card d : ℝ) ≤ Cd * M := hM ▸ hd
      linarith
    have hi : (gmat m d).real {X | ∫ x, (⨅ p, f p (x * Q p)) ∂(gmat m d) + ε / 4 ≤ ⨅ p, f p (X * Q p)} ≤ 1 / 4 := by
      refine (c1.high (t := ε / 4) (by positivity)).trans ?_
      rw [div_le_iff₀ (by positivity), ← hM]
      have e3 : C / √M * C = C ^ 2 / √M := by ring
      have e4 : C ^ 2 / √M ≤ ε / 16 := by
        have : 16 * C ^ 2 / √M = 16 * (C ^ 2 / √M) := by ring
        linarith
      rw [e3]
      have := pow_le_pow_left₀ (show 0 ≤ C ^ 2 / √M by positivity) e4 2
      nlinarith
    have cov : (univ : Set (Matrix m d ℝ)) ⊆ {X | ∃ p ∈ Ω, sqn (X * p.1 - p.2) ≤ κ ^ 2 * Fintype.card m} ∪
        ({X | A * M ≤ F X} ∪ {X | ∫ x, (⨅ p, f p (x * Q p)) ∂(gmat m d) + ε / 4 ≤ ⨅ p, f p (X * Q p)}) := by
      intro X _
      by_cases h1 : A * M ≤ F X
      · exact .inr (.inl h1)
      by_cases h2 : ∫ x, (⨅ p, f p (x * Q p)) ∂(gmat m d) + ε / 4 ≤ ⨅ p, f p (X * Q p)
      · exact .inr (.inr h2)
      refine .inl ?_
      obtain ⟨p, hp⟩ := inf_att (h.prim_cont.comp (Continuous.prodMk_right X))
      have hp : f p (X * Q p) = ⨅ p, f p (X * Q p) := hp
      refine ⟨(Q p, X * Q p), ⟨(p, X * Q p), ⟨?_, ?_⟩, rfl⟩, ?_⟩
      · change f p (X * Q p) ≤ a + ε / 4
        rw [hp, ha]
        exact (not_le.1 h2).le
      · refine (hF s X _).trans ?_
        calc F X * sqn (Q p) ≤ A * M * C ^ 2 :=
              mul_le_mul (not_le.1 h1).le (h.size p) (sqn_nonneg _) (by positivity)
          _ = A * C ^ 2 * M := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right CA M0.le
      · change sqn (X * Q p - X * Q p) ≤ _
        rw [sub_self, sqn_zero]
        positivity
    have h1 := measureReal_mono (μ := gmat m d) cov
    rw [probReal_univ] at h1
    have h2 := h1.trans (measureReal_union_le _ _)
    have h3 := measureReal_union_le (μ := gmat m d) {X | A * M ≤ F X}
      {X | ∫ x, (⨅ p, f p (x * Q p)) ∂(gmat m d) + ε / 4 ≤ ⨅ p, f p (X * Q p)}
    have h4 : rexp (-(κ * Fintype.card m)) ≤ 1 / 2 := by
      rw [← hM]
      have : 1 ≤ κ * M := by
        rw [div_le_iff₀ κ0] at Mb
        linarith
      refine (Real.exp_le_exp.2 (neg_le_neg this)).trans ?_
      have := Real.exp_one_gt_d9
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le two_pos (by linarith)
    linarith
  have fit := hN₁ m d hm1 hsm hsd hd Ω cΩ bΩ prem
  have cg : Continuous fun q : Matrix m s ℝ × Matrix d s ℝ => ⨅ z : P × frames m s, f z.1 (aux (Q z.1) z.2.1 q) :=
    inf_cont (φ := fun (q : Matrix m s ℝ × Matrix d s ℝ) (z : P × frames m s) => f z.1 (aux (Q z.1) z.2.1 q)) h.aux_cont'
  have low := c2.low {q | ⨅ z : P × frames m s, f z.1 (aux (Q z.1) z.2.1 q) ≤ a + ε / 2} (a + ε / 2) 1
    (isClosed_le cg continuous_const).measurableSet one_pos (fun _ h => h) (by
      have sub : {q : Matrix m s ℝ × Matrix d s ℝ | ⨅ z : P × frames m s, f z.1 (aux (Q z.1) z.2.1 q) ≤ a + ε / 2}ᶜ ⊆
          {q | ¬∃ p ∈ Ω, ∃ U ∈ frames m s, sqn (aux p.1 U q - p.2) ≤ e * Fintype.card m} := by
        rintro q hq ⟨_, ⟨⟨p, Y⟩, hz, rfl⟩, U, hU, hfit⟩
        refine hq ?_
        change (⨅ z : P × frames m s, f z.1 (aux (Q z.1) z.2.1 q)) ≤ a + ε / 2
        refine (inf_le (h.aux_slice q) (p, ⟨U, hU⟩)).trans ?_
        change f p (aux (Q p) U q) ≤ _
        have h1 := (abs_le.1 (h.lip p (aux (Q p) U q) Y)).2
        have h2 : f p Y ≤ a + ε / 4 := hz.1
        have h3 : C / √(Fintype.card m) * √(sqn (aux (Q p) U q - Y)) ≤ C * √e := by
          rw [← hM] at hfit ⊢
          have := sqrt_le_sqrt hfit
          rw [sqrt_mul e0.le] at this
          calc _ ≤ C / √M * (√e * √M) := mul_le_mul_of_nonneg_left this (by positivity)
            _ = _ := by field_simp
        linarith
      have h1 := (measureReal_mono sub).trans fit
      rw [probReal_compl_eq_one_sub (isClosed_le cg continuous_const).measurableSet] at h1
      have h2 : rexp (-1) ≤ 1 / 2 := by
        have := Real.exp_one_gt_d9
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le two_pos (by linarith)
      linarith)
  refine low.trans ?_
  rw [sqrt_one, ← hM]
  have e3 : 3 * (C / √M * (2 * C)) * 1 = 6 * (C ^ 2 / √M) := by ring
  have e4 : 16 * C ^ 2 / √M = 16 * (C ^ 2 / √M) := by ring
  rw [e3]
  have : 0 ≤ C ^ 2 / √M := by positivity
  linarith

end MNL
