import Levels

/-! **The hierarchy of thresholds**: the identities `0 < δ₀ = min τ_ij` and `max τ_ij = δ_all ≤ 1/2`, and the partition into inseparable groups. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ}

/-- **Weak witnesses need a positive ratio.** -/
theorem Weak.not_zero (hρ : Model ρ o) : ¬Weak ρ 0 A L := fun h => by
  obtain ⟨i, j, c⟩ := h.noisy hρ
  have ij : i ≠ j := fun hc => by
    rw [hc] at c; unfold diff at c; rw [sub_self, zero_dotProduct] at c; exact lt_irrefl _ c
  obtain ⟨r, h1, h2⟩ := h.pass
  have b := h1.2.budget (diff i j)
  rw [zero_mul] at b
  have i1 : Integrable (fun ω => (diff i j ⬝ᵥ r (seen A ω)) ^ 2) (base κ ρ) := (dot_memLp h1.2.sq _).integrable_sq
  have z := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) i1).1 (le_antisymm b (integral_nonneg fun _ => sq_nonneg _))
  obtain ⟨q, hq⟩ : ∃ q, q = -(root A *ᵥ diff i j) := ⟨_, rfl⟩
  have q0 : q ≠ 0 := fun hc => by
    rw [← root_len h1.2.psd] at c
    have : root A *ᵥ diff i j = 0 := by rw [hq, neg_eq_zero] at hc; exact hc
    rw [this] at c
    exact c.ne' (zero_dotProduct _)
  have k : ∀ᵐ ω ∂(base κ ρ), ω.2.2 = i → q ⬝ᵥ ω.1 ≤ (L *ᵥ diff i j) ⬝ᵥ ω.2.1 := by
    filter_upwards [h2, z] with ω a1 a2 hi
    have a2 : diff i j ⬝ᵥ r (seen A ω) = 0 := pow_eq_zero_iff two_ne_zero |>.1 a2
    have a3 : 0 ≤ out A L r ω ω.2.2 - out A L r ω j := a1 j (by rw [hi]; exact Ne.symm ij)
    rw [hi, ← diff_dot] at a3
    have e3 : diff i j ⬝ᵥ root A *ᵥ ω.1 = (root A *ᵥ diff i j) ⬝ᵥ ω.1 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, root_symm]
    have e4 : diff i j ⬝ᵥ Lᵀ *ᵥ ω.2.1 = (L *ᵥ diff i j) ⬝ᵥ ω.2.1 := by rw [dotProduct_mulVec, vecMul_transpose]
    unfold out at a3
    rw [dotProduct_add, dotProduct_add, a2, e3, e4, add_zero] at a3
    rw [hq, neg_dotProduct]
    linarith
  have k2 : ∀ᵐ x ∂(ρ.prod (gv κ)), x.1.2 = i → q ⬝ᵥ x.2 ≤ (L *ᵥ diff i j) ⬝ᵥ x.1.1 :=
    (Measure.measurePreserving_swap (μ := ρ) (ν := gv κ)).quasiMeasurePreserving.ae k
  have k3 := Measure.ae_ae_of_ae_prod k2
  have lp := hρ.label_pos i
  obtain ⟨b, b1, b2⟩ : ∃ b : Row η κ, b.2 = i ∧ ∀ᵐ w ∂(gv κ), b.2 = i → q ⬝ᵥ w ≤ (L *ᵥ diff i j) ⬝ᵥ b.1 := by
    by_contra hn
    have : ρ {b : Row η κ | b.2 = i} = 0 := measure_mono_null (fun b hb hc => hn ⟨b, hb, hc⟩) (ae_iff.1 k3)
    rw [measureReal_def, this, ENNReal.toReal_zero] at lp
    exact lt_irrefl _ lp
  exact unbounded q0 _ (b2.mono fun w hw => hw b1)

/-- **The threshold of weak separation is positive.** -/
theorem weakThr_pos (hρ : Model ρ o) (hκ : 2 ≤ Fintype.card κ) : 0 < weakThr ρ := by
  refine lt_of_le_of_ne (Real.sInf_nonneg fun _ h => h.1.le) fun h0 => ?_
  have ne : {δ | 0 < δ ∧ ∃ A L, Weak ρ δ A L}.Nonempty := by
    obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.1 (by omega : 1 < Fintype.card κ)
    obtain ⟨δ, d0, A, L, w, -⟩ := pair_nonempty hρ hij
    exact ⟨δ, d0, A, L, w⟩
  have pick : ∀ n : ℕ, ∃ δ, 0 < δ ∧ δ < 1 / ((n : ℝ) + 1) ∧ ∃ A L, Weak ρ δ A L := fun n => by
    obtain ⟨δ, ⟨d0, w⟩, dd⟩ := exists_lt_of_csInf_lt ne (show sInf {δ | 0 < δ ∧ ∃ A L, Weak ρ δ A L} < 1 / ((n : ℝ) + 1) by
      change weakThr ρ < _; rw [← h0]; positivity)
    exact ⟨δ, d0, dd, w⟩
  choose d d0 d1 An Ln w using pick
  have hd : Tendsto d atTop (𝓝 0) := squeeze_zero (fun n => (d0 n).le) (fun n => (d1 n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, A, L, -, lA, lL, fA, fL, p⟩ := Passes.extract (o := none) (m := even κ 0) (c := 1) ⟨hρ.two, hρ.gram, hρ.overlap, hρ.sign, fun i hi => by simp at hi⟩ (fun n => (w n).pass) (fun n => (w n).flatA) (fun n => (w n).flatL)
    (fun n => by
      have e : cost none (An n) (Ln n) = (An n).trace + sqn (Ln n) := by
        unfold cost pen
        congr 2
      rw [e, (w n).unit]) (fun n => (d0 n).le) hd fun i j => tendsto_const_nhds
  have ct : Continuous fun M : Matrix κ κ ℝ => M.trace := by unfold Matrix.trace; fun_prop
  have lim := ((ct.tendsto A).comp lA).add ((continuous_sqn.tendsto L).comp lL)
  have one : A.trace + sqn L = 1 := tendsto_nhds_unique lim ((tendsto_congr fun n => (w (φ n)).unit).2 tendsto_const_nhds)
  exact Weak.not_zero hρ ⟨fA, fL, p, one⟩

/-- Separating the finest partition is separating all classes. -/
theorem splitThr_bot : splitThr ρ ⊥ = allThr ρ := by
  have e : ∀ δ, Parted ρ δ ⊥ ↔ ∃ A L, Flat A ∧ Flat L ∧ Passes ρ δ (even κ 1) A L := fun δ => by
    have g : glue (⊥ : Setoid κ) 1 = wedge (even κ 1) := by
      funext l; ext y
      refine forall_congr' fun j => ⟨fun h hj => h.2 hj, fun h => ⟨fun hj => ?_, fun hj => h hj⟩⟩
      have hj : j = l := hj
      rw [hj]
    constructor
    · rintro ⟨A, L, h⟩
      rw [g] at h
      obtain ⟨A2, L2, h1, h2, h3, -⟩ := (show Passes ρ δ (even κ 1) A L from h).flat (o := none)
      exact ⟨A2, L2, h1, h2, h3⟩
    · rintro ⟨A, L, -, -, h⟩
      exact ⟨A, L, by rw [g]; exact h⟩
  have a : ∀ δ, 0 < δ → (splitThr ρ ⊥ < δ ↔ allThr ρ < δ) := fun δ d0 => by
    rw [← splits_above d0, e, ← worth_finite (o := none), finite_above d0 ⟨4, by norm_num, (e 4).1 splits_four⟩]
  have n1 : 0 ≤ splitThr ρ ⊥ := splitThr_nonneg
  have n2 : 0 ≤ allThr ρ := Real.sInf_nonneg fun _ h => h.1.le
  refine le_antisymm (le_of_forall_gt fun μ hμ => (a μ (n2.trans_lt hμ)).2 hμ) (le_of_forall_gt fun μ hμ => (a μ (n1.trans_lt hμ)).1 hμ)

theorem root_zero' {s : Type} [Fintype s] [DecidableEq s] (x : s → ℝ) : root (0 : Matrix s s ℝ) *ᵥ x = 0 := by
  have := root_len (A := (0 : Matrix s s ℝ)) PosSemidef.zero x
  rw [zero_mulVec, dotProduct_zero] at this
  exact dotProduct_self_eq_zero.1 this

/-- The one-group partition has the zero witness. -/
theorem splits_top : Parted ρ δ (⊤ : Setoid κ) := by
  refine ⟨0, 0, fun _ => 0, ⟨measurable_const, PosSemidef.zero, (mulVec_cont _).measurable.comp measurable_fst, measurable_snd, measurable_const, (MNL.seen_law ρ 0).map_eq, MemLp.zero, fun v => ?_⟩,
    Eventually.of_forall fun ω j => ⟨fun _ => ?_, fun h => absurd trivial h⟩⟩
  · change ∫ _, (v ⬝ᵥ (0 : κ → ℝ)) ^ 2 ∂(base κ ρ) ≤ _
    rw [zero_mulVec, dotProduct_zero, mul_zero, integral_const, zero_pow two_ne_zero, smul_zero]
  · change (root (0 : Matrix κ κ ℝ) *ᵥ ω.1 + (0 : Matrix η κ ℝ)ᵀ *ᵥ ω.2.1 + 0) j = (root (0 : Matrix κ κ ℝ) *ᵥ ω.1 + (0 : Matrix η κ ℝ)ᵀ *ᵥ ω.2.1 + 0) ω.2.2
    rw [root_zero', transpose_zero, zero_mulVec, add_zero, add_zero]; rfl

/-- Finitely many partitions with a witness have a common refinement with a witness. -/
theorem splits_all (δ0 : 0 < δ) {S : Set (Setoid κ)} (h : ∀ π ∈ S, Parted ρ δ π) : Parted ρ δ (sInf S) := by
  have fin : S.Finite := Set.toFinite S
  induction S, fin using Set.Finite.induction_on with
  | empty => rw [sInf_empty]; exact splits_top
  | insert _ _ ih => rw [sInf_insert]; exact (h _ (mem_insert _ _)).inf δ0 (ih fun π hπ => h π (mem_insert_of_mem _ hπ))

/-- **The threshold for all classes is the largest pair threshold.** -/
theorem allThr_max (hρ : Model ρ o) (hκ : 2 ≤ Fintype.card κ) : (∀ i j : κ, i ≠ j → pairThr ρ i j ≤ allThr ρ) ∧ ∃ i j : κ, i ≠ j ∧ pairThr ρ i j = allThr ρ := by
  have a1 : ∀ i j : κ, i ≠ j → pairThr ρ i j ≤ allThr ρ := fun i j hij => by rw [← splitThr_bot]; exact pairThr_le hρ hij
  obtain ⟨i₀, j₀, h₀⟩ := Fintype.one_lt_card_iff.1 (by omega : 1 < Fintype.card κ)
  have ne : Nonempty {p : κ × κ // p.1 ≠ p.2} := ⟨⟨(i₀, j₀), h₀⟩⟩
  obtain ⟨p, hp⟩ := Finite.exists_max fun p : {p : κ × κ // p.1 ≠ p.2} => pairThr ρ p.1.1 p.1.2
  refine ⟨a1, p.1.1, p.1.2, p.2, le_antisymm (a1 _ _ p.2) (le_of_forall_gt fun μ hμ => ?_)⟩
  have m0 : 0 < μ := lt_of_le_of_lt (Real.sInf_nonneg fun _ h => h.1.le) hμ
  have pick : ∀ i j : κ, i ≠ j → ∃ π : Setoid κ, ¬π i j ∧ Parted ρ μ π := fun i j hij => by
    obtain ⟨π, p1, p2⟩ := pairThr_min hρ hij
    exact ⟨π, p1, (splits_above m0).2 (p2.trans_lt ((hp ⟨(i, j), hij⟩).trans_lt hμ))⟩
  have s := splits_all m0 (S := {π | Parted ρ μ π}) fun π h => h
  have b : sInf {π | Parted ρ μ π} = (⊥ : Setoid κ) := by
    refine le_bot_iff.1 fun i j h => ?_
    by_contra hij
    obtain ⟨π, p1, p2⟩ := pick i j hij
    exact p1 ((sInf_le p2 : sInf {π | Parted ρ μ π} ≤ π) h)
  rw [b] at s
  rw [← splitThr_bot]
  exact (splits_above m0).1 s

end MNL
