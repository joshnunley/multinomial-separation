import Vertex
import Extend

/-! **The thresholds of the pairs of labels** and the identities between them. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ}

/-- The normalized pairs `(A, L)` that pass the test at margin zero, the paper's `𝒲_δ`. Every mark counts in the normalization. -/
structure Weak (ρ : Measure (Row η κ)) (δ : ℝ) (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) : Prop where
  flatA : Flat A
  flatL : Flat L
  pass : Passes ρ δ (even κ 0) A L
  unit : A.trace + sqn L = 1

/-- The threshold `τ_ij` of a pair of labels. -/
def pairThr (ρ : Measure (Row η κ)) (i j : κ) : ℝ := sInf {δ | 0 < δ ∧ ∃ A L, Weak ρ δ A L ∧ 0 < diff i j ⬝ᵥ A *ᵥ diff i j}

/-- The threshold `δ₀` of weak separation. -/
def weakThr (ρ : Measure (Row η κ)) : ℝ := sInf {δ | 0 < δ ∧ ∃ A L, Weak ρ δ A L}

/-- **The noise of a normalized weak witness does not vanish.** -/
theorem Weak.noisy (hρ : Model ρ o) (h : Weak ρ δ A L) : ∃ i j, 0 < diff i j ⬝ᵥ A *ᵥ diff i j := by
  by_contra hn
  push Not at hn
  have ps := h.pass.psd
  have z : ∀ i j, diff i j ⬝ᵥ A *ᵥ diff i j = 0 := fun i j => le_antisymm (hn i j) (quad_nonneg ps _)
  have hm : Meets ρ δ (wedge (even κ 0)) A L := h.pass
  have ne : Nonempty κ := by
    obtain ⟨b⟩ := nonempty_of_isProbabilityMeasure ρ
    exact ⟨b.2⟩
  have rA : A = 0 := by
    have e : ∀ i j, root A *ᵥ diff i j = 0 := fun i j => by
      have := root_len ps (diff i j)
      rw [z] at this
      exact dotProduct_self_eq_zero.1 this
    have e2 : ∀ i j, A *ᵥ diff i j = 0 := fun i j => by rw [← root_sq ps, ← mulVec_mulVec, e, mulVec_zero]
    have e3 : ∀ k i j, A k i = A k j := fun k i j => by
      have := congrFun (e2 i j) k
      unfold diff at this
      rw [mulVec_sub, mulVec_single_one, mulVec_single_one] at this
      have this : A k i - A k j = 0 := this
      linarith
    ext k i
    have s := h.flatA.sum k
    rw [Finset.sum_congr rfl fun j _ => e3 k j i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at s
    exact (mul_eq_zero.1 s).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have rL : L = 0 := by
    have e : ∀ i j, L *ᵥ diff i j = 0 := fun i j => by
      by_cases ij : i = j
      · rw [ij]; unfold diff; rw [sub_self, mulVec_zero]
      have a1 := hm.marks hρ (i := i) (j := j) (t := 0) (z i j) fun y hy => hy j (Ne.symm ij)
      have a2 := hm.marks hρ (i := j) (j := i) (t := 0) (z j i) fun y hy => hy i ij
      by_contra hc
      refine (hρ.gram _ hc).ne' ?_
      rw [integral_eq_zero_of_ae]
      filter_upwards [a1, a2] with b b1 b2
      have : diff j i = -diff i j := by unfold diff; rw [neg_sub]
      rw [this, mulVec_neg, neg_dotProduct] at b2
      have : (L *ᵥ diff i j) ⬝ᵥ b.1 = 0 := by linarith
      rw [this]; norm_num
    have e3 : ∀ k i j, L k i = L k j := fun k i j => by
      have := congrFun (e i j) k
      unfold diff at this
      rw [mulVec_sub, mulVec_single_one, mulVec_single_one] at this
      have this : L k i - L k j = 0 := this
      linarith
    ext k i
    have s := h.flatL.sum k
    rw [Finset.sum_congr rfl fun j _ => e3 k j i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at s
    exact (mul_eq_zero.1 s).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have := h.unit
  have z0 : sqn (0 : Matrix η κ ℝ) = 0 := by simp [sqn]
  rw [rA, rL, trace_zero, z0, add_zero] at this
  exact zero_ne_one this

/-- A nonzero flat weak witness can be normalized. -/
theorem Weak.of (h : Passes ρ δ (even κ 0) A L) (fA : Flat A) (fL : Flat L) (h0 : 0 < A.trace + sqn L) :
    ∃ c : ℝ, 0 < c ∧ Weak ρ δ (c ^ 2 • A) (c • L) := by
  obtain ⟨c, hc⟩ : ∃ c, c = (√(A.trace + sqn L))⁻¹ := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; exact inv_pos.2 (Real.sqrt_pos.2 h0)
  refine ⟨c, c0, ?_, fL.smul c, ?_, ?_⟩
  · exact fA.smul _
  · have := h.scale c0.le
    have e : (fun i j => c * even κ 0 i j) = even κ 0 := by funext i j; exact mul_zero c
    rwa [e] at this
  · rw [trace_smul, sqn_smul, smul_eq_mul, ← mul_add, hc, inv_pow, Real.sq_sqrt h0.le, inv_mul_cancel₀ h0.ne']

/-- **A partition that separates two labels gives a weak witness with a noise contrast.** -/
theorem Parted.weak (hρ : Model ρ o) {π : Setoid κ} (h : Parted ρ δ π) {i j : κ} (hij : ¬π i j) : ∃ A L, Weak ρ δ A L ∧ 0 < diff i j ⬝ᵥ A *ᵥ diff i j := by
  obtain ⟨A, L, h⟩ := h
  obtain ⟨A', L', f1, f2, h', -⟩ := h.center (o := none) (glue_closed _ _) (glue_convex _ _) (glue_gappy _ _)
  have c := h'.contrast hρ (i := i) (j := j) one_pos (fun y hy => (hy j).2 fun hc => hij (π.symm hc)) fun y hy => (hy i).2 hij
  have p : Passes ρ δ (even κ 0) A' L' := by
    obtain ⟨r, h1, h2⟩ := h'
    refine ⟨r, h1, h2.mono fun ω hω k hk => ?_⟩
    change (0 : ℝ) ≤ out A' L' r ω ω.2.2 - out A' L' r ω k
    by_cases hc : π k ω.2.2
    · rw [(hω k).1 hc, sub_self]
    · exact zero_le_one.trans ((hω k).2 hc)
  have t0 : 0 < A'.trace := by
    refine lt_of_le_of_ne p.psd.trace_nonneg fun h0 => ?_
    rw [p.psd.trace_eq_zero_iff.1 h0.symm, zero_mulVec, dotProduct_zero] at c
    exact lt_irrefl _ c
  obtain ⟨s, s0, w⟩ := Weak.of p f1 f2 (add_pos_of_pos_of_nonneg t0 (sqn_nonneg _))
  refine ⟨_, _, w, ?_⟩
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos (pow_pos s0 2) c

theorem pair_bdd (i j : κ) : BddBelow {δ | 0 < δ ∧ ∃ A L, Weak ρ δ A L ∧ 0 < diff i j ⬝ᵥ A *ᵥ diff i j} := ⟨0, fun _ h => h.1.le⟩
theorem weak_bdd : BddBelow {δ | 0 < δ ∧ ∃ A L, Weak ρ δ A L} := ⟨0, fun _ h => h.1.le⟩

theorem pairThr_le (hρ : Model ρ o) {π : Setoid κ} {i j : κ} (hij : ¬π i j) : pairThr ρ i j ≤ splitThr ρ π :=
  le_of_forall_gt fun μ hμ => by
    obtain ⟨l, l1, l2⟩ := exists_between hμ
    have l0 : 0 < l := splitThr_nonneg.trans_lt l1
    exact (csInf_le (pair_bdd i j) ⟨l0, ((splits_above l0).2 l1).weak hρ hij⟩).trans_lt l2

/-- The partitions that separate two labels. -/
def Parts (i j : κ) : Type := {π : Setoid κ // ¬π i j}

instance : Finite (Setoid κ) := Finite.of_injective (fun π : Setoid κ => fun i j => π i j) fun _ _ h => Setoid.ext fun i j => iff_of_eq (congrFun (congrFun h i) j)

instance (i j : κ) : Finite (Parts i j) := inferInstanceAs (Finite {π : Setoid κ // ¬π i j})

theorem pair_nonempty (hρ : Model ρ o) {i j : κ} (hij : i ≠ j) : {δ | 0 < δ ∧ ∃ A L, Weak ρ δ A L ∧ 0 < diff i j ⬝ᵥ A *ᵥ diff i j}.Nonempty :=
  ⟨4, by norm_num, (splits_four (π := ⊥)).weak hρ hij⟩

/-- **The threshold of a pair is the least threshold of a partition that separates it.** -/
theorem pairThr_min (hρ : Model ρ o) {i j : κ} (hij : i ≠ j) : ∃ π : Setoid κ, ¬π i j ∧ splitThr ρ π = pairThr ρ i j := by
  have ne : Nonempty (Parts i j) := ⟨⟨⊥, hij⟩⟩
  obtain ⟨π, hπ⟩ := Finite.exists_min fun π : Parts i j => splitThr ρ π.1
  refine ⟨π.1, π.2, le_antisymm (le_csInf (pair_nonempty hρ hij) fun δ h => ?_) (pairThr_le hρ π.2)⟩
  obtain ⟨d0, A, L, w, c⟩ := h
  obtain ⟨π', p1, p2⟩ := pair_split hρ d0.le w.pass c
  exact (hπ ⟨π', p1⟩).trans p2

/-- **The threshold of weak separation is the least pair threshold.** -/
theorem weakThr_min (hρ : Model ρ o) (hκ : 2 ≤ Fintype.card κ) : (∀ i j : κ, i ≠ j → weakThr ρ ≤ pairThr ρ i j) ∧ ∃ i j : κ, i ≠ j ∧ pairThr ρ i j = weakThr ρ := by
  have a1 : ∀ i j : κ, i ≠ j → weakThr ρ ≤ pairThr ρ i j := fun i j hij => le_csInf (pair_nonempty hρ hij) fun δ ⟨d0, A, L, w, _⟩ => csInf_le weak_bdd ⟨d0, A, L, w⟩
  obtain ⟨i₀, j₀, h₀⟩ := Fintype.one_lt_card_iff.1 (by omega : 1 < Fintype.card κ)
  have ne : Nonempty {p : κ × κ // p.1 ≠ p.2} := ⟨⟨(i₀, j₀), h₀⟩⟩
  obtain ⟨p, hp⟩ := Finite.exists_min fun p : {p : κ × κ // p.1 ≠ p.2} => pairThr ρ p.1.1 p.1.2
  refine ⟨a1, p.1.1, p.1.2, p.2, le_antisymm (le_csInf ?_ fun δ h => ?_) (a1 _ _ p.2)⟩
  · obtain ⟨δ, d0, A, L, w, -⟩ := pair_nonempty hρ h₀
    exact ⟨δ, d0, A, L, w⟩
  · obtain ⟨d0, A, L, w⟩ := h
    obtain ⟨i, j, c⟩ := w.noisy hρ
    have ij : i ≠ j := fun hc => by
      rw [hc] at c; unfold diff at c; rw [sub_self, zero_dotProduct] at c; exact lt_irrefl _ c
    exact (hp ⟨(i, j), ij⟩).trans (csInf_le (pair_bdd i j) ⟨d0, A, L, w, c⟩)

/-- **The common refinement of two partitions** has a witness where both have one. -/
theorem Parted.inf (δ0 : 0 < δ) {π₁ π₂ : Setoid κ} (h₁ : Parted ρ δ π₁) (h₂ : Parted ρ δ π₂) : Parted ρ δ (π₁ ⊓ π₂) := by
  obtain ⟨A₁, L₁, h₁⟩ := h₁
  obtain ⟨A₂, L₂, h₂⟩ := h₂
  obtain ⟨A, h, -⟩ := h₁.join δ0 (glue_closed _ _) (glue_convex _ _) h₂ (K := glue (π₁ ⊓ π₂) (1 / 2)) (a := 1 / 2) (b := 1 / 2) (by norm_num) (fun l y₁ m₁ y₂ m₂ j => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨fun hj => by rw [(m₁ j).1 hj.1, (m₂ j).1 hj.2], fun hj => ?_⟩
    have g : ∀ {π : Setoid κ} {y : κ → ℝ}, y ∈ glue π 1 l → 0 ≤ y l - y j := fun {π y} m => by
      by_cases hc : π j l
      · rw [(m j).1 hc, sub_self]
      · exact zero_le_one.trans ((m j).2 hc)
    have g1 := g m₁
    have g2 := g m₂
    by_cases hc : π₁ j l
    · have := (m₂ j).2 fun hc' => hj ⟨hc, hc'⟩
      linarith
    · have := (m₁ j).2 hc
      linarith) (by norm_num) (by norm_num)
  exact splits_of (by norm_num) h

end MNL
