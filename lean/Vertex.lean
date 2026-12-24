import Pair

/-! **Lemma 7 without a constant**: the labels are assigned to vertices of the hull of their points. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ}
  {r : (κ → ℝ) × Row η κ → κ → ℝ}

/-- Two nonempty sets that are not the same singleton contain different points. -/
theorem two_picks {α : Type} {S T : Set α} (hS : S.Nonempty) (hT : T.Nonempty) (h : ¬∃ p, S = {p} ∧ T = {p}) : ∃ p ∈ S, ∃ q ∈ T, p ≠ q := by
  by_contra hn
  push Not at hn
  obtain ⟨p, hp⟩ := hS
  obtain ⟨q, hq⟩ := hT
  refine h ⟨p, ?_, ?_⟩
  · ext x; exact ⟨fun hx => by rw [mem_singleton_iff, hn x hx q hq, ← hn p hp q hq], fun hx => by rw [mem_singleton_iff.1 hx]; exact hp⟩
  · ext x; exact ⟨fun hx => (hn p hp x hx).symm, fun hx => by rw [mem_singleton_iff.1 hx, hn p hp q hq]; exact hq⟩

/-- **Each label shares its wins with the vertices around it**, when no linear function of the marks has one sign. -/
theorem shares (hρ : Model ρ o) (hs : ∀ c : η → ℝ, c ≠ 0 → ¬∀ᵐ b ∂ρ, 0 ≤ c ⬝ᵥ b.1) (h1 : Fit ρ δ A r) (h2 : ∀ᵐ ω ∂(base κ ρ), Keeps (even κ 0) ω.2.2 (out A L r ω))
    {V : Finset (κ → ℝ)} {rep : (κ → ℝ) → κ} (hrep : ∀ p ∈ V, point A (rep p) = p) {h : κ} {w : (κ → ℝ) → ℝ} (w0 : ∀ p ∈ V, 0 ≤ w p) (w1 : ∑ p ∈ V, w p = 1)
    (w2 : ∑ p ∈ V, w p • p = point A h) : ∀ᵐ ω ∂(base κ ρ), ω.2.2 = h → ∀ p ∈ V, 0 < w p → out A L r ω (rep p) = out A L r ω h := by
  obtain ⟨v, hv⟩ : ∃ v : κ → ℝ, v = Pi.single h 1 - ∑ p ∈ V, w p • (Pi.single (rep p) 1 : κ → ℝ) := ⟨_, rfl⟩
  have vy : ∀ y : κ → ℝ, v ⬝ᵥ y = ∑ p ∈ V, w p * (y h - y (rep p)) := fun y => by
    rw [hv, sub_dotProduct, single_one_dotProduct, sum_dotProduct]
    simp only [smul_dotProduct, single_one_dotProduct, smul_eq_mul, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, w1, one_mul]
  have e2 : root A *ᵥ v = 0 := by
    rw [hv, mulVec_sub, mulVec_sum]
    have : ∑ p ∈ V, root A *ᵥ (w p • (Pi.single (rep p) 1 : κ → ℝ)) = ∑ p ∈ V, w p • p := Finset.sum_congr rfl fun p hp => by
      rw [mulVec_smul]; congr 1; exact hrep p hp
    rw [this, w2]
    exact sub_self _
  have q0 : v ⬝ᵥ A *ᵥ v = 0 := by rw [← root_len h1.2.psd, e2]; exact zero_dotProduct _
  have still := h1.still L q0
  have pos : ∀ ω : (κ → ℝ) × Row η κ, Keeps (even κ 0) ω.2.2 (out A L r ω) → ω.2.2 = h → ∀ p ∈ V, 0 ≤ w p * (out A L r ω h - out A L r ω (rep p)) := fun ω a1 hi p hp => by
    refine mul_nonneg (w0 p hp) ?_
    by_cases hc : rep p = h
    · rw [hc, sub_self]
    · rw [← hi]; exact a1 (rep p) fun hc' => hc (hc'.trans hi)
  have a1 : ∀ᵐ b ∂ρ, 0 ≤ (L *ᵥ v) ⬝ᵥ b.1 := hρ.every (i := h) (by
    filter_upwards [h2, still] with ω a1 a2 hi
    rw [← a2, vy]
    exact Finset.sum_nonneg (pos ω a1 hi))
  have Lv : L *ᵥ v = 0 := by
    by_contra hc
    exact hs _ hc a1
  filter_upwards [h2, still] with ω a1 a2 hi p hp wp
  rw [vy, Lv, zero_dotProduct] at a2
  have z := (Finset.sum_eq_zero_iff_of_nonneg (pos ω a1 hi)).1 a2 p hp
  have := (mul_eq_zero.1 z).resolve_left wp.ne'
  linarith

/-- **Lemma 7 without a constant.** -/
theorem pair_sign (hρ : Model ρ o) (d0 : 0 ≤ δ) (h : Passes ρ δ (even κ 0) A L) (hs : ∀ c : η → ℝ, c ≠ 0 → ¬∀ᵐ b ∂ρ, 0 ≤ c ⬝ᵥ b.1)
    {i j : κ} (hij : point A i ≠ point A j) : ∃ π : Setoid κ, ¬π i j ∧ ∀ μ, δ < μ → Parted ρ μ π := by
  classical
  have ne : i ≠ j := fun hc => hij (by rw [hc])
  obtain ⟨r, h1, h2⟩ := h
  have h2 : ∀ᵐ ω ∂(base κ ρ), Keeps (even κ 0) ω.2.2 (out A L r ω) := h2
  obtain ⟨V, V1, V2, V3⟩ := vertices (point A)
  have r0 : ∀ p : κ → ℝ, ∃ h, p ∈ V → point A h = p := fun p => by
    by_cases hp : p ∈ V
    · obtain ⟨h, hh⟩ := V1 p hp; exact ⟨h, fun _ => hh⟩
    · exact ⟨i, fun hc => absurd hc hp⟩
  choose rep hrep using r0
  have w' : ∀ h, ∃ w : (κ → ℝ) → ℝ, (∀ p ∈ V, 0 ≤ w p) ∧ ∑ p ∈ V, w p = 1 ∧ ∑ p ∈ V, w p • p = point A h := fun h => Finset.mem_convexHull'.1 (V2 h)
  choose w w0 w1 w2 using w'
  have u' : ∀ p : κ → ℝ, ∃ u : κ → ℝ, p ∈ V → ∀ q ∈ V, q ≠ p → q ⬝ᵥ u < p ⬝ᵥ u := fun p => by
    by_cases hp : p ∈ V
    · obtain ⟨u, hu⟩ := V3 p hp; exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun hc => absurd hc hp⟩
  choose u hu using u'
  -- the vertices around a label
  have sup : ∀ h, {p | p ∈ V ∧ 0 < w h p}.Nonempty := fun h => by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty] at hn
    have : ∑ p ∈ V, w h p = 0 := Finset.sum_eq_zero fun p hp => le_antisymm (not_lt.1 fun hc => by
      have : p ∈ {p | p ∈ V ∧ 0 < w h p} := ⟨hp, hc⟩
      rw [hn] at this; exact this) (w0 h p hp)
    rw [w1] at this; exact one_ne_zero this
  have single : ∀ h p, {p | p ∈ V ∧ 0 < w h p} = {p} → point A h = p := fun h p hp => by
    have pV : p ∈ V := (show p ∈ {p | p ∈ V ∧ 0 < w h p} by rw [hp]; rfl).1
    have z : ∀ q ∈ V, q ≠ p → w h q = 0 := fun q hq hqp => le_antisymm (not_lt.1 fun hc => by
      have : q ∈ {p | p ∈ V ∧ 0 < w h p} := ⟨hq, hc⟩
      rw [hp] at this; exact hqp this) (w0 h q hq)
    have s1 : w h p = 1 := by rw [← w1 h]; exact (Finset.sum_eq_single p z fun hc => absurd pV hc).symm
    rw [← w2 h, Finset.sum_eq_single p (fun q hq hqp => by rw [z q hq hqp, zero_smul]) fun hc => absurd pV hc, s1, one_smul]
  obtain ⟨pi, hpi, pj, hpj, hp⟩ := two_picks (sup i) (sup j) fun ⟨p, a1, a2⟩ => hij ((single i p a1).trans (single j p a2).symm)
  choose σ₀ hσ₀ using sup
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Function.update (Function.update σ₀ i pi) j pj := ⟨_, rfl⟩
  have σj : σ j = pj := by rw [hσ, Function.update_self]
  have σi : σ i = pi := by rw [hσ, Function.update_of_ne ne, Function.update_self]
  have σV : ∀ h, σ h ∈ V ∧ 0 < w h (σ h) := fun h => by
    by_cases h1 : h = j
    · rw [h1, σj]; exact hpj
    by_cases h2 : h = i
    · rw [h2, σi]; exact hpi
    rw [hσ, Function.update_of_ne h1, Function.update_of_ne h2]; exact hσ₀ h
  refine ⟨Setoid.ker σ, fun hc => hp (by rw [← σi, ← σj]; exact hc), fun μ hμ => ?_⟩
  obtain ⟨m, m0, hm⟩ := low_bound (ι := {p : κ × κ // σ p.1 ≠ σ p.2}) (f := fun p => σ p.1.1 ⬝ᵥ u (σ p.1.1) - σ p.1.2 ⬝ᵥ u (σ p.1.1)) fun p =>
    sub_pos.2 (hu _ (σV _).1 _ (σV _).1 (Ne.symm p.2))
  obtain ⟨e, e0, f⟩ := h1.2.boost d0 hμ fun l => u (σ l)
  refine splits_of (m := e * m) (mul_pos e0 m0) ((f.push (reads fun h => rep (σ h))).meets (L := L * (reads fun h => rep (σ h))ᵀ) (glue_closed _ _) (glue_convex _ _) ?_)
  have wins : ∀ᵐ ω ∂(base κ ρ), ∀ h, ω.2.2 = h → ∀ p ∈ V, 0 < w h p → out A L r ω (rep p) = out A L r ω h :=
    ae_all_iff.2 fun h => shares hρ hs h1 h2 (fun p hp => hrep p hp) (w0 h) (w1 h) (w2 h)
  filter_upwards [h2, wins] with ω b1 b2
  have val : ∀ k, (reads (fun h => rep (σ h)) *ᵥ (root A *ᵥ ω.1) + (L * (reads fun h => rep (σ h))ᵀ)ᵀ *ᵥ ω.2.1 +
      reads (fun h => rep (σ h)) *ᵥ (r (seen A ω) + e • (root A *ᵥ u (σ ω.2.2)))) k = out A L r ω (rep (σ k)) + e * (σ k ⬝ᵥ u (σ ω.2.2)) := fun k => by
    rw [transpose_mul, transpose_transpose, ← mulVec_mulVec, ← mulVec_add, ← mulVec_add, reads_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, out]
    rw [point_dot A _ (u _), hrep _ (σV k).1]
    ring
  intro k
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · have hk : σ k = σ ω.2.2 := hk
    rw [val, val, hk]
  · have hk : ¬σ k = σ ω.2.2 := hk
    rw [val, val, b2 _ rfl _ (σV _).1 (σV _).2]
    have g1 : 0 ≤ out A L r ω ω.2.2 - out A L r ω (rep (σ k)) := by
      by_cases hc : rep (σ k) = ω.2.2
      · rw [hc, sub_self]
      · exact b1 _ hc
    have g2 : m ≤ σ ω.2.2 ⬝ᵥ u (σ ω.2.2) - σ k ⬝ᵥ u (σ ω.2.2) := hm ⟨(ω.2.2, k), fun hc => hk hc.symm⟩
    have g3 := mul_le_mul_of_nonneg_left g2 e0.le
    nlinarith

/-- **Lemma 7.** If a weak witness at ratio `δ` has a noise contrast between `i` and `j`, then a partition with
threshold at most `δ` separates them. -/
theorem pair_split (hρ : Model ρ o) (d0 : 0 ≤ δ) (h : Passes ρ δ (even κ 0) A L) {i j : κ} (hij : 0 < diff i j ⬝ᵥ A *ᵥ diff i j) :
    ∃ π : Setoid κ, ¬π i j ∧ splitThr ρ π ≤ δ := by
  have np : point A i ≠ point A j := fun hc => by
    rw [← root_len h.psd, point_diff, hc, sub_self] at hij
    exact hij.ne' (zero_dotProduct _)
  rcases hρ.sign with ⟨c, hc⟩ | hs
  · exact ⟨_, np, splitThr_le (fun μ hμ => pair_const hρ d0 h hc hμ) d0⟩
  · obtain ⟨π, p1, p2⟩ := pair_sign hρ d0 h hs np
    exact ⟨π, p1, splitThr_le p2 d0⟩

end MNL
