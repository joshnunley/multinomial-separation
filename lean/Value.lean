import Reached

/-! **Margin fits of the data.** Near the least cost of the population they have limits that are
witnesses. In particular no fit of the data costs less than the population requires. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]

/-- A sample: the labels and marks, and the Gaussian features. -/
abbrev Sample (η κ : Type) (n d : ℕ) := Rows η κ n × Matrix (Fin n) (Fin d) ℝ

/-- The training scores. -/
def scores {n d : ℕ} (x : Sample η κ n d) (Q : Matrix (Fin d) κ ℝ) (L : Matrix η κ ℝ) : Matrix (Fin n) κ ℝ := x.2 * Q + marks x.1 * L

/-- Centered coefficients whose training scores keep the margins on every row. -/
structure Holds (m : κ → κ → ℝ) {n d : ℕ} (x : Sample η κ n d) (Q : Matrix (Fin d) κ ℝ) (L : Matrix η κ ℝ) : Prop where
  flatQ : Flat Q
  flatL : Flat L
  keep : ∀ i, Keeps m (x.1 i).2 (scores x Q L i)

/-- The cost of coefficients. -/
def charge (o : Option η) {d : ℕ} (Q : Matrix (Fin d) κ ℝ) (L : Matrix η κ ℝ) : ℝ := sqn Q + pen o L

/-- Proposals that keep the margins at cost at most `c`. -/
def offers (o : Option η) (m : κ → κ → ℝ) (c : ℝ) (n d : ℕ) : Set (Point κ η κ n d) :=
  {p | Flat p.2.1 ∧ Flat p.2.2.1 ∧ (∀ i, Keeps m (p.1 i).2 (p.2.2.2 i)) ∧ charge o p.2.1 p.2.2.1 ≤ c}

theorem offers_closed (o : Option η) (m : κ → κ → ℝ) (c : ℝ) (n d : ℕ) : IsClosed (offers o m c n d) := by
  have c1 : Continuous fun p : Point κ η κ n d => p.2.1 := continuous_fst.comp continuous_snd
  have c2 : Continuous fun p : Point κ η κ n d => p.2.2.1 := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have c3 : Continuous fun p : Point κ η κ n d => p.2.2.2 := continuous_snd.comp (continuous_snd.comp continuous_snd)
  have k4 : IsClosed {p : Point κ η κ n d | charge o p.2.1 p.2.2.1 ≤ c} :=
    isClosed_le ((continuous_sqn.comp c1).add ((pen_cont o).comp c2)) continuous_const
  refine (flat_closed.preimage c1).inter ((flat_closed.preimage c2).inter (IsClosed.inter ?_ k4))
  have e : {p : Point κ η κ n d | ∀ i, Keeps m (p.1 i).2 (p.2.2.2 i)} = ⋂ i, (fun p : Point κ η κ n d => (p.1 i, p.2.2.2 i)) ⁻¹' {q : Row η κ × (κ → ℝ) | Keeps m q.1.2 q.2} := by
    ext p; simp
  have k3 : IsClosed {p : Point κ η κ n d | ∀ i, Keeps m (p.1 i).2 (p.2.2.2 i)} := by
    rw [e]
    exact isClosed_iInter fun i => (keeps_joint m).preimage (((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp c3))
  exact k3

/-- On typical rows the margins bound the intercept. -/
theorem offers_bound {o : Option η} {m : κ → κ → ℝ} {c p₀ M B : ℝ} (p0 : 0 < p₀) (hm : ∀ i j, |m i j| ≤ B) (B0 : 0 ≤ B) {n d : ℕ} (hn : 0 < n) {p : Point κ η κ n d} (hp : p ∈ offers o m c n d)
    (hf : Fine o p₀ M p.1) (hs : sqn (p.2.2.2 - marks p.1 * p.2.2.1) ≤ M * n) :
    sqn p.2.2.1 ≤ c + ∑ _j : κ, (B + 2 * √(2 * (M + M * |c|)) / p₀) ^ 2 := by
  obtain ⟨f1, f2, k, hc⟩ := hp
  obtain ⟨τ, Q, L, Y⟩ := p
  have f1 : Flat Q := f1
  have f2 : Flat L := f2
  have k : ∀ i, Keeps m (τ i).2 (Y i) := k
  have hc : sqn Q + pen o L ≤ c := hc
  have hs : sqn (Y - marks τ * L) ≤ M * n := hs
  have hf : Fine o p₀ M τ := hf
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have sz := hf.size
  have M0 : 0 ≤ M := by
    have := (sqn_nonneg _).trans sz
    exact nonneg_of_mul_nonneg_left this n0
  have pc : pen o L ≤ |c| := by have := sqn_nonneg Q; linarith [le_abs_self c]
  have pu : IsProbabilityMeasure (unif n) := unif_prob hn
  let S : Matrix (Fin n) κ ℝ := (Y - marks τ * L) + marks τ * paid o L
  have hS : sqn S ≤ 2 * (M + M * |c|) * n := by
    have h1 := sqn_two_le (Y - marks τ * L) (marks τ * paid o L)
    have h2 : sqn (marks τ * paid o L) ≤ M * n * |c| := (sqn_mul _ _).trans (mul_le_mul sz pc (pen_nonneg o L) (by positivity))
    change sqn ((Y - marks τ * L) + marks τ * paid o L) ≤ _
    linarith
  have K0 : 0 ≤ 2 * (M + M * |c|) := by positivity
  have e1 : ∀ i, Y i = S i + shift o L := fun i => by
    have h1 : (marks τ * L) i = Lᵀ *ᵥ (τ i).1 := by
      ext j
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have h2 : (marks τ * paid o L) i = (paid o L)ᵀ *ᵥ (τ i).1 := by
      ext j
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have h3 := split_marks o L (t := (τ i).1) fun a ha => hf.one a ha i
    change Y i = (Y i - (marks τ * L) i + (marks τ * paid o L) i) + shift o L
    rw [h1, h2, h3]
    abel
  have bb : ∀ j, |shift o L j| ≤ B + 2 * √(2 * (M + M * |c|)) / p₀ := centered_bound f2.shift (fun i j hij => by
    have := free_bound (P := unif n) (l := fun i => (τ i).2) (measurable_of_countable _) (S := fun i => S i) MemLp.of_discrete (Real.sqrt_nonneg (2 * (M + M * |c|))) (fun j => by
      rw [Real.sq_sqrt K0]
      refine (entry_int_le S j).trans ?_
      rw [inv_mul_le_iff₀ n0]
      linarith) p0 hf.many (m := m) (β := shift o L) (Eventually.of_forall fun i => by rw [← e1]; exact k i) hij
    have := hm i j
    linarith) (by positivity)
  change sqn L ≤ _
  rw [sqn_split o L]
  have := sqn_nonneg Q
  refine add_le_add (by linarith) (Finset.sum_le_sum fun j _ => ?_)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (bb j) 2

variable {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {m : κ → κ → ℝ}

theorem trace_gram {d : ℕ} (Q : Matrix (Fin d) κ ℝ) : (Qᵀ * Q).trace = sqn Q := (sqn_trace Q).symm

theorem offers_mono {c c' : ℝ} (h : c ≤ c') (n d : ℕ) : offers o m c n d ⊆ offers o m c' n d := fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans h⟩

/-- The data for which a cheap margin fit has a given property. -/
def cheap (o : Option η) (m : κ → κ → ℝ) (c : ℝ) {n d : ℕ} (Z : Set (Point κ η κ n d)) : Set (Sample η κ n d) :=
  {x | ∃ Q L, Holds m x Q L ∧ charge o Q L ≤ c ∧ (x.1, Q, L, scores x Q L) ∈ Z}

theorem cheap_eq (c : ℝ) {n d : ℕ} (Z : Set (Point κ η κ n d)) : cheap o m c Z = hits (offers o m c n d ∩ Z) := by
  ext x
  constructor
  · rintro ⟨Q, L, h1, h2, h3⟩
    exact ⟨Q, L, ⟨h1.flatQ, h1.flatL, h1.keep, h2⟩, h3⟩
  · rintro ⟨Q, L, ⟨h1, h2, h3, h4⟩, h5⟩
    exact ⟨Q, L, ⟨h1, h2, h3⟩, h4, h5⟩

theorem margin_bound (m : κ → κ → ℝ) : ∃ B, 0 ≤ B ∧ ∀ i j, |m i j| ≤ B := by
  refine ⟨∑ i, ∑ j, |m i j|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun i j => ?_⟩
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, |m i j|) (fun i _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun j => |m i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)

theorem flat_gram {d : ℕ} {Q : Matrix (Fin d) κ ℝ} (h : Flat Q) : Flat (Qᵀ * Q) := by
  unfold Flat at h ⊢
  rw [← mulVec_mulVec, h, mulVec_zero]

theorem cost_tendsto {G : ℕ → Matrix κ κ ℝ} {K : ℕ → Matrix η κ ℝ} {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ} (h1 : Tendsto G atTop (𝓝 A)) (h2 : Tendsto K atTop (𝓝 L)) :
    Tendsto (fun k => cost o (G k) (K k)) atTop (𝓝 (cost o A L)) := ((cost_cont o).tendsto (A, L)).comp (h1.prodMk_nhds h2)

theorem cost_gram {d : ℕ} (Q : Matrix (Fin d) κ ℝ) (L : Matrix η κ ℝ) : cost o (Qᵀ * Q) L = charge o Q L := by
  unfold cost charge
  rw [trace_gram]

theorem cost_limit {d : ℕ → ℕ} {Q : ∀ k, Matrix (Fin (d k)) κ ℝ} {K : ℕ → Matrix η κ ℝ} {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀))
    {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ} (h1 : Tendsto (fun k => (Q k)ᵀ * Q k) atTop (𝓝 A)) (h2 : Tendsto K atTop (𝓝 L))
    (h : ∀ k, charge o (Q k) (K k) ≤ c k) : cost o A L ≤ c₀ :=
  le_of_tendsto_of_tendsto' (cost_tendsto (o := o) h1 h2) hc fun k => (cost_gram (o := o) (Q k) (K k)).trans_le (h k)

/-- The parameters of the limit of margin fits. -/
theorem Reached.offers {N D : ℕ → ℕ} {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀)) {ψ : ℕ → ℕ} {p : ∀ k, Point κ η κ (N (ψ k)) (D (ψ k))}
    {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ} {π : ProbabilityMeasure (Tri κ η κ)} (h : Reached ρ δ ψ p A L π)
    (hp : ∀ k, p k ∈ MNL.offers o m (c (ψ k)) (N (ψ k)) (D (ψ k))) :
    Flat A ∧ Flat L ∧ cost o A L ≤ c₀ ∧ (∀ᵐ x ∂(π : Measure (Tri κ η κ)), Keeps m x.1.2.2 (full A L x)) ∧ Passes ρ δ m A L := by
  have a1 : ∀ k, Flat (p k).2.1 := fun k => (hp k).1
  have a2 : ∀ k, Flat (p k).2.2.1 := fun k => (hp k).2.1
  have a3 : ∀ k r, Keeps m ((p k).1 r).2 ((p k).2.2.2 r) := fun k => (hp k).2.2.1
  have a4 : ∀ k, charge o (p k).2.1 (p k).2.2.1 ≤ c (ψ k) := fun k => (hp k).2.2.2
  have k := h.keeps a3
  have b1 : Flat A := flat_closed.mem_of_tendsto h.gram (Eventually.of_forall fun k => flat_gram (a1 k))
  have b2 : Flat L := flat_closed.mem_of_tendsto h.coef (Eventually.of_forall a2)
  exact ⟨b1, b2, cost_limit (hc.comp h.mono.tendsto_atTop) h.gram h.coef a4, k, h.fit.passes k⟩

/-- **Limits of margin fits.** Cheap margin fits of the data with a closed property that are not
exceptional have limits along a subsequence, and the limits are witnesses. -/
theorem reach_margin (hρ : Model ρ o) (δ0 : 0 < δ) {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ))
    {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀)) {Z : ∀ j, Set (Point κ η κ (N j) (D j))} (cZ : ∀ j, IsClosed (Z j))
    (hP : ¬Tendsto (fun j => (data ρ (N j) (D j)).real (cheap o m (c j) (Z j))) atTop (𝓝 0)) :
    ∃ (ψ : ℕ → ℕ) (p : ∀ k, Point κ η κ (N (ψ k)) (D (ψ k))) (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) (π : ProbabilityMeasure (Tri κ η κ)),
      (∀ k, p k ∈ Z (ψ k)) ∧ Reached ρ δ ψ p A L π ∧ Flat A ∧ Flat L ∧ cost o A L ≤ c₀ ∧
        (∀ᵐ x ∂(π : Measure (Tri κ η κ)), Keeps m x.1.2.2 (full A L x)) ∧ Passes ρ δ m A L := by
  obtain ⟨p₁, p0, hp⟩ := hρ.label_low
  obtain ⟨c', hc'⟩ := hc.bddAbove_range
  have hc' : ∀ j, c j ≤ c' := fun j => hc' ⟨j, rfl⟩
  obtain ⟨B, B0, hB⟩ := margin_bound m
  simp only [cheap_eq] at hP
  have hL : ∀ M : ℝ, ∃ C : ℝ, ∀ j, 0 < N j → ∀ p ∈ offers o m (c j) (N j) (D j) ∩ Z j, Fine o (p₁ / 2) M p.1 →
      sqn (p.2.2.2 - marks p.1 * p.2.2.1) ≤ M * N j → sqn p.2.2.1 ≤ C := fun M =>
    ⟨c' + ∑ _j : κ, (B + 2 * √(2 * (M + M * |c'|)) / (p₁ / 2)) ^ 2, fun j hj p hp hf hs =>
      offers_bound (half_pos p0) hB B0 hj (offers_mono (hc' j) _ _ hp.1) hf hs⟩
  have hQ : ∀ j, ∀ p ∈ offers o m (c j) (N j) (D j) ∩ Z j, sqn p.2.1 ≤ c' := fun j p hp => by
    have a1 : sqn p.2.1 + pen o p.2.2.1 ≤ c j := hp.1.2.2.2
    have a2 := pen_nonneg o p.2.2.1
    have a3 := hc' j
    linarith
  obtain ⟨ψ, p, A, L, π, h1, h2⟩ := reach (o := o) hρ δ0 hN hD (fun j => (offers_closed o m (c j) (N j) (D j)).inter (cZ j)) hQ p0 hp hL hP
  exact ⟨ψ, p, A, L, π, fun k => (h1 k).2, h2, h2.offers hc fun k => (h1 k).1⟩

/-- **The data cannot be cheaper than the population.** -/
theorem lower_cost (hρ : Model ρ o) (δ0 : 0 < δ) {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ))
    {c : ℝ} (hc : ENNReal.ofReal c < worth ρ o δ m) :
    Tendsto (fun j => (data ρ (N j) (D j)).real {x | ∃ Q L, Holds m x Q L ∧ charge o Q L ≤ c}) atTop (𝓝 0) := by
  by_contra hP
  obtain ⟨ψ, p, A, L, π, -, -, fA, fL, h1, -, h2⟩ := reach_margin (Z := fun _ => univ) hρ δ0 hN hD (tendsto_const_nhds (x := c)) (fun _ => isClosed_univ) (by simpa [cheap] using hP)
  exact absurd ((worth_le fA fL h2).trans (ENNReal.ofReal_le_ofReal h1)) (not_le.2 hc)

end MNL
