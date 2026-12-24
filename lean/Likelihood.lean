import Converse
import Sampled

/-! **Theorem 9, maximum likelihood.** -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {A J : Matrix κ κ ℝ} {L : Matrix η κ ℝ} {r : (κ → ℝ) × Row η κ → κ → ℝ}

theorem nll_steep (hρ : Model ρ o) (δ0 : 0 < δ) (h : δ < weakThr ρ) : Steep ρ δ (nll : κ → (κ → ℝ) → ℝ) := by
  obtain ⟨h₀, p0, low⟩ := hinge_floor hρ δ0 h
  refine ⟨⟨2, two_pos, nll_toll⟩, nll_cent, hinge, 2, h₀, hinge_toll, fun l y t t0 => hinge_smul l y t0, hinge_loss, p0, fun A L r m f => ?_⟩
  have := low L m.1.1 m.1.2 f.2
  rwa [show A.trace + sqn L = 1 from m.2, Real.sqrt_one, mul_one] at this

theorem Likely.best (hρ : Model ρ o) (δ0 : 0 < δ) (δ1 : δ < 1) (h : Likely ρ δ A L r) : Best ρ δ nll A L r :=
  ⟨h.fit, h.flatA, h.flatL, h.least, fun f fA fL le => h.unique hρ δ0 δ1 f fA fL le⟩

theorem weakThr_half (hρ : Model ρ o) (hκ : 2 ≤ Fintype.card κ) : weakThr ρ ≤ 1 / 2 := by
  obtain ⟨a, i, j, hij, b⟩ := weakThr_min hρ hκ
  have := (allThr_max hρ hκ).1 i j hij
  have := allThr_half hρ hκ
  linarith

/-- The average negative log likelihood. -/
def avgLoss {n d : ℕ} (x : Sample η κ n d) (Q : Matrix (Fin d) κ ℝ) (L : Matrix η κ ℝ) : ℝ := (n : ℝ)⁻¹ * ∑ i, loss (scores x Q L i) (x.1 i).2

/-- Its infimum over all coefficients. -/
def minLoss {n d : ℕ} (x : Sample η κ n d) : ℝ := sInf (range fun q : Matrix (Fin d) κ ℝ × Matrix η κ ℝ => avgLoss x q.1 q.2)

/-- **Divergence at and above the first split.** Coefficients of bounded size are not nearly optimal, with high probability. -/
theorem diverge (hρ : Model ρ o) (hκ : 2 ≤ Fintype.card κ) (h : weakThr ρ ≤ δ) {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ))
    {e : ∀ j, Sample η κ (N j) (D j) → ℝ} (he : ∀ θ, 0 < θ → Tendsto (fun j => (data ρ (N j) (D j)).real {x | θ < e j x}) atTop (𝓝 0)) (K : ℝ) :
    Tendsto (fun j => (data ρ (N j) (D j)).real {x | ∃ Q L, avgLoss x Q L ≤ minLoss x + e j x ∧ sqn Q + sqn L ≤ K}) atTop (𝓝 0) := by
  have δ0 := (weakThr_pos hρ hκ).trans_le h
  obtain ⟨B, hB⟩ : ∃ B : Set (Matrix κ κ ℝ × Matrix η κ ℝ), B = {p | p.1.trace + sqn p.2 ≤ max K 0} := ⟨_, rfl⟩
  have cB : IsClosed B := by rw [hB]; exact isClosed_le trace_sum_cont continuous_const
  have bB : ∀ p ∈ B, p.1.trace + sqn p.2 ≤ max K 0 := by rw [hB]; exact fun p hp => hp
  have ne : ∃ A L r, (A, L) ∈ B ∧ Fit ρ δ A r := ⟨0, 0, _, by
    rw [hB]
    change (0 : Matrix κ κ ℝ).trace + sqn (0 : Matrix η κ ℝ) ≤ _
    rw [trace_zero, zero_add]
    exact (le_of_eq (by simp [sqn])).trans (le_max_right K 0), zero_fit δ0.le PosSemidef.zero⟩
  -- the best bounded fit, and a better one
  obtain ⟨A, L, r, -, f, least⟩ := attain nll_toll hρ.two cB bB ne
  obtain ⟨A', L', r', f', lt⟩ := improve hρ hκ h f L
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (mean nll ρ A L r - mean nll ρ A' L' r') / 4 := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; linarith
  have up := bottom_upper nll_toll two_pos hρ δ0 f' L' hN hD ε0
  have rare : Tendsto (fun j => (data ρ (N j) (D j)).real (hits (lossy nll B (mean nll ρ A L r - ε) (univ : Set (Point κ η κ (N j) (D j)))))) atTop (𝓝 0) := by
    by_contra hP
    obtain ⟨ψ, p, A₁, L₁, π, -, rc, mem, k⟩ := reach_toll hρ δ0 nll_toll hN hD cB bB (tendsto_const_nhds (x := mean nll ρ A L r - ε)) (fun _ => isClosed_univ) hP
    obtain ⟨r₁, h1, h2, -⟩ := nll_toll.standard hρ.two rc.fit L₁
    have := (least A₁ L₁ r₁ mem h1).trans (h2.trans k)
    linarith
  have all := (rare.add up).add (he ε ε0)
  rw [add_zero, add_zero] at all
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_) all
  have pd := data_prob (ρ := ρ) (N j) (D j)
  refine (measureReal_mono fun x hx => ?_).trans ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
  obtain ⟨Q, L₁, a1, a2⟩ := hx
  by_cases b1 : ε < e j x
  · exact Or.inr b1
  by_cases b2 : mean nll ρ A' L' r' + ε < bottom nll x
  · exact Or.inl (Or.inr b2)
  refine Or.inl (Or.inl ⟨Q, L₁, ⟨?_, ?_⟩, mem_univ _⟩)
  · rw [hB]
    change (Qᵀ * Q).trace + sqn L₁ ≤ _
    rw [← sqn_trace]; exact a2.trans (le_max_left K 0)
  · change avgLoss x Q L₁ ≤ _
    have b2 : minLoss x ≤ mean nll ρ A' L' r' + ε := not_lt.1 b2
    linarith [not_lt.1 b1]

/-- **Theorem 9.** Here `weakThr ρ` is the first split `δ₀`, and `Solves ρ δ A L J r` is the system of equations for the noise
covariance `A`, the mark coefficients `L`, the quadratic price `J` and the displacement `r`. -/
theorem likelihood (hρ : Model ρ o) (hκ : 2 ≤ Fintype.card κ) (δ0 : 0 < δ) {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ)) :
    -- below the first split
    (δ < weakThr ρ → ∃ (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) (J : Matrix κ κ ℝ) (r : (κ → ℝ) × Row η κ → κ → ℝ),
      Solves ρ δ A L J r ∧
      (∀ A' L' J' r', Solves ρ δ A' L' J' r' → A' = A ∧ L' = L ∧ J' = J ∧ ∀ᵐ ω ∂(base κ ρ), r' (seen A ω) = r (seen A ω)) ∧
      -- the least average loss
      (∀ ε, 0 < ε → Tendsto (fun j => (data ρ (N j) (D j)).real {x | ε < |minLoss x - ∫ ω, loss (out A L r ω) ω.2.2 ∂(base κ ρ)|}) atTop (𝓝 0)) ∧
      -- every fit within `o_p(1)` of the infimum
      ∀ e : ∀ j, Sample η κ (N j) (D j) → ℝ, (∀ θ, 0 < θ → Tendsto (fun j => (data ρ (N j) (D j)).real {x | θ < e j x}) atTop (𝓝 0)) → ∀ ε, 0 < ε →
        Tendsto (fun j => (data ρ (N j) (D j)).real {x | ∃ Q L', Flat Q ∧ Flat L' ∧ avgLoss x Q L' ≤ minLoss x + e j x ∧
          (ε ≤ sqn (Qᵀ * Q - A) ∨ ε ≤ sqn (L' - L) ∨ ENNReal.ofReal ε ≤ W2 (trained x.1 (scores x Q L')) (witLaw ρ A L r) ∨
            ENNReal.ofReal ε < W2 (fresh ρ Q L') (freshLimit ρ A L))}) atTop (𝓝 0)) ∧
    -- from the first split on
    (weakThr ρ ≤ δ → (∀ A L J r, ¬Solves ρ δ A L J r) ∧
      ∀ e : ∀ j, Sample η κ (N j) (D j) → ℝ, (∀ θ, 0 < θ → Tendsto (fun j => (data ρ (N j) (D j)).real {x | θ < e j x}) atTop (𝓝 0)) → ∀ K : ℝ,
        Tendsto (fun j => (data ρ (N j) (D j)).real {x | ∃ Q L, avgLoss x Q L ≤ minLoss x + e j x ∧ sqn Q + sqn L ≤ K}) atTop (𝓝 0)) := by
  have ne : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  have half := weakThr_half hρ hκ
  refine ⟨fun lt => ?_, fun ge => ⟨fun A L J r s => absurd (s.below hρ hκ δ0) (not_lt.2 ge), fun e he K => diverge hρ hκ ge hN hD he K⟩⟩
  have δ1 : δ < 1 := by linarith
  obtain ⟨A, L, r, l⟩ := likely_exists hρ δ0 lt
  obtain ⟨J, s⟩ := l.solves hρ δ0 δ1
  have S := nll_steep hρ δ0 lt
  have B := l.best hρ δ0 δ1
  refine ⟨A, L, J, r, s, fun A' L' J' r' s' => s.unique hρ δ0 δ1 s', fun ε ε0 => B.bottom S hρ δ0 hN hD ε0, fun e he ε ε0 => ?_⟩
  obtain ⟨u, u0, hu⟩ := fresh_near (L := L) hρ.two l.fit.2.psd ε0
  have all := (B.close S hρ δ0 hN hD he ε0).add (B.close S hρ δ0 hN hD he u0)
  rw [add_zero] at all
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_) all
  have pd := data_prob (ρ := ρ) (N j) (D j)
  refine (measureReal_mono fun x hx => ?_).trans (measureReal_union_le _ _)
  obtain ⟨Q, L', a1, a2, a3, a4⟩ := hx
  rcases a4 with a4 | a4 | a4 | a4
  · exact Or.inl ⟨Q, L', a1, a2, a3, Or.inl a4⟩
  · exact Or.inl ⟨Q, L', a1, a2, a3, Or.inr (Or.inl a4)⟩
  · exact Or.inl ⟨Q, L', a1, a2, a3, Or.inr (Or.inr a4)⟩
  · refine Or.inr ⟨Q, L', a1, a2, a3, ?_⟩
    by_contra hcon
    simp only [strayed, mem_union, mem_ofPred_eq, not_or, not_le] at hcon
    have psd : (Qᵀ * Q).PosSemidef := by simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self Q
    have := hu (Qᵀ * Q) L' psd hcon.1 hcon.2.1
    rw [← fresh_eq] at this
    exact absurd this (not_le.2 a4)

end MNL
