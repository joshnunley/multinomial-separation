import Columns

/-! **Corollary 10** in one statement. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {o : Option η} {B : Matrix κ η ℝ}

/-- **Corollary 10.** For symmetric classes both separation thresholds are `f(0)`, and `f` is continuous and strictly increasing on `[0, ∞)`. Above the
threshold let `t` be the solution of `f(t) = δ` and `b` the unique minimizer at `t`. The best margin at squared norm `k - 1` tends to `t`, also when the
paid coefficients must have exactly orthonormal columns. For all fits whose margins tend to `t` at costs that tend to `k - 1`, the noise Gram tends to
`q²`, the paid marks get the coefficient `q b`, the paid Gram tends to the identity in contrast coordinates, the intercept vanishes, and the training
and the fresh scores tend in quadratic Wasserstein distance to `q Π_{K_l(t/q)} (Z + b T)` and `q (Z + b T)`, for `q = 1 / √(1 + b²)`. -/
theorem symmetric_classes (h : Exchangeable ρ o B) (hκ : 2 ≤ Fintype.card κ) :
    (weakThr ρ = curve ρ B 0 ∧ allThr ρ = curve ρ B 0) ∧ (ContinuousOn (curve ρ B) (Ici 0) ∧ StrictMonoOn (curve ρ B) (Ici 0)) ∧
    ∀ δ, curve ρ B 0 < δ → ∃ t b, (0 < t ∧ curve ρ B t = δ ∧ ∀ t', 0 ≤ t' → curve ρ B t' = δ → t' = t) ∧
      ((B = 0 → b = 0) ∧ value ρ B t b = curve ρ B t ∧ ∀ b', (B = 0 → b' = 0) → value ρ B t b' = curve ρ B t → b' = b) ∧
      ∀ N D : ℕ → ℕ, Tendsto N atTop atTop → Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ) →
        (∀ ε, 0 < ε → Tendsto (fun j => (data ρ (N j) (D j)).real {x | ¬(ENNReal.ofReal (t - ε) < best o (Fintype.card κ - 1) x ∧ best o (Fintype.card κ - 1) x < ENNReal.ofReal (t + ε))}) atTop (𝓝 0)) ∧
        (∀ ε, 0 < ε → Tendsto (fun j => (data ρ (N j) (D j)).real {x | ¬(ENNReal.ofReal (t - ε) < frameBest o x ∧ frameBest o x < ENNReal.ofReal (t + ε))}) atTop (𝓝 0)) ∧
        ∀ m c : ℕ → ℝ, Tendsto m atTop (𝓝 t) → Tendsto c atTop (𝓝 (Fintype.card κ - 1)) → ∀ ε, 0 < ε →
          Tendsto (fun j => (data ρ (N j) (D j)).real {x | ∃ Q L, Holds (even κ (m j)) x Q L ∧ charge o Q L ≤ c j ∧
            (ε ≤ sqn (Qᵀ * Q - shrink b ^ 2 • cent κ) ∨ ε ≤ sqn (L - (shrink b * b) • Bᵀ) ∨ ε ≤ sqn (paidGram o Q L - cent κ) ∨ ε ≤ ∑ j, shift o L j ^ 2 ∨
              ENNReal.ofReal ε ≤ W2 (trained x.1 (scores x Q L)) (pairLaw ρ (trainScore B b t)) ∨
              ENNReal.ofReal ε < W2 (fresh ρ Q L) (pairLaw ρ (freshScore B b)))}) atTop (𝓝 0) := by
  refine ⟨⟨weakThr_curve h hκ, allThr_curve h hκ⟩, ⟨curve_cont h hκ, curve_strict h hκ⟩, fun δ hd => ?_⟩
  obtain ⟨t, t0, ht⟩ := curve_onto h hκ hd
  obtain ⟨b, hb, e⟩ := curve_att h hκ t0.le
  refine ⟨t, b, ⟨t0, ht, fun t' h1 h2 => (curve_strict h hκ).injOn (mem_Ici.2 h1) (mem_Ici.2 t0.le) (h2.trans ht.symm)⟩, ⟨hb, e.symm, fun b' h1 h2 => curve_unique h hκ t0 h1 hb h2 e.symm⟩, fun N D hN hD => ⟨fun ε ε0 => ?_, fun ε ε0 => ?_, fun m c hm hc ε ε0 => ?_⟩⟩
  · exact symmetric_margin h hκ t0 ht hN hD ε0
  · exact frame_margin h hκ t0 ht hN hD ε0
  · exact symmetric_fits h hκ t0 ht hb e.symm hN hD hm hc ε0

end MNL
