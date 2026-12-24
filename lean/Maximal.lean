import Shape
import Dilate

/-! **Fits with nearly the largest margin when the classes are symmetric.** -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {o : Option η} {B : Matrix κ η ℝ} {δ t b : ℝ}

/-- `q = 1 / √(1 + b²)`. -/
def shrink (b : ℝ) : ℝ := (√(1 + b ^ 2))⁻¹

theorem shrink_pos (b : ℝ) : 0 < shrink b := inv_pos.2 (norm_pos b)

theorem shrink_sq (b : ℝ) : shrink b ^ 2 + (shrink b * b) ^ 2 = 1 := by
  have h := norm_sq b
  have : 0 < 1 + b ^ 2 := by positivity
  unfold shrink
  rw [mul_pow, inv_pow, h, ← mul_one_add, inv_mul_cancel₀ this.ne']

/-- The limiting training score `q Π(Z + b T)`, with the projection on `K_l(t / q)`. -/
def trainScore (B : Matrix κ η ℝ) (b t : ℝ) (ω : (κ → ℝ) × Row η κ) : κ → ℝ := shrink b • foot (t / shrink b) ω.2.2 (spot B b ω)

/-- The limiting score `q (Z + b T)` on a new row. -/
def freshScore (B : Matrix κ η ℝ) (b : ℝ) (ω : (κ → ℝ) × Row η κ) : κ → ℝ := shrink b • spot B b ω

/-- The unit-margin optimum in the symmetric problem. -/
theorem Exchangeable.opt (h : Exchangeable ρ o B) (hκ : 2 ≤ Fintype.card κ) (t0 : 0 < t) (hb : B = 0 → b = 0) (e : value ρ B t b = curve ρ B t) (hδ : curve ρ B t = δ) :
    ∃ r, Opt ρ o δ ((Fintype.card κ - 1) / t ^ 2) ((shrink b / t) ^ 2 • cent κ) ((shrink b / t * b) • Bᵀ) r ∧
      (∀ᵐ ω ∂(base κ ρ), t • out ((shrink b / t) ^ 2 • cent κ) ((shrink b / t * b) • Bᵀ) r ω = trainScore B b t ω) ∧
      ∀ ω, t • plain ((shrink b / t) ^ 2 • cent κ) ((shrink b / t * b) • Bᵀ) ω = freshScore B b ω := by
  have ne : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  have δ0 : 0 < δ := hδ ▸ curve_pos h hκ t0.le
  have q0 := shrink_pos b
  have v1 : value ρ B t b ≤ δ := (e.trans hδ).le
  obtain ⟨p1, c1⟩ := worth_curve h hκ t0 hb v1
  change Passes ρ δ (even κ 1) ((shrink b / t) ^ 2 • cent κ) ((shrink b / t * b) • Bᵀ) at p1
  change MNL.cost o ((shrink b / t) ^ 2 • cent κ) ((shrink b / t * b) • Bᵀ) = _ at c1
  have fin := (worth_le (o := o) (flat_scale _) (flat_signal h _) p1).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨s, -, s0, -, es, -, w⟩ := curve_inverse h hκ δ0 fin
  have st : s = t := (curve_strict h hκ).injOn (mem_Ici.2 s0.le) (mem_Ici.2 t0.le) (es.trans hδ.symm)
  rw [st] at w
  obtain ⟨A, L, r, op⟩ := exists_opt h.model δ0 fin
  have ps : Passes ρ δ (even κ 1) A L := ⟨r, op.fit, op.keep⟩
  have ev : MNL.cost o A L = (Fintype.card κ - 1) / t ^ 2 := by
    have := op.worth
    rw [w] at this
    exact ((ENNReal.ofReal_eq_ofReal_iff (by have := size_pos hκ; positivity) (cost_nonneg ps)).1 this).symm
  rw [ev] at op
  obtain ⟨g1, g2⟩ := unique_pair h.model δ0 hκ op.least ps p1 op.flatL (flat_signal h _) op.cost c1.le
  rw [g1, g2] at op
  have rt : root ((shrink b / t) ^ 2 • cent κ) = (shrink b / t) • cent κ := root_scale (by positivity)
  have nt : t * √(1 + b ^ 2) = t / shrink b := by unfold shrink; rw [div_inv_eq_mul]
  have v2 : meanDist ρ B b (t / shrink b) ≤ δ := by rw [← nt]; exact v1
  have sf := scalar_fit h hκ (q := shrink b / t) v2
  have so := scalar_out (B := B) (shrink b / t) b (t / shrink b)
  obtain ⟨-, -, s1, -⟩ := same_fits (o := o) δ0 (wedge_closed _) (wedge_convex _) op.all op.fit op.keep op.cost sf (Eventually.of_forall fun ω => by
    rw [so]
    have := Keeps.smul (m := even κ (t / shrink b)) (foot_mem (t / shrink b) ω.2.2 (spot B b ω)).2 (show 0 ≤ shrink b / t by positivity)
    exact this.mono fun i j _ => by
      change (1 : ℝ) ≤ shrink b / t * (t / shrink b)
      rw [div_mul_div_cancel₀ t0.ne', div_self q0.ne']) c1.le
  have tq : t * (shrink b / t) = shrink b := by field_simp
  refine ⟨r, op, s1.mono fun ω hω => ?_, fun ω => ?_⟩
  · have e1 : r (seen ((shrink b / t) ^ 2 • cent κ) ω) = (shrink b / t) • pull B b (t / shrink b) ω := by
      rw [hω]
      unfold seen
      rw [rt]
    unfold out trainScore
    rw [e1, rt, so, smul_smul, tq]
  · unfold plain freshScore spot
    rw [rt, signal, smul_mulVec, smul_add, smul_add, smul_smul, smul_smul, smul_smul, ← mul_assoc, tq]

/-- Continuous functions of the coefficients that vanish at the limit are small near it. -/
theorem coef_near {ι τ : Type} [Fintype ι] [Fintype τ] {F : Matrix ι τ ℝ → ℝ} (hF : Continuous F) {M : Matrix ι τ ℝ} (h0 : F M = 0) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ ∀ M', sqn (M' - M) < e → F M' < ε := by
  by_contra hcon
  push Not at hcon
  choose X b1 b2 using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have lX : Tendsto X atTop (𝓝 M) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have l0 : Tendsto (fun n : ℕ => √(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [Real.sqrt_zero] at this
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) l0)
    rw [Real.dist_eq]
    refine Real.abs_le_sqrt (le_trans ?_ (b1 n).le)
    unfold sqn
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, (X n - M) i j ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j => (X n - M) i j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have z := (hF.tendsto M).comp lX
  rw [h0] at z
  obtain ⟨n, hn⟩ := (z.eventually_lt_const ε0).exists
  exact absurd (b2 n) (not_le.2 hn)

/-- The frame of all paid coefficients. -/
def paidGram (o : Option η) {d : ℕ} (Q : Matrix (Fin d) κ ℝ) (L : Matrix η κ ℝ) : Matrix κ κ ℝ := Qᵀ * Q + (paid o L)ᵀ * paid o L

theorem Exchangeable.signal_gram (h : Exchangeable ρ o B) (c : ℝ) (hc : B = 0 → c = 0) : (paid o (c • Bᵀ))ᵀ * paid o (c • Bᵀ) = c ^ 2 • cent κ := by
  have e : paid o (c • Bᵀ) = c • Bᵀ := by
    rw [paid_frame h.frame, Matrix.mul_smul]
    have := congrArg transpose (frame_three h.span)
    rw [transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc] at this
    rw [this]
  rw [e, transpose_smul, transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
  rcases h.span with hB | hB
  · rw [hB]
  · rw [hc hB]; simp

theorem Exchangeable.signal_shift (h : Exchangeable ρ o B) (c : ℝ) (j : κ) : shift o (c • Bᵀ) j = 0 := by
  unfold shift
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : o = some i
  · rw [if_pos hi]
    have := congrFun (congrFun h.frame i) i
    rw [Matrix.diagonal_apply_eq, if_pos hi, Matrix.mul_apply] at this
    have z := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => by rw [transpose_apply]; exact mul_self_nonneg _).1 this j (Finset.mem_univ j)
    rw [transpose_apply] at z
    rw [Matrix.smul_apply, transpose_apply, mul_self_eq_zero.1 z, smul_zero]
  · rw [if_neg hi]

/-- **Corollary 10, the best margin.** At squared norm at most `r = k - 1` it converges to `t = f⁻¹(δ)`. -/
theorem symmetric_margin (h : Exchangeable ρ o B) (hκ : 2 ≤ Fintype.card κ) (t0 : 0 < t) (hδ : curve ρ B t = δ)
    {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ)) {ε : ℝ} (ε0 : 0 < ε) :
    Tendsto (fun j => (data ρ (N j) (D j)).real {x | ¬(ENNReal.ofReal (t - ε) < best o (Fintype.card κ - 1) x ∧ best o (Fintype.card κ - 1) x < ENNReal.ofReal (t + ε))}) atTop (𝓝 0) := by
  have δ0 : 0 < δ := hδ ▸ curve_pos h hκ t0.le
  have fin : worth ρ o δ (even κ 1) < ⊤ := (curve_finite h hκ δ0).2 (hδ ▸ curve_strict h hκ (mem_Ici.2 le_rfl) t0.le t0)
  obtain ⟨s, -, s0, -, es, -, w⟩ := curve_inverse h hκ δ0 fin
  have st : s = t := (curve_strict h hκ).injOn (mem_Ici.2 s0.le) (mem_Ici.2 t0.le) (es.trans hδ.symm)
  have r0 := size_pos hκ
  have lim : (ENNReal.ofReal (Fintype.card κ - 1) / worth ρ o δ (even κ 1)) ^ (1 / 2 : ℝ) = ENNReal.ofReal t := by
    rw [w, st, ← ENNReal.ofReal_div_of_pos (by positivity), div_div_cancel₀ r0.ne', ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq t0.le]
  have U : Ioo (ENNReal.ofReal (t - ε)) (ENNReal.ofReal (t + ε)) ∈ 𝓝 ((ENNReal.ofReal (Fintype.card κ - 1) / worth ρ o δ (even κ 1)) ^ (1 / 2 : ℝ)) := by
    rw [lim]
    refine Ioo_mem_nhds ((ENNReal.ofReal_lt_ofReal_iff t0).2 (by linarith)) ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  have := best_margin h.model δ0 hκ hN hD r0 U
  simpa only [mem_Ioo] using this

theorem gram_split {X Y C : Matrix κ κ ℝ} {a c ε : ℝ} (e : a + c = 1) (h1 : sqn (X - a • C) < ε / 4) (h2 : sqn (Y - c • C) < ε / 4) : sqn (X + Y - C) < ε := by
  have eq : X + Y - C = (X - a • C) + (Y - c • C) := by
    have : C = (a + c) • C := by rw [e, one_smul]
    conv_lhs => rw [this]
    rw [add_smul]; abel
  have := sqn_two_le (X - a • C) (Y - c • C)
  rw [← eq] at this
  linarith

theorem Exchangeable.follow_gram (h : Exchangeable ρ o B) {c : ℝ} (hc : B = 0 → c = 0) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ θ, 0 < θ ∧ ∀ L : Matrix η κ ℝ, sqn (L - c • Bᵀ) < θ → sqn ((paid o L)ᵀ * paid o L - c ^ 2 • cent κ) < ε := by
  have c0 : Continuous fun L : Matrix η κ ℝ => (paid o L)ᵀ * paid o L - c ^ 2 • cent κ := (((paid_cont o).matrix_transpose).matrix_mul (paid_cont o)).sub continuous_const
  refine coef_near (F := fun L : Matrix η κ ℝ => sqn ((paid o L)ᵀ * paid o L - c ^ 2 • cent κ)) (continuous_sqn.comp c0) ?_ ε0
  rw [h.signal_gram c hc, sub_self]
  unfold sqn
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [Matrix.zero_apply]; norm_num

theorem Exchangeable.follow_shift (h : Exchangeable ρ o B) (c : ℝ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ θ, 0 < θ ∧ ∀ L : Matrix η κ ℝ, sqn (L - c • Bᵀ) < θ → ∑ j, shift o L j ^ 2 < ε := by
  have c2 : Continuous fun L : Matrix η κ ℝ => ∑ j, shift o L j ^ 2 := by
    refine continuous_finsetSum _ fun j _ => Continuous.pow (continuous_finsetSum _ fun i _ => ?_) 2
    by_cases hi : o = some i
    · simp only [if_pos hi]; exact continuous_id.matrix_elem i j
    · simp only [if_neg hi]; exact continuous_const
  exact coef_near c2 (Finset.sum_eq_zero fun j _ => by rw [h.signal_shift]; norm_num) ε0

/-- The Gram matrix of all paid coefficients and the intercept follow the parameters. -/
theorem Exchangeable.follow (h : Exchangeable ρ o B) (hb : B = 0 → b = 0) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ θ, 0 < θ ∧ θ ≤ ε / 4 ∧ ∀ (d : ℕ) (Q : Matrix (Fin d) κ ℝ) (L : Matrix η κ ℝ), sqn (Qᵀ * Q - shrink b ^ 2 • cent κ) < θ → sqn (L - (shrink b * b) • Bᵀ) < θ →
      sqn (paidGram o Q L - cent κ) < ε ∧ ∑ j, shift o L j ^ 2 < ε := by
  obtain ⟨ε₁, a1, b1⟩ := h.follow_gram (c := shrink b * b) (fun hB => by rw [hb hB, mul_zero]) (show 0 < ε / 4 by positivity)
  obtain ⟨ε₂, a2, b2⟩ := h.follow_shift (shrink b * b) ε0
  refine ⟨min (ε / 4) (min ε₁ ε₂), lt_min (by positivity) (lt_min a1 a2), min_le_left _ _, fun d Q L n1 n2 => ⟨?_, b2 L (n2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩⟩
  exact gram_split (shrink_sq b) (n1.trans_le (min_le_left _ _)) (b1 L (n2.trans_le ((min_le_right _ _).trans (min_le_left _ _))))

/-- **Corollary 10, the limits of asymptotically maximizing fits.** Here `b` is the minimizer at `t` and `q = 1 / √(1 + b²)`. For fits
with squared norm at most `c j → r` and margins `m j → t` the noise Gram matrix converges to `q²` and the signal to `q b`, both in contrast coordinates.
The Gram matrix of all paid coefficients converges to the identity and the intercept to zero. The training scores and the scores on a new row
converge in quadratic distance to `q Π(Z + b T)` and `q (Z + b T)`, jointly with the marks and the label. -/
theorem symmetric_fits (h : Exchangeable ρ o B) (hκ : 2 ≤ Fintype.card κ) (t0 : 0 < t) (hδ : curve ρ B t = δ) (hb : B = 0 → b = 0) (e : value ρ B t b = curve ρ B t)
    {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ))
    {m c : ℕ → ℝ} (hm : Tendsto m atTop (𝓝 t)) (hc : Tendsto c atTop (𝓝 (Fintype.card κ - 1))) {ε : ℝ} (ε0 : 0 < ε) :
    Tendsto (fun j => (data ρ (N j) (D j)).real {x | ∃ Q L, Holds (even κ (m j)) x Q L ∧ charge o Q L ≤ c j ∧
      (ε ≤ sqn (Qᵀ * Q - shrink b ^ 2 • cent κ) ∨ ε ≤ sqn (L - (shrink b * b) • Bᵀ) ∨ ε ≤ sqn (paidGram o Q L - cent κ) ∨ ε ≤ ∑ j, shift o L j ^ 2 ∨
        ENNReal.ofReal ε ≤ W2 (trained x.1 (scores x Q L)) (pairLaw ρ (trainScore B b t)) ∨
        ENNReal.ofReal ε < W2 (fresh ρ Q L) (pairLaw ρ (freshScore B b)))}) atTop (𝓝 0) := by
  have δ0 : 0 < δ := hδ ▸ curve_pos h hκ t0.le
  obtain ⟨r, op, e1, e2⟩ := h.opt hκ t0 hb e hδ
  have tq : t * (shrink b / t) = shrink b := by field_simp
  obtain ⟨θ, θ0, θ1, foll⟩ := h.follow hb ε0
  have hc' : Tendsto c atTop (𝓝 (t ^ 2 * ((Fintype.card κ - 1) / t ^ 2))) := by rwa [mul_div_cancel₀ _ (pow_pos t0 2).ne']
  have main := margin_fits h.model δ0 hκ op hN hD t0 hm hc' θ0
  have p2 : (fun ω => t • plain ((shrink b / t) ^ 2 • cent κ) ((shrink b / t * b) • Bᵀ) ω) = freshScore B b := funext e2
  have g1 : t ^ 2 • (shrink b / t) ^ 2 • cent κ = shrink b ^ 2 • cent κ := by rw [smul_smul, ← mul_pow, tq]
  have g2 : t • (shrink b / t * b) • Bᵀ = (shrink b * b) • Bᵀ := by rw [smul_smul, ← mul_assoc, tq]
  rw [pairLaw_congr e1, p2, g1, g2] at main
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_) main
  have pd := data_prob (ρ := ρ) (N j) (D j)
  refine measureReal_mono fun x hx => ?_
  obtain ⟨Q, L, h1, h2, h3⟩ := hx
  refine ⟨Q, L, h1, h2, ?_⟩
  by_contra hcon
  rw [not_or, not_or, not_or, not_le, not_le, not_le, not_lt] at hcon
  obtain ⟨n1, n2, n3, n4⟩ := hcon
  obtain ⟨k1, k2⟩ := foll _ Q L n1 n2
  rcases h3 with h3 | h3 | h3 | h3 | h3 | h3
  · linarith
  · linarith
  · exact absurd h3 (not_le.2 k1)
  · exact absurd h3 (not_le.2 k2)
  · exact absurd (h3.trans n3.le) (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff ε0).2 (by linarith)))
  · exact absurd (h3.trans_le n4) (not_lt.2 (ENNReal.ofReal_le_ofReal (by linarith)))

end MNL
