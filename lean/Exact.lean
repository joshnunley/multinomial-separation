import Value
import Tighten
import Split
import Sufficiency

/-! **Exact fits of the data.** A witness at a slightly smaller ratio gives fits of all but a few
columns whose rows are close to their targets. The reserved columns repair every row. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

section distance
variable {ι s : Type} [Fintype ι] [Fintype s]

/-- A matrix as a point of a Euclidean space. -/
def frob (S : Matrix ι s ℝ) : EuclideanSpace ℝ (ι × s) := WithLp.toLp 2 fun p => S p.1 p.2

theorem frob_norm (S : Matrix ι s ℝ) : ‖frob S‖ = √(sqn S) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  unfold sqn frob
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp

theorem frob_dist (S T : Matrix ι s ℝ) : dist (frob S) (frob T) = √(sqn (S - T)) := by
  rw [dist_eq_norm, ← frob_norm]
  congr 1

theorem frob_cont : Continuous (frob (ι := ι) (s := s)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => ?_)
  exact (continuous_apply p.2).comp (continuous_apply p.1)

/-- The distance to a convex closed set is convex. -/
theorem infDist_convex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} (hK : Convex ℝ K) (ne : K.Nonempty) {x y : E} {a b : ℝ}
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (hab : a + b = 1) : Metric.infDist (a • x + b • y) K ≤ a * Metric.infDist x K + b * Metric.infDist y K := by
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  obtain ⟨u, hu, h1⟩ := (Metric.infDist_lt_iff ne).1 (show Metric.infDist x K < Metric.infDist x K + ε by linarith)
  obtain ⟨v, hv, h2⟩ := (Metric.infDist_lt_iff ne).1 (show Metric.infDist y K < Metric.infDist y K + ε by linarith)
  refine (Metric.infDist_le_dist_of_mem (hK hu hv a0 b0 hab)).trans ?_
  have e : a • x + b • y - (a • u + b • v) = a • (x - u) + b • (y - v) := by module
  rw [dist_eq_norm] at h1 h2 ⊢
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg a0, Real.norm_of_nonneg b0]
  have := mul_le_mul_of_nonneg_left h1.le a0
  have := mul_le_mul_of_nonneg_left h2.le b0
  have : ε = a * ε + b * ε := by rw [← add_mul, hab, one_mul]
  linarith

end distance

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]

/-- Score matrices all of whose rows keep the margins. -/
def targets (m : κ → κ → ℝ) {n : ℕ} (l : Fin n → κ) : Set (EuclideanSpace ℝ (Fin n × κ)) := {y | ∀ i, Keeps m (l i) fun j => y (i, j)}

theorem targets_closed (m : κ → κ → ℝ) {n : ℕ} (l : Fin n → κ) : IsClosed (targets m l) := by
  have : targets m l = ⋂ i, (fun y : EuclideanSpace ℝ (Fin n × κ) => fun j => y (i, j)) ⁻¹' {y | Keeps m (l i) y} := by
    ext y; simp [targets]
  rw [this]
  exact isClosed_iInter fun i => (keeps_closed m (l i)).preimage (continuous_pi fun j => PiLp.continuous_apply 2 _ (i, j))

theorem targets_convex (m : κ → κ → ℝ) {n : ℕ} (l : Fin n → κ) : Convex ℝ (targets m l) := fun x hx y hy a b a0 b0 hab i => by
  have h1 : (fun j => x (i, j)) ∈ {y | Keeps m (l i) y} := hx i
  have h2 : (fun j => y (i, j)) ∈ {y | Keeps m (l i) y} := hy i
  exact keeps_convex m (l i) h1 h2 a0 b0 hab

theorem targets_nonempty (m : κ → κ → ℝ) {n : ℕ} (l : Fin n → κ) : (targets m l).Nonempty := by
  obtain ⟨B, -, hB⟩ := margin_bound m
  refine ⟨WithLp.toLp 2 fun p => if p.2 = l p.1 then B else 0, fun i j hj => ?_⟩
  simp only [if_true, if_neg hj, sub_zero]
  exact (le_abs_self _).trans (hB _ _)

/-- The root mean square distance of the rows to their targets. -/
def missBy (m : κ → κ → ℝ) (L : Matrix η κ ℝ) (n : ℕ) (τ : Rows η κ n) (S : Matrix (Fin n) κ ℝ) : ℝ :=
  1 / √n * Metric.infDist (frob (S + marks τ * L)) (targets m fun i => (τ i).2)

theorem dist_joint (m : κ → κ → ℝ) (n : ℕ) : Continuous fun q : (Fin n → κ) × EuclideanSpace ℝ (Fin n × κ) => Metric.infDist q.2 (targets m q.1) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  have h1 : ∀ᶠ p : (Fin n → κ) × EuclideanSpace ℝ (Fin n × κ) in 𝓝 q, p.1 = q.1 := by
    have h2 : ({q.1} : Set (Fin n → κ)) ∈ 𝓝 q.1 := by
      have : ({q.1} : Set (Fin n → κ)) = Set.pi univ fun i => {q.1 i} := by ext p; simp [funext_iff]
      rw [this]
      exact set_pi_mem_nhds finite_univ fun i _ => (isOpen_discrete _).mem_nhds rfl
    exact continuous_fst.continuousAt.eventually h2
  have h3 : ContinuousAt (fun p : (Fin n → κ) × EuclideanSpace ℝ (Fin n × κ) => Metric.infDist p.2 (targets m q.1)) q :=
    ((Metric.continuous_infDist_pt (targets m q.1)).comp continuous_snd).continuousAt
  exact h3.congr (h1.mono fun p hp => by simp only [hp])

theorem missBy_cont (m : κ → κ → ℝ) (L : Matrix η κ ℝ) (n : ℕ) : Continuous fun z : Rows η κ n × Matrix (Fin n) κ ℝ => missBy m L n z.1 z.2 := by
  have c2 : Continuous fun z : Rows η κ n × Matrix (Fin n) κ ℝ => fun i => (z.1 i).2 :=
    continuous_pi fun i => continuous_snd.comp ((continuous_apply i).comp continuous_fst)
  have c4 : Continuous fun z : Rows η κ n × Matrix (Fin n) κ ℝ => z.2 + marks z.1 * L :=
    continuous_snd.add ((marks_cont.comp continuous_fst).matrix_mul continuous_const)
  have c3 : Continuous fun z : Rows η κ n × Matrix (Fin n) κ ℝ => frob (z.2 + marks z.1 * L) := frob_cont.comp c4
  have c5 : Continuous fun z : Rows η κ n × Matrix (Fin n) κ ℝ => ((fun i => (z.1 i).2 : Fin n → κ), frob (z.2 + marks z.1 * L)) := c2.prodMk c3
  have c6 := Continuous.comp (dist_joint m n) c5
  exact c6.const_mul (1 / √n)

theorem missBy_family (m : κ → κ → ℝ) (L : Matrix η κ ℝ) (n : ℕ) : Family n (missBy m L n) 1 where
  cont := missBy_cont m L n
  conv := fun τ => by
    refine ⟨convex_univ, fun x _ y _ a b a0 b0 hab => ?_⟩
    have e : frob (a • x + b • y + marks τ * L) = a • frob (x + marks τ * L) + b • frob (y + marks τ * L) := by
      have : a • x + b • y + marks τ * L = a • (x + marks τ * L) + b • (y + marks τ * L) := by
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
      rw [this]
      rfl
    unfold missBy
    rw [e]
    have := mul_le_mul_of_nonneg_left (infDist_convex (targets_convex m fun i => (τ i).2) (targets_nonempty m _) (x := frob (x + marks τ * L)) (y := frob (y + marks τ * L)) a0 b0 hab)
      (show 0 ≤ 1 / √(n : ℝ) by positivity)
    simp only [smul_eq_mul]
    linarith
  lip := fun τ B B' => by
    unfold missBy
    rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ 1 / √(n : ℝ) by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e : B - B' = (B + marks τ * L) - (B' + marks τ * L) := by abel
    rw [e, ← frob_dist, ← Real.dist_eq]
    exact (Metric.lipschitz_infDist_pt _).dist_le_mul _ _ |>.trans (by simp)

/-- Removing the mean over the classes. -/
def cent (κ : Type) [Fintype κ] [DecidableEq κ] : Matrix κ κ ℝ := 1 - Matrix.of fun _ _ => (Fintype.card κ : ℝ)⁻¹

theorem cent_flat [Nonempty κ] : Flat (cent κ) := by
  have : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  ext i
  rw [cent, sub_mulVec, one_mulVec]
  simp [mulVec, dotProduct, this]

theorem mul_cent {ι : Type} (M : Matrix ι κ ℝ) (i : ι) (j : κ) : (M * cent κ) i j = M i j - (∑ k, M i k) * (Fintype.card κ : ℝ)⁻¹ := by
  rw [cent, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply, Finset.sum_mul]
  rfl

variable {o : Option η} {m m' : κ → κ → ℝ} {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ}

/-- **Repairing every row.** -/
theorem mend [Nonempty κ] {n a b : ℕ} (hn : 0 < n) {τ : Rows η κ n} {X : Matrix (Fin n) (Fin a) ℝ} {B : Matrix (Fin n) (Fin b) ℝ} {Q : Matrix (Fin a) κ ℝ} {C e s ε : ℝ}
    (fA : Flat A) (fL : Flat L) (hQ : Q ∈ cap A a) (C0 : 0 < C) (e0 : 0 ≤ e) (hF : missBy m' L n τ (X * Q) ≤ e) (hB : Mends B C)
    (hs : 2 * (C * e) ≤ s) (hm : ∀ i j, m i j + s ≤ m' i j) (hε : C ^ 2 * e ^ 2 * sqn (cent κ) ≤ ε) :
    ∃ Q' L', Holds m (τ, beside (X, B)) Q' L' ∧ charge o Q' L' ≤ cost o A L + ε := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨y, hy, h1⟩ := (targets_closed m' fun i => (τ i).2).exists_infDist_eq_dist (targets_nonempty m' _) (frob (X * Q + marks τ * L))
  let Y : Matrix (Fin n) κ ℝ := Matrix.of fun i j => y (i, j)
  have eY : frob Y = y := by ext p; rfl
  obtain ⟨E, hE⟩ : ∃ E, E = Y - (X * Q + marks τ * L) := ⟨_, rfl⟩
  have sE : √(sqn E / n) ≤ e := by
    unfold missBy at hF
    rw [h1, ← eY, dist_comm, frob_dist, ← hE] at hF
    rw [Real.sqrt_div (sqn_nonneg _), div_eq_inv_mul, ← one_div]
    exact hF
  have sE2 : sqn E / n ≤ e ^ 2 := (Real.sqrt_le_left e0).1 sE
  obtain ⟨W, Z, g1, g2, g3⟩ := hB.columns C0 E
  have fQ : Flat Q := by
    have := hQ 1
    rw [show A *ᵥ 1 = 0 from fA, dotProduct_zero] at this
    exact dotProduct_self_eq_zero.1 (le_antisymm this (len_nonneg _))
  have fW : Flat (W * cent κ) := by
    unfold Flat
    rw [← mulVec_mulVec, show cent κ *ᵥ 1 = 0 from cent_flat, mulVec_zero]
  refine ⟨above Q (W * cent κ), L, ⟨?_, fL, fun i j hj => ?_⟩, ?_⟩
  · ext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · have := congrFun fQ i
      simpa [above, mulVec, dotProduct] using this
    · have := congrFun fW i
      simpa [above, mulVec, dotProduct] using this
  · have k : m' (τ i).2 j ≤ Y i (τ i).2 - Y i j := hy i j hj
    have e1 : ∀ j, scores (τ, beside (X, B)) (above Q (W * cent κ)) L i j = Y i j - Z i j - (∑ k, (B * W) i k) * (Fintype.card κ : ℝ)⁻¹ := fun j => by
      unfold scores
      change (beside (X, B) * above Q (W * cent κ) + marks τ * L) i j = _
      rw [beside_mul, ← Matrix.mul_assoc, Matrix.add_apply, Matrix.add_apply, mul_cent]
      have h2 := congrFun (congrFun (hE.symm.trans g1) i) j
      rw [Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply] at h2
      linarith
    have z1 := (abs_le.1 ((g3 i (τ i).2).trans (mul_le_mul_of_nonneg_left sE C0.le))).2
    have z2 := (abs_le.1 ((g3 i j).trans (mul_le_mul_of_nonneg_left sE C0.le))).1
    have := hm (τ i).2 j
    change m (τ i).2 j ≤ _
    rw [e1, e1]
    linarith
  · unfold charge cost
    rw [sqn_above]
    have h2 := cap_size hQ
    have h3 : sqn (W * cent κ) ≤ C ^ 2 * e ^ 2 * sqn (cent κ) := (sqn_mul _ _).trans
      (mul_le_mul_of_nonneg_right (g2.trans (mul_le_mul_of_nonneg_left sE2 (sq_nonneg C))) (sqn_nonneg _))
    linarith

variable {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ δ' : ℝ}

/-- The distance to the targets is small on all but the reserved columns. -/
theorem near_targets (d0 : 0 < δ') (h : Passes ρ δ' m' A L) {N a : ℕ → ℕ} (hN : Tendsto N atTop atTop) (ha : Tendsto (fun j => (a j : ℝ) / N j) atTop (𝓝 δ')) {e : ℝ} (e0 : 0 < e) :
    Tendsto (fun j => (data ρ (N j) (a j)).real {x | ∀ Q ∈ cap A (a j), e < missBy m' L (N j) x.1 (x.2 * Q)}) atTop (𝓝 0) := by
  obtain ⟨r, h1, h2⟩ := h
  have := sufficiency d0 h1 hN ha one_pos (fun j => missBy_family m' L (N j)) (c := 0) (fun ε ε0 => ?_) e0
  · simpa using this
  refine tendsto_const_nhds.congr fun j => ?_
  symm
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
  left
  have ae1 : ∀ᵐ w ∂(Measure.pi fun _ : Fin (N j) => base κ ρ), ∀ i, Keeps m' (w i).2.2 (root A *ᵥ (w i).1 + Lᵀ *ᵥ (w i).2.1 + r (seen A (w i))) :=
    ae_all_iff.2 fun i => (measurePreserving_eval (fun _ : Fin (N j) => base κ ρ) i).quasiMeasurePreserving.ae h2
  refine measure_mono_null (fun w hw => ?_) (ae_iff.1 ae1)
  intro hcon
  have hw : 0 + ε ≤ missBy m' L (N j) (fun i => (w i).2) (ideal A r w) := hw
  have z : missBy m' L (N j) (fun i => (w i).2) (ideal A r w) = 0 := by
    unfold missBy
    rw [Metric.infDist_zero_of_mem, mul_zero]
    intro i j' hj
    have e1 : ∀ j', frob (ideal A r w + marks (fun i => (w i).2) * L) (i, j') = (root A *ᵥ (w i).1 + Lᵀ *ᵥ (w i).2.1 + r (seen A (w i))) j' := fun j' => by
      change (root A *ᵥ (w i).1 + r (seen A (w i))) j' + (marks (fun i => (w i).2) * L) i j' = _
      have : (marks (fun i => (w i).2) * L) i j' = (Lᵀ *ᵥ (w i).2.1) j' := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [this, Pi.add_apply, Pi.add_apply, Pi.add_apply]
      ring
    change _ ≤ frob (ideal A r w + marks (fun i => (w i).2) * L) (i, (w i).2.2) - frob (ideal A r w + marks (fun i => (w i).2) * L) (i, j')
    rw [e1, e1]
    exact hcon i j' hj
  rw [z] at hw
  linarith

/-- **Exact sufficiency.** -/
theorem exact_fit (d0 : 0 < δ') (dd : δ' < δ) (h : Passes ρ δ' m' A L) (fA : Flat A) (fL : Flat L) {s : ℝ} (s0 : 0 < s) (hm : ∀ i j, m i j + s ≤ m' i j)
    {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ)) {ε : ℝ} (ε0 : 0 < ε) :
    Tendsto (fun j => (data ρ (N j) (D j)).real {x | ¬∃ Q L', Holds m x Q L' ∧ charge o Q L' ≤ cost o A L + ε}) atTop (𝓝 0) := by
  have ne : Nonempty κ := by
    obtain ⟨b⟩ := nonempty_of_isProbabilityMeasure ρ
    exact ⟨b.2⟩
  have hN' : Tendsto (fun j => (N j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  obtain ⟨C, c, C0, c0, hC⟩ := correct_margin (sub_pos.2 dd)
  obtain ⟨e, e0, e1, e2⟩ : ∃ e : ℝ, 0 < e ∧ 2 * (C * e) ≤ s ∧ C ^ 2 * e ^ 2 * sqn (cent κ) ≤ ε := by
    have t1 : Tendsto (fun e : ℝ => 2 * (C * e)) (𝓝[>] 0) (𝓝 (2 * (C * 0))) := ((by fun_prop : Continuous fun e : ℝ => 2 * (C * e)).tendsto 0).mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (fun e : ℝ => C ^ 2 * e ^ 2 * sqn (cent κ)) (𝓝[>] 0) (𝓝 (C ^ 2 * 0 ^ 2 * sqn (cent κ))) :=
      ((by fun_prop : Continuous fun e : ℝ => C ^ 2 * e ^ 2 * sqn (cent κ)).tendsto 0).mono_left nhdsWithin_le_nhds
    have := (t1.eventually_lt_const (show 2 * (C * 0) < s by simpa using s0)).and ((t2.eventually_lt_const (show C ^ 2 * 0 ^ 2 * sqn (cent κ) < ε by simpa using ε0)).and self_mem_nhdsWithin)
    obtain ⟨e, h1, h2, h3⟩ := this.exists
    exact ⟨e, h3, h1.le, h2.le⟩
  let a : ℕ → ℕ := fun j => ⌊δ' * N j⌋₊
  let b : ℕ → ℕ := fun j => D j - a j
  have ha : Tendsto (fun j => (a j : ℝ) / N j) atTop (𝓝 δ') := (tendsto_nat_floor_mul_div_atTop d0.le).comp hN'
  have t1 := near_targets d0 h hN ha e0
  have t2 : Tendsto (fun j => 2 * Real.exp (-(c * N j))) atTop (𝓝 0) := by
    have : Tendsto (fun j => -(c * N j)) atTop atBot := tendsto_neg_atTop_atBot.comp (hN'.const_mul_atTop c0)
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul 2
  have t3 := t1.add t2
  rw [add_zero] at t3
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ t3
  have lim : Tendsto (fun j => (D j : ℝ) / N j - (a j : ℝ) / N j) atTop (𝓝 (δ - δ')) := hD.sub ha
  filter_upwards [hN.eventually_gt_atTop 0, lim.eventually_const_lt (show (δ - δ') / 2 < δ - δ' by linarith), lim.eventually_lt_const (show δ - δ' < 2 * (δ - δ') by linarith)] with j h1 h2 h3
  have n0 : (0 : ℝ) < N j := by exact_mod_cast h1
  rw [← sub_div] at h2 h3
  rw [lt_div_iff₀ n0] at h2
  rw [div_lt_iff₀ n0] at h3
  have le1 : a j ≤ D j := by
    have : (0 : ℝ) < D j - a j := lt_trans (by have := sub_pos.2 dd; positivity) h2
    exact_mod_cast (sub_pos.1 this).le
  have cb : ((b j : ℕ) : ℝ) = D j - a j := by simp only [b]; rw [Nat.cast_sub le1]
  have eD : D j = a j + b j := (Nat.add_sub_cancel' le1).symm
  have g := hC (N j) (b j) h1 (by rw [cb]; exact h2.le) (by rw [cb]; exact h3.le)
  let bad : ∀ d, ℝ := fun d => (data ρ (N j) d).real {x | ¬∃ Q L', Holds m x Q L' ∧ charge o Q L' ≤ cost o A L + ε}
  change bad (D j) ≤ _
  rw [eD]
  let S1 : Set (Sample η κ (N j) (a j)) := {x | ∀ Q ∈ cap A (a j), e < missBy m' L (N j) x.1 (x.2 * Q)}
  let S2 : Set (Matrix (Fin (N j)) (Fin (b j)) ℝ) := {B | ¬Mends B C}
  have cover : {z : Sample η κ (N j) (a j) × Matrix (Fin (N j)) (Fin (b j)) ℝ | (z.1.1, beside (z.1.2, z.2)) ∈
      {x : Sample η κ (N j) (a j + b j) | ¬∃ Q L', Holds m x Q L' ∧ charge o Q L' ≤ cost o A L + ε}} ⊆ S1 ×ˢ univ ∪ univ ×ˢ S2 := fun z hz => by
    by_contra hcon
    simp only [mem_union, mem_prod, mem_univ, and_true, true_and, not_or] at hcon
    obtain ⟨g1, g2⟩ := hcon
    have g1 : ¬∀ Q ∈ cap A (a j), e < missBy m' L (N j) z.1.1 (z.1.2 * Q) := g1
    push Not at g1
    obtain ⟨Q, hQ, g3⟩ := g1
    exact hz (mend h1 fA fL hQ C0 e0.le g3 (not_not.1 g2) e1 hm e2)
  have key : data ρ (N j) (a j + b j) {x | ¬∃ Q L', Holds m x Q L' ∧ charge o Q L' ≤ cost o A L + ε} ≤ data ρ (N j) (a j) S1 + gmat (Fin (N j)) (Fin (b j)) S2 := by
    refine (data_split_le _ _ _ _).trans ((measure_mono cover).trans ((measure_union_le _ _).trans ?_))
    rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul]
  have key2 := ENNReal.toReal_mono (by finiteness) key
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at key2
  refine key2.trans (add_le_add le_rfl ?_)
  refine (ENNReal.toReal_mono (by finiteness) g).trans ?_
  rw [ENNReal.toReal_ofReal (by positivity)]

end MNL
