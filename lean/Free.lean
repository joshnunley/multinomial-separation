import Absorb

/-! **Uniqueness of a free intercept.** If two optimal fits had different intercepts, the comparisons
between groups of labels with equal shifts would be slack and could be dropped. The groups then
decouple, and an independent normal variable on a rival group breaks the dropped comparisons. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ} {r : (κ → ℝ) × Row η κ → κ → ℝ}

/-- The marks alone never separate two labels. -/
theorem no_still (hρ : Model ρ o) (hκ : 2 ≤ Fintype.card κ) {t : ℝ} (t0 : 0 < t) : ¬Passes ρ δ (even κ t) 0 L := fun h => by
  have k := h.still
  have all : ∀ i, ∀ᵐ b ∂ρ, Keeps (even κ t) i (Lᵀ *ᵥ b.1) := fun i => by
    have mS : MeasurableSet {T : η → ℝ | ¬Keeps (even κ t) i (Lᵀ *ᵥ T)} :=
      (((keeps_closed (even κ t) i).preimage (mulVec_cont Lᵀ)).measurableSet).compl
    have z : ρ {b | b.1 ∈ {T : η → ℝ | ¬Keeps (even κ t) i (Lᵀ *ᵥ T)} ∧ b.2 = i} = 0 := measure_mono_null (fun b hb => by
      obtain ⟨h1, h2⟩ := hb
      intro h3
      have h3 : Keeps (even κ t) b.2 (Lᵀ *ᵥ b.1) := h3
      exact h1 (h2 ▸ h3)) (ae_iff.1 k)
    exact ae_iff.2 (hρ.overlap i _ mS z)
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card κ by omega)
  obtain ⟨b, h1, h2⟩ := ((all i).and (all j)).exists
  have h3 : t ≤ (Lᵀ *ᵥ b.1) i - (Lᵀ *ᵥ b.1) j := h1 j hij.symm
  have h4 : t ≤ (Lᵀ *ᵥ b.1) j - (Lᵀ *ᵥ b.1) i := h2 i hij
  linarith

/-- **A strict budget** with explicit control of every gap. -/
theorem Fit.slack (δ0 : 0 < δ) (h1 : Fit ρ δ A r) {e : ℝ} (e0 : 0 < e) :
    ∃ (δ' : ℝ) (R' : (κ → ℝ) × Row η κ → κ → ℝ), 0 < δ' ∧ δ' < δ ∧
      Fits ρ δ' ((1 + e) ^ 2 • A) (base κ ρ) (fun ω => ((1 + e) • (1 : Matrix κ κ ℝ)) *ᵥ (root A *ᵥ ω.1)) Prod.snd R' ∧
      ∀ (L : Matrix η κ ℝ) ω i j, (1 + e) * (out A L r ω i - out A L r ω j) - e / 2 ≤
        (((1 + e) • (1 : Matrix κ κ ℝ)) *ᵥ (root A *ᵥ ω.1) + ((1 + e) • L)ᵀ *ᵥ ω.2.1 + R' ω) i -
          (((1 + e) • (1 : Matrix κ κ ℝ)) *ᵥ (root A *ᵥ ω.1) + ((1 + e) • L)ᵀ *ᵥ ω.2.1 + R' ω) j := by
  let R : (κ → ℝ) × Row η κ → κ → ℝ := fun ω => r (seen A ω)
  let θ : (κ → ℝ) × Row η κ → ℝ := fun ω => e / (4 * (1 + e) * (1 + nm (R ω)))
  have den : ∀ ω, 0 < 4 * (1 + e) * (1 + nm (R ω)) := fun ω => by have := nm_nonneg (R ω); positivity
  have θ0 : ∀ ω, 0 < θ ω := fun ω => div_pos e0 (den ω)
  have θ1 : ∀ ω, θ ω ≤ 1 := fun ω => by
    simp only [θ]
    rw [div_le_one (den ω)]
    have := nm_nonneg (R ω)
    nlinarith
  have θR : ∀ ω, (1 + e) * θ ω * nm (R ω) ≤ e / 4 := fun ω => by
    have p := nm_nonneg (R ω)
    have e1 : (1 + e) * θ ω * nm (R ω) = e / 4 * (nm (R ω) / (1 + nm (R ω))) := by simp only [θ]; field_simp
    rw [e1]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]
    linarith
  have mR : Measurable R := h1.2.mR
  have mθ : Measurable θ := measurable_const.div (((nm_meas.comp mR).const_add 1).const_mul _)
  obtain ⟨s2, δ', d0, d1, hb⟩ := strict_budget δ0 h1.2.psd h1.2.sq h1.2.budget (q := fun ω => 1 - θ ω) (measurable_const.sub mθ)
    (fun ω => sub_nonneg.2 (θ1 ω)) fun ω => by linarith [θ0 ω]
  have f := h1.2.push ((1 + e) • (1 : Matrix κ κ ℝ))
  have e1 : ((1 + e) • (1 : Matrix κ κ ℝ)) * A * ((1 + e) • (1 : Matrix κ κ ℝ))ᵀ = (1 + e) ^ 2 • A := by
    rw [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, sq]
  rw [e1] at f
  let R' : (κ → ℝ) × Row η κ → κ → ℝ := fun ω => (1 + e) • ((1 - θ ω) • R ω)
  refine ⟨δ', R', d0, d1, ?_, fun L ω i j => ?_⟩
  · have mR' : Measurable R' := Measurable.const_smul (g := fun ω => (1 - θ ω) • R ω) ((measurable_const.sub mθ).smul mR) (1 + e)
    refine ⟨f.psd, f.mN, f.mb, mR', f.law, s2.const_smul (1 + e), fun v => ?_⟩
    have e2 : ∀ ω, (v ⬝ᵥ R' ω) ^ 2 = (1 + e) ^ 2 * (v ⬝ᵥ ((1 - θ ω) • R ω)) ^ 2 := fun ω => by
      simp only [R']
      rw [dotProduct_smul (1 + e), smul_eq_mul, mul_pow]
    simp only [e2]
    rw [integral_const_mul, smul_mulVec, dotProduct_smul, smul_eq_mul]
    have := mul_le_mul_of_nonneg_left (hb v) (sq_nonneg (1 + e))
    linarith
  · have g := spread_le (R ω) i j
    have t := θR ω
    have t0 : 0 ≤ (1 + e) * θ ω := by have := θ0 ω; positivity
    have g2 := mul_le_mul_of_nonneg_left g t0
    have ex : ∀ i, (((1 + e) • (1 : Matrix κ κ ℝ)) *ᵥ (root A *ᵥ ω.1) + ((1 + e) • L)ᵀ *ᵥ ω.2.1 + R' ω) i =
        (1 + e) * out A L r ω i - (1 + e) * θ ω * R ω i := fun i => by
      simp only [R', R, out, smul_mulVec, one_mulVec, transpose_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [ex, ex]
    linarith

/-- Unit margins within the groups of labels on which `β` agrees. -/
def loose (β : κ → ℝ) (l : κ) : Set (κ → ℝ) := {y | ∀ j, j ≠ l → β j = β l → 1 ≤ y l - y j}

theorem loose_closed (β : κ → ℝ) (l : κ) : IsClosed (loose β l) := by
  have : loose β l = ⋂ j, ⋂ _ : j ≠ l, ⋂ _ : β j = β l, {y : κ → ℝ | 1 ≤ y l - y j} := by ext y; simp [loose]
  rw [this]
  exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le continuous_const ((continuous_apply l).sub (continuous_apply j))

theorem loose_convex (β : κ → ℝ) (l : κ) : Convex ℝ (loose β l) := fun x hx y hy a b a0 b0 hab j hj hb => by
  have h1 := mul_le_mul_of_nonneg_left (hx j hj hb) a0
  have h2 := mul_le_mul_of_nonneg_left (hy j hj hb) b0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

theorem wedge_closed (m : κ → κ → ℝ) (l : κ) : IsClosed (wedge m l) := keeps_closed m l
theorem wedge_convex (m : κ → κ → ℝ) (l : κ) : Convex ℝ (wedge m l) := keeps_convex m l

theorem pen_middle (L₁ L₂ : Matrix η κ ℝ) {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (hab : a + b = 1) : pen o (a • L₁ + b • L₂) ≤ a * pen o L₁ + b * pen o L₂ := by
  unfold pen
  rw [paid_add, sqn_middle _ _ hab]
  have := mul_nonneg (mul_nonneg a0 b0) (sqn_nonneg (paid o L₁ - paid o L₂))
  linarith

theorem trace_cent_le : (cent κ).trace ≤ Fintype.card κ := by
  unfold cent
  rw [trace_sub, trace_one]
  have : 0 ≤ (Matrix.of fun _ _ : κ => (Fintype.card κ : ℝ)⁻¹).trace := Finset.sum_nonneg fun _ _ => by
    simp only [Matrix.diag_apply, Matrix.of_apply]
    positivity
  linarith

/-- Square integrable vectors have square integrable norms. -/
theorem nm_two {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → κ → ℝ} (mY : Measurable Y) (h : MemLp Y 2 P) : MemLp (fun ω => nm (Y ω)) 2 P := by
  refine (memLp_two_iff_integrable_sq (nm_meas.comp mY).aestronglyMeasurable).2 ?_
  have i1 : Integrable (fun ω => ∑ i, Y ω i ^ 2) P := integrable_finsetSum _ fun i _ => (memLp_pi_iff.1 h i).integrable_sq
  refine i1.congr (Eventually.of_forall fun ω => ?_)
  change ∑ i, Y ω i ^ 2 = nm (Y ω) ^ 2
  rw [nm_sq]
  exact Finset.sum_congr rfl fun i _ => sq _

/-- Witnesses with a small deficit beyond a high level of the norm of the scores. -/
theorem high_level {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → κ → ℝ} (mY : Measurable Y) (h : MemLp Y 2 P) {e s : ℝ} (e0 : 0 < e) (s0 : 0 < s) :
    ∃ (n : ℕ) (H : Ω → ℝ), Measurable H ∧ (∀ ω, 0 ≤ H ω) ∧ MemLp H 2 P ∧ ∫ ω, H ω ^ 2 ∂P ≤ s ∧ ∀ ω, 2 * nm (Y ω) + e - n ≤ H ω := by
  have W2 : MemLp (fun ω => 2 * nm (Y ω) + e) 2 P := ((nm_two mY h).const_mul 2).add (memLp_const _)
  have W0 : ∀ ω, 0 ≤ 2 * nm (Y ω) + e := fun ω => by have := nm_nonneg (Y ω); positivity
  obtain ⟨n, hn⟩ := ((tail_lim W2 W0 one_pos).eventually_lt_const s0).exists
  have mH : Measurable fun ω => max 0 (2 * nm (Y ω) + e - n * 1) := measurable_const.max ((((nm_meas.comp mY).const_mul 2).add_const _).sub_const _)
  refine ⟨n, _, mH, fun ω => le_max_left _ _, W2.of_le mH.aestronglyMeasurable (Eventually.of_forall fun ω => ?_), hn.le, fun ω => ?_⟩
  · rw [Real.norm_of_nonneg (le_max_left _ _), Real.norm_of_nonneg (W0 ω)]
    refine max_le (W0 ω) ?_
    have : (0 : ℝ) ≤ n * 1 := by positivity
    linarith
  · have := le_max_right 0 (2 * nm (Y ω) + e - n * 1)
    linarith

/-- The scores of a fit are square integrable. -/
theorem Fits.two {δ' : ℝ} {N R : (κ → ℝ) × Row η κ → κ → ℝ} (h2 : MemLp (fun b : Row η κ => b.1) 2 ρ) {M : Matrix κ κ ℝ}
    (f : Fits ρ δ' A (base κ ρ) N Prod.snd R) (hN : ∀ ω, N ω = M *ᵥ ω.1) (L : Matrix η κ ℝ) :
    Measurable (fun ω => N ω + Lᵀ *ᵥ ω.2.1 + R ω) ∧ MemLp (fun ω => N ω + Lᵀ *ᵥ ω.2.1 + R ω) 2 (base κ ρ) := by
  refine ⟨(f.mN.add ((mulVec_cont _).measurable.comp (measurable_fst.comp measurable_snd))).add f.mR, ?_⟩
  have b1 : MemLp N 2 (base κ ρ) := by
    rw [show N = fun ω => M *ᵥ ω.1 from funext hN]
    exact memLp_mulVec M (base_two h2).1
  exact (b1.add (memLp_mulVec Lᵀ (base_two h2).2)).add f.sq

/-- A witness for the comparisons within groups gives one with finite margins across groups. -/
theorem loosen (h2 : MemLp (fun b : Row η κ => b.1) 2 ρ) (δ0 : 0 < δ) {β : κ → ℝ} {v : ℝ} (h : Meets ρ δ (loose β) A L) (hv : cost o A L < v) :
    ∃ (n : ℕ) (A' : Matrix κ κ ℝ) (L' : Matrix η κ ℝ), Passes ρ δ (fun i j => if β i = β j then 1 else -(n : ℝ)) A' L' ∧ cost o A' L' < v := by
  have ne : Nonempty κ := by
    obtain ⟨b⟩ := nonempty_of_isProbabilityMeasure ρ
    exact ⟨b.2⟩
  have ck : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  obtain ⟨e, e0, he⟩ : ∃ e : ℝ, 0 < e ∧ (1 + e) ^ 2 * cost o A L < v := by
    have t1 : Tendsto (fun u : ℝ => (1 + u) ^ 2 * cost o A L) (𝓝[>] 0) (𝓝 ((1 + 0) ^ 2 * cost o A L)) :=
      ((by fun_prop : Continuous fun u : ℝ => (1 + u) ^ 2 * cost o A L).tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨u, h1, h2⟩ := ((t1.eventually_lt_const (show (1 + 0) ^ 2 * cost o A L < v by simpa using hv)).and self_mem_nhdsWithin).exists
    exact ⟨u, h2, h1⟩
  obtain ⟨r, g1, g2⟩ := h
  obtain ⟨δ', R', d0, dd, f, gap⟩ := g1.slack δ0 e0
  have gap := gap L
  obtain ⟨a, s, a0, ha, s0, H⟩ := absorb ρ d0.le dd (half_pos e0) (show 0 < (v - (1 + e) ^ 2 * cost o A L) / (2 * Fintype.card κ) from
    div_pos (sub_pos.2 he) (by positivity))
  obtain ⟨mY, Y2⟩ := f.two h2 (M := ((1 + e) • (1 : Matrix κ κ ℝ)) * root A) (fun ω => mulVec_mulVec _ _ _) ((1 + e) • L)
  obtain ⟨n, D, mD, D0, D2, hD, Dn⟩ := high_level mY Y2 (half_pos e0) s0
  refine ⟨n, _, _, H _ (base κ ρ) _ R' Prod.snd D _ ((1 + e) • L) _ f mD D0 D2 hD ?_, ?_⟩
  · filter_upwards [g2] with ω hω
    intro j hj
    have t2 := Dn ω
    have t1 := D0 ω
    by_cases hb : β ω.2.2 = β j
    · simp only [if_pos hb]
      have h1 := gap ω ω.2.2 j
      have h2 := mul_le_mul_of_nonneg_left (hω j hj hb.symm) (show 0 ≤ 1 + e by positivity)
      linarith
    · simp only [if_neg hb]
      have h1 := spread_le (((1 + e) • (1 : Matrix κ κ ℝ)) *ᵥ (root A *ᵥ ω.1) + ((1 + e) • L)ᵀ *ᵥ ω.2.1 + R' ω) j ω.2.2
      linarith
  · have h1 : cost o ((1 + e) ^ 2 • A + a ^ 2 • cent κ) ((1 + e) • L) = (1 + e) ^ 2 * cost o A L + a ^ 2 * (cent κ).trace := by
      rw [← cost_smul]
      unfold cost
      rw [trace_add, trace_smul (a ^ 2) (cent κ), smul_eq_mul]
      ring
    have h2 : a ^ 2 * (cent κ).trace ≤ (v - (1 + e) ^ 2 * cost o A L) / 2 := by
      refine (mul_le_mul_of_nonneg_left trace_cent_le (sq_nonneg a)).trans ((mul_le_mul_of_nonneg_right ha ck.le).trans (le_of_eq ?_))
      field_simp
    rw [h1]
    linarith

/-- **Slack comparisons may be dropped.** -/
theorem loose_opt (hm : MemLp (fun b : Row η κ => b.1) 2 ρ) (δ0 : 0 < δ) {β : κ → ℝ} {c v : ℝ} (c0 : 0 < c) (opt : ∀ A L, Passes ρ δ (even κ 1) A L → v ≤ cost o A L)
    (h : Passes ρ δ (fun i j => if β i = β j then 1 else 1 + c) A L) (hv : cost o A L ≤ v) {A' : Matrix κ κ ℝ} {L' : Matrix η κ ℝ} (h' : Meets ρ δ (loose β) A' L') :
    v ≤ cost o A' L' := by
  by_contra hcon
  obtain ⟨n, A'', L'', p, wv⟩ := loosen hm δ0 h' (not_le.1 hcon)
  -- a small step from the slack witness towards it keeps all margins
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = c / (n + 1 + c) := ⟨_, rfl⟩
  have den : (0 : ℝ) < n + 1 + c := by positivity
  have θ0 : 0 < θ := by rw [hθ]; positivity
  have θ1 : θ ≤ 1 := by rw [hθ, div_le_one den]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have θe : θ * (n + 1 + c) = c := by rw [hθ]; field_simp
  obtain ⟨B, j1, j2⟩ := Meets.join (K := wedge (even κ 1)) δ0 (wedge_closed _) (wedge_convex _) (passes_iff.1 p) (passes_iff.1 h) (a := θ) (b := 1 - θ) (by ring) (fun l y₁ h₁ y₂ h₂ j hj => by
    have q1 := mul_le_mul_of_nonneg_left (h₁ j hj) θ0.le
    have q2 := mul_le_mul_of_nonneg_left (h₂ j hj) (sub_nonneg.2 θ1)
    change (1 : ℝ) ≤ _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    beta_reduce at q1 q2
    split_ifs at q1 q2 <;> linarith) θ0.le (sub_nonneg.2 θ1)
  have k1 := opt _ _ j1
  have k2 := pen_middle (o := o) L'' L θ0.le (sub_nonneg.2 θ1) (by ring)
  have k4 := mul_lt_mul_of_pos_left wv θ0
  have k5 := mul_le_mul_of_nonneg_left hv (sub_nonneg.2 θ1)
  unfold cost at k1 k4 k5
  linarith

/-- A nonzero linear form of a normal vector exceeds any level with positive probability. -/
theorem unbounded {q : κ → ℝ} (hq : q ≠ 0) (g : ℝ) : ¬∀ᵐ w ∂(gv κ), q ⬝ᵥ w ≤ g := fun h => by
  have pos : ∀ i : κ, (gaussianReal 0 1).IsOpenPosMeasure := fun _ => ⟨fun U hU hne h0 => by
    have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
    exact (hU.measure_pos volume hne).ne' this⟩
  have op : IsOpen {w : κ → ℝ | ¬q ⬝ᵥ w ≤ g} := by
    simp only [not_le]
    exact isOpen_lt continuous_const (dot_cont_right q)
  have q0 : 0 < q ⬝ᵥ q := lt_of_le_of_ne (len_nonneg q) fun h0 => hq (dotProduct_self_eq_zero.1 h0.symm)
  have ne : {w : κ → ℝ | ¬q ⬝ᵥ w ≤ g}.Nonempty := by
    refine ⟨((|g| + 1) / (q ⬝ᵥ q)) • q, ?_⟩
    change ¬q ⬝ᵥ (((|g| + 1) / (q ⬝ᵥ q)) • q) ≤ g
    rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ q0.ne', not_le]
    linarith [le_abs_self g]
  have : (gv κ).IsOpenPosMeasure := by unfold gv; infer_instance
  exact (op.measure_pos (gv κ) ne).ne' (ae_iff.1 h)

/-- The coordinates of the labels in the group of `z`. -/
def pick1 (β : κ → ℝ) (z : κ) : Matrix κ κ ℝ := Matrix.diagonal fun j => if β j = β z then 1 else 0

theorem pick1_apply (β : κ → ℝ) (z : κ) (y : κ → ℝ) (j : κ) : (pick1 β z *ᵥ y) j = if β j = β z then y j else 0 := by
  rw [pick1, mulVec_diagonal]
  split_ifs <;> simp

theorem pick1_symm (β : κ → ℝ) (z : κ) : (pick1 β z)ᵀ = pick1 β z := diagonal_transpose _

/-- The other coordinates. -/
def pick0 (β : κ → ℝ) (z : κ) : Matrix κ κ ℝ := Matrix.diagonal fun j => if β j = β z then 0 else 1

theorem pick0_apply (β : κ → ℝ) (z : κ) (y : κ → ℝ) (j : κ) : (pick0 β z *ᵥ y) j = if β j = β z then 0 else y j := by
  rw [pick0, mulVec_diagonal]
  split_ifs <;> simp

theorem pick0_symm (β : κ → ℝ) (z : κ) : (pick0 β z)ᵀ = pick0 β z := diagonal_transpose _

/-- **Decoupling.** Independent noises on the two blocks give a witness of the same cost for the
comparisons within groups. -/
theorem decouple (h : Fit ρ δ A r) (β : κ → ℝ) (z : κ) :
    Fits ρ δ (pick0 β z * A * (pick0 β z)ᵀ + (pick1 β z * root A) * (pick1 β z * root A)ᵀ) ((base κ ρ).prod (gv κ))
      (fun ω => pick0 β z *ᵥ (root A *ᵥ ω.1.1) + (pick1 β z * root A) *ᵥ ω.2) (fun ω => ω.1.2)
      (fun ω => if β ω.1.2.2 = β z then pick1 β z *ᵥ r (seen A (ω.2, ω.1.2)) else pick0 β z *ᵥ r (seen A ω.1)) := by
  have f0 := h.2.push (pick0 β z)
  have f1 := h.2.push (pick1 β z)
  have p1 : MeasurePreserving (Prod.fst : ((κ → ℝ) × Row η κ) × (κ → ℝ) → (κ → ℝ) × Row η κ) ((base κ ρ).prod (gv κ)) (base κ ρ) := measurePreserving_fst
  have p2 : MeasurePreserving (fun ω : ((κ → ℝ) × Row η κ) × (κ → ℝ) => (ω.2, ω.1.2)) ((base κ ρ).prod (gv κ)) (base κ ρ) := by
    have a1 : MeasurePreserving (Prod.map (Prod.snd : (κ → ℝ) × Row η κ → Row η κ) id) ((base κ ρ).prod (gv κ)) (ρ.prod (gv κ)) :=
      (measurePreserving_snd (μ := gv κ) (ν := ρ)).prod (MeasurePreserving.id (gv κ))
    exact Measure.measurePreserving_swap.comp a1
  have m1 : Measurable fun ω : ((κ → ℝ) × Row η κ) × (κ → ℝ) => pick1 β z *ᵥ r (seen A (ω.2, ω.1.2)) := f1.mR.comp p2.measurable
  have m0 : Measurable fun ω : ((κ → ℝ) × Row η κ) × (κ → ℝ) => pick0 β z *ᵥ r (seen A ω.1) := f0.mR.comp p1.measurable
  have s1 : MemLp (fun ω : ((κ → ℝ) × Row η κ) × (κ → ℝ) => pick1 β z *ᵥ r (seen A (ω.2, ω.1.2))) 2 ((base κ ρ).prod (gv κ)) := f1.sq.comp_measurePreserving p2
  have s0 : MemLp (fun ω : ((κ → ℝ) × Row η κ) × (κ → ℝ) => pick0 β z *ᵥ r (seen A ω.1)) 2 ((base κ ρ).prod (gv κ)) := f0.sq.comp_measurePreserving p1
  have mE : MeasurableSet {ω : ((κ → ℝ) × Row η κ) × (κ → ℝ) | β ω.1.2.2 = β z} :=
    (measurable_snd.comp (measurable_snd.comp measurable_fst)) (MeasurableSet.of_discrete (s := {j : κ | β j = β z}))
  have mR : Measurable fun ω : ((κ → ℝ) × Row η κ) × (κ → ℝ) =>
      (if β ω.1.2.2 = β z then pick1 β z *ᵥ r (seen A (ω.2, ω.1.2)) else pick0 β z *ᵥ r (seen A ω.1) : κ → ℝ) := Measurable.ite mE m1 m0
  refine ⟨f0.psd.add (by simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose (pick1 β z * root A)),
    (f0.mN.comp measurable_fst).add ((mulVec_cont _).measurable.comp measurable_snd), measurable_snd.comp measurable_fst, mR, noise_law f0.psd f0.seen_law _, ?_, fun v => ?_⟩
  · refine (s1.norm.add s0.norm).of_le mR.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    have n1 := norm_nonneg (pick1 β z *ᵥ r (seen A (ω.2, ω.1.2)))
    have n0 := norm_nonneg (pick0 β z *ᵥ r (seen A ω.1))
    change ‖(if β ω.1.2.2 = β z then _ else _ : κ → ℝ)‖ ≤ ‖‖pick1 β z *ᵥ r (seen A (ω.2, ω.1.2))‖ + ‖pick0 β z *ᵥ r (seen A ω.1)‖‖
    rw [Real.norm_of_nonneg (add_nonneg n1 n0)]
    split_ifs <;> linarith
  · have b1 := (moved p2 (dot_memLp f1.sq v)).le.trans (f1.budget v)
    have b0 := (moved p1 (dot_memLp f0.sq v)).le.trans (f0.budget v)
    have i1 := (dot_memLp s1 v).integrable_sq
    have i0 := (dot_memLp s0 v).integrable_sq
    have mv : MemLp (fun ω : ((κ → ℝ) × Row η κ) × (κ → ℝ) => (if β ω.1.2.2 = β z then pick1 β z *ᵥ r (seen A (ω.2, ω.1.2)) else pick0 β z *ᵥ r (seen A ω.1) : κ → ℝ)) 2 ((base κ ρ).prod (gv κ)) := by
      refine (s1.norm.add s0.norm).of_le mR.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      have n1 := norm_nonneg (pick1 β z *ᵥ r (seen A (ω.2, ω.1.2)))
      have n0 := norm_nonneg (pick0 β z *ᵥ r (seen A ω.1))
      change ‖(if β ω.1.2.2 = β z then _ else _ : κ → ℝ)‖ ≤ ‖‖pick1 β z *ᵥ r (seen A (ω.2, ω.1.2))‖ + ‖pick0 β z *ᵥ r (seen A ω.1)‖‖
      rw [Real.norm_of_nonneg (add_nonneg n1 n0)]
      split_ifs <;> linarith
    have b2 : ∫ ω : ((κ → ℝ) × Row η κ) × (κ → ℝ), (v ⬝ᵥ (if β ω.1.2.2 = β z then pick1 β z *ᵥ r (seen A (ω.2, ω.1.2)) else pick0 β z *ᵥ r (seen A ω.1))) ^ 2 ∂((base κ ρ).prod (gv κ)) ≤
        ∫ ω : ((κ → ℝ) × Row η κ) × (κ → ℝ), ((v ⬝ᵥ (pick0 β z *ᵥ r (seen A ω.1))) ^ 2 + (v ⬝ᵥ (pick1 β z *ᵥ r (seen A (ω.2, ω.1.2)))) ^ 2) ∂((base κ ρ).prod (gv κ)) := by
      refine integral_mono (dot_memLp mv v).integrable_sq (i0.add i1) fun ω => ?_
      change (v ⬝ᵥ (if β ω.1.2.2 = β z then _ else _)) ^ 2 ≤ (v ⬝ᵥ (pick0 β z *ᵥ r (seen A ω.1))) ^ 2 + (v ⬝ᵥ (pick1 β z *ᵥ r (seen A (ω.2, ω.1.2)))) ^ 2
      have q1 := sq_nonneg (v ⬝ᵥ (pick0 β z *ᵥ r (seen A ω.1)))
      have q2 := sq_nonneg (v ⬝ᵥ (pick1 β z *ᵥ r (seen A (ω.2, ω.1.2))))
      split_ifs <;> linarith
    refine b2.trans ?_
    rw [integral_add i0 i1]
    have e1 : (pick1 β z * root A) * (pick1 β z * root A)ᵀ = pick1 β z * A * (pick1 β z)ᵀ := by
      rw [transpose_mul, root_symm, Matrix.mul_assoc, ← Matrix.mul_assoc (root A), root_sq h.2.psd, Matrix.mul_assoc]
    rw [e1, add_mulVec, dotProduct_add, mul_add]
    exact add_le_add b0 b1

/-- The optimal noise vanishes on a group whose comparisons with other groups can be dropped. -/
theorem group_still (hρ : Model ρ o) (δ0 : 0 < δ) {β : κ → ℝ} {v : ℝ} (opt : ∀ A L, Meets ρ δ (loose β) A L → v ≤ cost o A L) (h : Fit ρ δ A r)
    (k : ∀ᵐ ω ∂(base κ ρ), Keeps (even κ 1) ω.2.2 (out A L r ω)) (hv : cost o A L ≤ v) {z l : κ} (hz : β l ≠ β z) : A z z = 0 := by
  have k' : ∀ᵐ ω ∂(base κ ρ), out A L r ω ∈ loose β ω.2.2 := k.mono fun ω hω j hj _ => hω j hj
  have d := decouple h β z
  have p1 : MeasurePreserving (Prod.fst : ((κ → ℝ) × Row η κ) × (κ → ℝ) → (κ → ℝ) × Row η κ) ((base κ ρ).prod (gv κ)) (base κ ρ) := measurePreserving_fst
  have p2 : MeasurePreserving (fun ω : ((κ → ℝ) × Row η κ) × (κ → ℝ) => (ω.2, ω.1.2)) ((base κ ρ).prod (gv κ)) (base κ ρ) := by
    have a1 : MeasurePreserving (Prod.map (Prod.snd : (κ → ℝ) × Row η κ → Row η κ) id) ((base κ ρ).prod (gv κ)) (ρ.prod (gv κ)) :=
      (measurePreserving_snd (μ := gv κ) (ν := ρ)).prod (MeasurePreserving.id (gv κ))
    exact Measure.measurePreserving_swap.comp a1
  have e1 : (pick1 β z * root A) * (pick1 β z * root A)ᵀ = pick1 β z * A * (pick1 β z)ᵀ := by
    rw [transpose_mul, root_symm, Matrix.mul_assoc, ← Matrix.mul_assoc (root A), root_sq h.2.psd, Matrix.mul_assoc]
  have tr : cost o (pick0 β z * A * (pick0 β z)ᵀ + (pick1 β z * root A) * (pick1 β z * root A)ᵀ) L ≤ v := by
    refine le_trans (le_of_eq ?_) hv
    unfold cost
    congr 1
    rw [e1, pick0_symm, pick1_symm]
    unfold Matrix.trace
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.diag_apply, Matrix.add_apply, pick0, pick1, Matrix.mul_diagonal, Matrix.diagonal_mul]
    split_ifs <;> ring
  obtain ⟨eA, -, g1, -⟩ := same_fits (o := o) δ0 (loose_closed β) (loose_convex β) opt h k' hv d (L₂ := L) (by
    filter_upwards [p1.quasiMeasurePreserving.ae k', p2.quasiMeasurePreserving.ae k'] with ω h1 h2
    intro j hj hb
    simp only [Pi.add_apply, ← mulVec_mulVec, pick0_apply, pick1_apply]
    by_cases hl : β ω.1.2.2 = β z
    · have := h2 j hj hb
      unfold out at this
      simp only [Pi.add_apply] at this
      simp only [if_pos hl, if_pos (hb.trans hl), pick1_apply]
      linarith
    · have := h1 j hj hb
      unfold out at this
      simp only [Pi.add_apply] at this
      have hj' : ¬β j = β z := fun h => hl (hb.symm.trans h)
      simp only [if_neg hl, if_neg hj', pick0_apply]
      linarith) tr
  -- all margins hold for the decoupled scores
  have sl := d.seen_law
  rw [eA] at sl
  have k2 : ∀ᵐ a ∂((gauss A).prod ρ), Keeps (even κ 1) a.2.2 (a.1 + Lᵀ *ᵥ a.2.1 + r a) := by
    have mp := MNL.seen_law ρ A
    have ms : MeasurableSet {a : (κ → ℝ) × Row η κ | Keeps (even κ 1) a.2.2 (a.1 + Lᵀ *ᵥ a.2.1 + r a)} :=
      keeps_meas _ measurable_snd ((measurable_fst.add ((mulVec_cont _).measurable.comp (measurable_fst.comp measurable_snd))).add h.1)
    rw [← mp.map_eq]
    exact (ae_map_iff mp.measurable.aemeasurable ms).2 k
  have k3 := sl.quasiMeasurePreserving.ae k2
  by_contra hA
  have q0 : root A z ≠ 0 := fun h0 => hA (by
    have h1 := congrFun (congrFun (root_sq h.2.psd) z) z
    rw [← h1, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [h0]; simp)
  have k4 : ∀ᵐ x ∂(base κ ρ), ∀ᵐ w ∂(gv κ), x.2.2 = l → root A z ⬝ᵥ w ≤ out A L r x l - (Lᵀ *ᵥ x.2.1) z - 1 := by
    refine Measure.ae_ae_of_ae_prod (p := fun ω : ((κ → ℝ) × Row η κ) × (κ → ℝ) => ω.1.2.2 = l → root A z ⬝ᵥ ω.2 ≤ out A L r ω.1 l - (Lᵀ *ᵥ ω.1.2.1) z - 1) ?_
    filter_upwards [k3, g1] with ω h1 h2 hl
    have hne : ¬β ω.1.2.2 = β z := by rw [hl]; exact hz
    have h3 := h1 z (fun h => hne (by rw [← h]))
    rw [← h2] at h3
    simp only [Pi.add_apply, ← mulVec_mulVec, pick0_apply, pick1_apply, if_neg hne, if_true] at h3
    rw [hl] at h3
    change 1 ≤ _ at h3
    unfold out
    simp only [Pi.add_apply]
    have e : root A z ⬝ᵥ ω.2 = (root A *ᵥ ω.2) z := rfl
    rw [e]
    linarith
  have k5 : ∀ᵐ x ∂(base κ ρ), ¬x.2.2 = l := k4.mono fun x hx hl => unbounded q0 _ (hx.mono fun w hw => hw hl)
  have mp : MeasurePreserving (Prod.snd : (κ → ℝ) × Row η κ → Row η κ) (base κ ρ) ρ := measurePreserving_snd
  have ms : MeasurableSet {b : Row η κ | b.2 = l} := measurable_snd (measurableSet_singleton l)
  have k6 : ρ {b | b.2 = l} = 0 := by
    rw [← mp.measure_preimage ms.nullMeasurableSet]
    have := ae_iff.1 k5
    simp only [not_not] at this
    exact this
  exact (hρ.label_pos l).ne' (by rw [measureReal_def, k6, ENNReal.toReal_zero])

theorem split_shift (L : Matrix η κ ℝ) (i : η) (j : κ) : L i j = paid o L i j + if o = some i then shift o L j else 0 := by
  simp only [paid, shift, Matrix.of_apply]
  by_cases h : o = some i
  · rw [if_pos h, if_pos h, zero_add, Finset.sum_eq_single i, if_pos h]
    · intro b _ hb
      exact if_neg fun h' => hb (Option.some.inj (h'.symm.trans h))
    · exact fun h => absurd (Finset.mem_univ i) h
  · rw [if_neg h, if_neg h, add_zero]

/-- Positive numbers indexed by a finite type have a positive lower bound. -/
theorem low_bound {ι : Type} [Finite ι] {f : ι → ℝ} (hf : ∀ i, 0 < f i) : ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ f i := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min f
    exact ⟨f i, hf i, hi⟩

/-- **The optimal classifier is unique**, with a free intercept as well. -/
theorem unique_pair (hρ : Model ρ o) (δ0 : 0 < δ) (hκ : 2 ≤ Fintype.card κ) {v : ℝ} (opt : ∀ A L, Flat A → Flat L → Passes ρ δ (even κ 1) A L → v ≤ cost o A L)
    {A₁ A₂ : Matrix κ κ ℝ} {L₁ L₂ : Matrix η κ ℝ} (h₁ : Passes ρ δ (even κ 1) A₁ L₁) (h₂ : Passes ρ δ (even κ 1) A₂ L₂) (f₁ : Flat L₁) (f₂ : Flat L₂)
    (c₁ : cost o A₁ L₁ ≤ v) (c₂ : cost o A₂ L₂ ≤ v) : A₁ = A₂ ∧ L₁ = L₂ := by
  have opt' : ∀ A L, Meets ρ δ (wedge (even κ 1)) A L → v ≤ cost o A L := fun A L h => by
    obtain ⟨A', L', g1, g2, g3, g4⟩ := h.center (o := o) (wedge_closed _) (wedge_convex _) fun l y y' he hy j hj => by
      have := hy j hj
      rwa [he] at this
    exact (opt A' L' g1 g2 g3).trans g4
  obtain ⟨r₁, g₁, k₁⟩ := h₁
  obtain ⟨r₂, g₂, k₂⟩ := h₂
  obtain ⟨e1, e2, e3, -⟩ := same δ0 (wedge_closed _) (wedge_convex _) opt' g₁ g₂ k₁ k₂ c₁ c₂
  subst e1
  refine ⟨rfl, ?_⟩
  by_contra hne
  obtain ⟨β, hβ⟩ : ∃ β : κ → ℝ, β = shift o L₁ - shift o L₂ := ⟨_, rfl⟩
  have β0 : β ≠ 0 := fun h0 => hne (by
    ext i j
    rw [split_shift (o := o) L₁, split_shift (o := o) L₂, e2]
    have := congrFun h0 j
    rw [hβ, Pi.sub_apply, Pi.zero_apply] at this
    rw [sub_eq_zero.1 this])
  have βs : ∑ j, β j = 0 := by
    simp only [hβ, Pi.sub_apply, Finset.sum_sub_distrib]
    rw [f₁.shift, f₂.shift, sub_zero]
  have other : ∀ z, ∃ l, β l ≠ β z := fun z => by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ j, β j = Fintype.card κ * β z := by
      rw [Finset.sum_congr rfl fun j _ => hcon j, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [βs] at h1
    have c0 : (Fintype.card κ : ℝ) ≠ 0 := by
      have : Fintype.card κ ≠ 0 := by omega
      exact_mod_cast this
    have h2 : β z = 0 := (mul_eq_zero.1 h1.symm).resolve_left c0
    exact β0 (funext fun j => (hcon j).trans h2)
  obtain ⟨c, c0, hc⟩ := low_bound (f := fun p : κ × κ => if β p.1 = β p.2 then (1 : ℝ) else |β p.1 - β p.2| / 2) fun p => by
    split_ifs with h
    · exact one_pos
    · have := abs_pos.2 (sub_ne_zero.2 h)
      positivity
  -- the midpoint has room in all comparisons between groups
  have fr : ∀ᵐ ω ∂(base κ ρ), ∀ i, o = some i → ω.2.1 i = 1 := by
    have mp : MeasurePreserving (Prod.snd : (κ → ℝ) × Row η κ → Row η κ) (base κ ρ) ρ := measurePreserving_snd
    refine mp.quasiMeasurePreserving.ae (p := fun b : Row η κ => ∀ i, o = some i → b.1 i = 1) (ae_all_iff.2 fun i => ?_)
    by_cases hi : o = some i
    · exact (hρ.free i hi).mono fun b hb _ => hb
    · exact Eventually.of_forall fun b h => absurd h hi
  have mid : Passes ρ δ (fun i j => if β i = β j then 1 else 1 + c) A₁ ((1 / 2 : ℝ) • L₁ + (1 / 2 : ℝ) • L₂) := by
    refine ⟨r₁, g₁, ?_⟩
    filter_upwards [k₁, k₂, e3, fr] with ω h1 h2 h3 h4
    intro j hj
    have q1 := h1 j hj
    have q2 := h2 j hj
    have s1 := split_marks o L₁ (t := ω.2.1) h4
    have s2 := split_marks o L₂ (t := ω.2.1) h4
    change 1 ≤ out A₁ L₁ r₁ ω ω.2.2 - out A₁ L₁ r₁ ω j at q1
    change 1 ≤ out A₁ L₂ r₂ ω ω.2.2 - out A₁ L₂ r₂ ω j at q2
    unfold out at q1 q2
    rw [s1] at q1
    rw [s2, ← h3] at q2
    change _ ≤ (root A₁ *ᵥ ω.1 + ((1 / 2 : ℝ) • L₁ + (1 / 2 : ℝ) • L₂)ᵀ *ᵥ ω.2.1 + r₁ (seen A₁ ω)) ω.2.2 - (root A₁ *ᵥ ω.1 + ((1 / 2 : ℝ) • L₁ + (1 / 2 : ℝ) • L₂)ᵀ *ᵥ ω.2.1 + r₁ (seen A₁ ω)) j
    rw [transpose_add, transpose_smul, transpose_smul, add_mulVec, smul_mulVec, smul_mulVec, s1, s2, e2]
    rw [e2] at q1
    have b1 : ∀ i, β i = shift o L₁ i - shift o L₂ i := fun i => by rw [hβ]; rfl
    have hc' := hc (ω.2.2, j)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at q1 q2 ⊢
    beta_reduce at hc'
    split_ifs at hc' ⊢ with hb
    · linarith
    · have u1 := b1 ω.2.2
      have u2 := b1 j
      rcases abs_cases (β ω.2.2 - β j) with ⟨a1, -⟩ | ⟨a1, -⟩ <;> rw [a1] at hc' <;> linarith
  have cm : cost o A₁ ((1 / 2 : ℝ) • L₁ + (1 / 2 : ℝ) • L₂) ≤ v := by
    have := pen_middle (o := o) L₁ L₂ (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    unfold cost at c₁ c₂ ⊢
    linarith
  have opt2 : ∀ A L, Meets ρ δ (loose β) A L → v ≤ cost o A L := fun A L h => loose_opt hρ.two δ0 c0 (fun A L h => opt' A L h) mid cm h
  have z0 : ∀ z, A₁ z z = 0 := fun z => by
    obtain ⟨l, hl⟩ := other z
    exact group_still hρ δ0 opt2 g₁ k₁ c₁ hl
  have A0 : A₁ = 0 := g₁.2.psd.trace_eq_zero_iff.1 (Finset.sum_eq_zero fun z _ => z0 z)
  subst A0
  exact no_still hρ hκ one_pos ⟨r₁, g₁, k₁⟩

end MNL
