import Fresh
import Reached
import Support

/-! **Fits with nearly the largest margin.** A fit of margin `m` at cost at most `c` becomes a fit of margin one
at cost at most `c / m²`, so the limits for nearly least costs also hold for nearly largest margins. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

section
variable {s η κ : Type} [Fintype s] [DecidableEq s] [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]

/-- Multiplying the scores in a code. -/
def dilate (s η κ : Type) [Fintype s] [Fintype η] [Fintype κ] (m : ℝ) (x : Fin (dims s η κ) → ℝ) : Fin (dims s η κ) → ℝ :=
  fun i => Sum.elim (fun _ : s => m) (fun _ : η ⊕ κ => (1 : ℝ)) ((Fintype.equivFin (s ⊕ η ⊕ κ)).symm i) * x i

theorem dilate_code (m : ℝ) (v : s → ℝ) (b : Row η κ) : dilate s η κ m (code (v, b)) = code (m • v, b) := by
  funext i
  unfold dilate code raw
  rcases (Fintype.equivFin (s ⊕ η ⊕ κ)).symm i with j | j
  · rfl
  · exact one_mul _

theorem dilate_meas (m : ℝ) : Measurable (dilate s η κ m) := measurable_pi_iff.2 fun i => (measurable_pi_apply i).const_mul _

theorem dilate_len {m C : ℝ} (m0 : 0 ≤ m) (hm : m ≤ C) (hC : 1 ≤ C) (x y : Fin (dims s η κ) → ℝ) :
    len (dilate s η κ m x - dilate s η κ m y) ≤ C ^ 2 * len (x - y) := by
  unfold len dotProduct
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  unfold dilate
  obtain ⟨w, hw⟩ : ∃ w, w = Sum.elim (fun _ : s => m) (fun _ : η ⊕ κ => (1 : ℝ)) ((Fintype.equivFin (s ⊕ η ⊕ κ)).symm i) := ⟨_, rfl⟩
  have w1 : 0 ≤ w ∧ w ≤ C := by
    rw [hw]
    rcases (Fintype.equivFin (s ⊕ η ⊕ κ)).symm i with j | j
    · exact ⟨m0, hm⟩
    · exact ⟨zero_le_one, hC⟩
  rw [← hw]
  have : w ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ w1.1 w1.2 2
  have := mul_le_mul_of_nonneg_right this (mul_self_nonneg (x i - y i))
  linarith

end

/-- A map that expands lengths at most by `C` expands the quadratic distance at most by `C`. -/
theorem W2_expand {ι : Type} [Fintype ι] {μ ν : Measure (ι → ℝ)} {S : (ι → ℝ) → ι → ℝ} (hS : Measurable S) {C e : ℝ} (C0 : 0 ≤ C) (e0 : 0 < e)
    (lip : ∀ x y, len (S x - S y) ≤ C ^ 2 * len (x - y)) (h : W2 μ ν < ENNReal.ofReal e) : W2 (μ.map S) (ν.map S) ≤ ENNReal.ofReal (C * e) := by
  unfold W2 at h
  have h' : (⨅ γ ∈ {γ : Measure ((ι → ℝ) × (ι → ℝ)) | γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν},
    ∫⁻ p, ENNReal.ofReal ((p.1 - p.2) ⬝ᵥ (p.1 - p.2)) ∂γ) < ENNReal.ofReal (e ^ 2) := by
    by_contra hc
    refine absurd h (not_lt.2 ?_)
    have := ENNReal.rpow_le_rpow (not_lt.1 hc) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    refine le_trans (le_of_eq ?_) this
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg e) (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq e0.le]
  simp only [iInf_lt_iff] at h'
  obtain ⟨γ, ⟨g1, g2⟩, g3⟩ := h'
  have mP : Measurable (Prod.map S S) := hS.prodMap hS
  refine W2_le (γ.map (Prod.map S S)) ?_ ?_ (mul_nonneg C0 e0.le) ?_
  · rw [Measure.map_map measurable_fst mP, ← g1, Measure.map_map hS measurable_fst]; rfl
  · rw [Measure.map_map measurable_snd mP, ← g2, Measure.map_map hS measurable_snd]; rfl
  · have mf : Measurable fun p : (ι → ℝ) × (ι → ℝ) => ENNReal.ofReal ((p.1 - p.2) ⬝ᵥ (p.1 - p.2)) := by
      have : Continuous fun p : (ι → ℝ) × (ι → ℝ) => (p.1 - p.2) ⬝ᵥ (p.1 - p.2) := by unfold dotProduct; fun_prop
      exact this.measurable.ennreal_ofReal
    rw [lintegral_map mf mP]
    have pt : ∀ p : (ι → ℝ) × (ι → ℝ), ENNReal.ofReal (((Prod.map S S p).1 - (Prod.map S S p).2) ⬝ᵥ ((Prod.map S S p).1 - (Prod.map S S p).2)) ≤
        ENNReal.ofReal (C ^ 2) * ENNReal.ofReal ((p.1 - p.2) ⬝ᵥ (p.1 - p.2)) := fun p => by
      rw [← ENNReal.ofReal_mul (sq_nonneg C)]
      exact ENNReal.ofReal_le_ofReal (lip p.1 p.2)
    refine (lintegral_mono pt).trans ?_
    rw [lintegral_const_mul _ mf, mul_pow, ENNReal.ofReal_mul (sq_nonneg C)]
    gcongr

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ} {r : (κ → ℝ) × Row η κ → κ → ℝ}

/-- The coded law of scores `Y`, marks and label in the limit. -/
def pairLaw (ρ : Measure (Row η κ)) (Y : (κ → ℝ) × Row η κ → κ → ℝ) : Measure (Fin (dims κ η κ) → ℝ) := (base κ ρ).map fun ω => code (Y ω, ω.2)

theorem pairLaw_congr {Y Y' : (κ → ℝ) × Row η κ → κ → ℝ} (h : ∀ᵐ ω ∂(base κ ρ), Y ω = Y' ω) : pairLaw ρ Y = pairLaw ρ Y' :=
  Measure.map_congr (h.mono fun ω hω => by change code _ = code _; rw [hω])

theorem pairLaw_dilate {Y : (κ → ℝ) × Row η κ → κ → ℝ} (hY : Measurable Y) (m : ℝ) : (pairLaw ρ Y).map (dilate κ η κ m) = pairLaw ρ fun ω => m • Y ω := by
  unfold pairLaw
  have mm : Measurable fun ω : (κ → ℝ) × Row η κ => code (Y ω, ω.2) := coded_meas.comp (hY.prodMk measurable_snd)
  rw [Measure.map_map (dilate_meas m) mm]
  congr 1
  funext ω
  exact dilate_code m _ _

theorem pairLaw_near {Y : (κ → ℝ) × Row η κ → κ → ℝ} (mY : Measurable Y) (hY : MemLp Y 2 (base κ ρ)) (m t : ℝ) :
    W2 (pairLaw ρ fun ω => m • Y ω) (pairLaw ρ fun ω => t • Y ω) ≤ ENNReal.ofReal (|m - t| * √(∫ ω, len (Y ω) ∂(base κ ρ))) := by
  have i1 := (len_int hY).1
  have n1 : 0 ≤ ∫ ω, len (Y ω) ∂(base κ ρ) := integral_nonneg fun _ => len_nonneg _
  refine W2_map_le (coded_meas.comp ((mY.const_smul m).prodMk measurable_snd)) (coded_meas.comp ((mY.const_smul t).prodMk measurable_snd)) (by positivity) ?_
  have e : ∀ ω : (κ → ℝ) × Row η κ, (code (m • Y ω, ω.2) - code (t • Y ω, ω.2)) ⬝ᵥ (code (m • Y ω, ω.2) - code (t • Y ω, ω.2)) = (m - t) ^ 2 * len (Y ω) := fun ω => by
    rw [code_same]
    unfold len dotProduct
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (m * Y ω i - t * Y ω i) ^ 2 = _
    ring
  refine le_of_eq_of_le (lintegral_congr fun ω => congrArg ENNReal.ofReal (e ω)) ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (i1.const_mul _) (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (len_nonneg _)), integral_const_mul, mul_pow, sq_abs, Real.sq_sqrt n1]

theorem trained_dilate {n : ℕ} (τ : Rows η κ n) (Y : Matrix (Fin n) κ ℝ) (m : ℝ) : trained τ (m • Y) = (trained τ Y).map (dilate κ η κ m) := by
  unfold trained rowLaw
  rw [Measure.map_map (dilate_meas m) (measurable_of_countable _)]
  congr 1
  funext i
  exact (dilate_code m _ _).symm

theorem fresh_dilate {d : ℕ} (Q : Matrix (Fin d) κ ℝ) (L : Matrix η κ ℝ) (m : ℝ) : fresh ρ (m • Q) (m • L) = (fresh ρ Q L).map (dilate κ η κ m) := by
  have mm : Measurable fun ω : (Fin d → ℝ) × Row η κ => code (Qᵀ *ᵥ ω.1 + Lᵀ *ᵥ ω.2.1, ω.2) :=
    coded_meas.comp ((((mulVec_cont _).measurable.comp measurable_fst).add ((mulVec_cont _).measurable.comp (measurable_fst.comp measurable_snd))).prodMk measurable_snd)
  unfold fresh
  rw [Measure.map_map (dilate_meas m) mm]
  congr 1
  funext ω
  refine Eq.trans ?_ (dilate_code m _ _).symm
  rw [transpose_smul, transpose_smul, smul_mulVec, smul_mulVec, smul_add]

theorem scores_smul {n d : ℕ} (x : Sample η κ n d) (Q : Matrix (Fin d) κ ℝ) (L : Matrix η κ ℝ) (m : ℝ) : scores x (m • Q) (m • L) = m • scores x Q L := by
  unfold scores
  rw [Matrix.mul_smul, Matrix.mul_smul, smul_add]

/-- **Fits with nearly the largest margin** converge like the nearly cheapest fits, after rescaling. -/
theorem margin_fits (hρ : Model ρ o) (δ0 : 0 < δ) (hκ : 2 ≤ Fintype.card κ) {v : ℝ} (op : Opt ρ o δ v A L r)
    {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ)) {t : ℝ} (t0 : 0 < t)
    {m c : ℕ → ℝ} (hm : Tendsto m atTop (𝓝 t)) (hc : Tendsto c atTop (𝓝 (t ^ 2 * v))) {ε : ℝ} (ε0 : 0 < ε) :
    Tendsto (fun j => (data ρ (N j) (D j)).real {x | ∃ Q L', Holds (even κ (m j)) x Q L' ∧ charge o Q L' ≤ c j ∧
      (ε ≤ sqn (Qᵀ * Q - t ^ 2 • A) ∨ ε ≤ sqn (L' - t • L) ∨ ENNReal.ofReal ε ≤ W2 (trained x.1 (scores x Q L')) (pairLaw ρ fun ω => t • out A L r ω) ∨
        ENNReal.ofReal ε < W2 (fresh ρ Q L') (pairLaw ρ fun ω => t • plain A L ω))}) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ : ∃ C, C = t + 1 := ⟨_, rfl⟩
  have C1 : 1 ≤ C := by linarith
  have C0 : 0 < C := by linarith
  have mo := out_meas (L := L) op.fit
  have o2 : MemLp (out A L r) 2 (base κ ρ) := (plain_two hρ.two A L).add op.fit.2.sq
  have mp := plain_meas A L
  have p2 := plain_two hρ.two A L
  obtain ⟨K, hK⟩ : ∃ K, K = √(∫ ω, len (out A L r ω) ∂(base κ ρ)) := ⟨_, rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K', K' = √(∫ ω, len (plain A L ω) ∂(base κ ρ)) := ⟨_, rfl⟩
  have P1 : 1 ≤ C ^ 2 := one_le_pow₀ C1
  have P2 : C ≤ C ^ 4 := le_self_pow₀ C1 (by norm_num)
  have P3 : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ C1 (by norm_num)
  obtain ⟨e₁, he₁⟩ : ∃ e₁, e₁ = ε / (8 * C ^ 4) := ⟨_, rfl⟩
  have e₁0 : 0 < e₁ := by rw [he₁]; positivity
  have E : C ^ 4 * e₁ = ε / 8 := by rw [he₁]; field_simp
  have E1 : C ^ 2 * e₁ ≤ ε / 8 := by rw [← E]; exact mul_le_mul_of_nonneg_right P3 e₁0.le
  have E2 : C * e₁ ≤ ε / 8 := by rw [← E]; exact mul_le_mul_of_nonneg_right P2 e₁0.le
  -- the costs at margin one
  have hc' : Tendsto (fun j => c j / m j ^ 2) atTop (𝓝 v) := by
    have := hc.div (hm.pow 2) (pow_pos t0 2).ne'
    rwa [mul_div_cancel_left₀ _ (pow_pos t0 2).ne'] at this
  have t1 := nearly_optimal hρ δ0 hκ op.least op.fit op.keep op.flatL op.cost hN hD hc' e₁0
  have t2 := fresh_scores hρ δ0 hκ op.least op.fit op.keep op.flatL op.cost hN hD hc' e₁0
  have t3 := t1.add t2
  rw [add_zero] at t3
  have small : ∀ {f : ℝ → ℝ}, Continuous f → f t = 0 → ∀ᶠ j in atTop, f (m j) < ε / 4 := fun {f} hf f0 => by
    have := (hf.tendsto t).comp hm
    rw [f0] at this
    exact this.eventually_lt_const (by positivity)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ t3
  filter_upwards [hm.eventually_const_lt t0, hm.eventually_lt_const (show t < C by linarith),
    small (f := fun m => 2 * ((m ^ 2 - t ^ 2) ^ 2 * sqn A)) (by fun_prop) (by simp), small (f := fun m => 2 * ((m - t) ^ 2 * sqn L)) (by fun_prop) (by simp),
    small (f := fun m => |m - t| * K) (by fun_prop) (by simp), small (f := fun m => |m - t| * K') (by fun_prop) (by simp)] with j m0 mC s1 s2 s3 s4
  have pd := data_prob (ρ := ρ) (N j) (D j)
  refine (measureReal_mono fun x hx => ?_).trans (measureReal_union_le _ _)
  obtain ⟨Q, L', h1, h2, h3⟩ := hx
  by_contra hcon
  rw [mem_union, not_or] at hcon
  obtain ⟨n1, n2⟩ := hcon
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁, Q₁ = (m j)⁻¹ • Q := ⟨_, rfl⟩
  obtain ⟨L₁, hL₁⟩ : ∃ L₁, L₁ = (m j)⁻¹ • L' := ⟨_, rfl⟩
  have q1 : Q = m j • Q₁ := by rw [hQ₁, smul_smul, mul_inv_cancel₀ m0.ne', one_smul]
  have l1 : L' = m j • L₁ := by rw [hL₁, smul_smul, mul_inv_cancel₀ m0.ne', one_smul]
  have g1 : Holds (even κ 1) x Q₁ L₁ := by
    have := h1.scale (c := (m j)⁻¹) (inv_nonneg.2 m0.le)
    rwa [inv_mul_cancel₀ m0.ne', ← hQ₁, ← hL₁] at this
  have g2 : charge o Q₁ L₁ ≤ c j / m j ^ 2 := by
    rw [hQ₁, hL₁, charge_smul, inv_pow, le_div_iff₀ (pow_pos m0 2), mul_comm, ← mul_assoc, mul_inv_cancel₀ (pow_pos m0 2).ne', one_mul]
    exact h2
  have b1 : (x.1, Q₁, L₁, scores x Q₁ L₁) ∉ astray A L (witLaw ρ A L r) e₁ (N j) (D j) := fun h => n1 ⟨Q₁, L₁, g1, g2, h⟩
  simp only [astray, mem_union, mem_ofPred_eq, not_or, not_le] at b1
  obtain ⟨b1, b2, b3⟩ := b1
  have b4 : W2 (fresh ρ Q₁ L₁) (freshLimit ρ A L) ≤ ENNReal.ofReal e₁ := not_lt.1 fun h => n2 ⟨Q₁, L₁, g1, g2, h⟩
  have mm : m j ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ m0.le mC.le 2
  rcases h3 with h3 | h3 | h3 | h3
  · have e : Qᵀ * Q - t ^ 2 • A = m j ^ 2 • (Q₁ᵀ * Q₁ - A) + (m j ^ 2 - t ^ 2) • A := by
      rw [q1, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]; module
    have := (sqn_two_le (m j ^ 2 • (Q₁ᵀ * Q₁ - A)) ((m j ^ 2 - t ^ 2) • A))
    rw [← e, sqn_smul, sqn_smul] at this
    have a1 : (m j ^ 2) ^ 2 * sqn (Q₁ᵀ * Q₁ - A) ≤ C ^ 4 * e₁ := by
      have : (m j ^ 2) ^ 2 ≤ C ^ 4 := by
        have := pow_le_pow_left₀ (sq_nonneg _) mm 2
        rwa [← pow_mul C] at this
      exact mul_le_mul this b1.le (sqn_nonneg _) (by positivity)
    linarith
  · have e : L' - t • L = m j • (L₁ - L) + (m j - t) • L := by rw [l1]; module
    have := (sqn_two_le (m j • (L₁ - L)) ((m j - t) • L))
    rw [← e, sqn_smul, sqn_smul] at this
    have a1 : m j ^ 2 * sqn (L₁ - L) ≤ C ^ 2 * e₁ := mul_le_mul mm b2.le (sqn_nonneg _) (by positivity)
    linarith
  · have w1 := W2_expand (dilate_meas (s := κ) (η := η) (κ := κ) (m j)) C0.le e₁0 (dilate_len m0.le mC.le C1) b3
    have pr : IsProbabilityMeasure (pairLaw ρ fun ω => m j • out A L r ω) :=
      Measure.isProbabilityMeasure_map (coded_meas.comp ((mo.const_smul (m j)).prodMk measurable_snd)).aemeasurable
    have w2 := pairLaw_near (ρ := ρ) mo o2 (m j) t
    have e : (witLaw ρ A L r).map (dilate κ η κ (m j)) = pairLaw ρ fun ω => m j • out A L r ω := pairLaw_dilate mo (m j)
    rw [e, ← trained_dilate, ← scores_smul, ← q1, ← l1] at w1
    have w3 := (W2_triangle (trained x.1 (scores x Q L')) (pairLaw ρ fun ω => m j • out A L r ω) (pairLaw ρ fun ω => t • out A L r ω)).trans (add_le_add w1 w2)
    rw [← hK, ← ENNReal.ofReal_add (by positivity) (by rw [hK]; positivity)] at w3
    have := (ENNReal.ofReal_le_ofReal_iff (by rw [hK]; positivity)).1 (h3.trans w3)
    linarith
  · have w1 := W2_expand (dilate_meas (s := κ) (η := η) (κ := κ) (m j)) C0.le (show 0 < 2 * e₁ by positivity) (dilate_len m0.le mC.le C1)
      (b4.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)))
    have pr : IsProbabilityMeasure (pairLaw ρ fun ω => m j • plain A L ω) :=
      Measure.isProbabilityMeasure_map (coded_meas.comp ((mp.const_smul (m j)).prodMk measurable_snd)).aemeasurable
    have w2 := pairLaw_near (ρ := ρ) mp p2 (m j) t
    have e : (freshLimit ρ A L).map (dilate κ η κ (m j)) = pairLaw ρ fun ω => m j • plain A L ω := pairLaw_dilate mp (m j)
    rw [e, ← fresh_dilate, ← q1, ← l1] at w1
    have w3 := (W2_triangle (fresh ρ Q L') (pairLaw ρ fun ω => m j • plain A L ω) (pairLaw ρ fun ω => t • plain A L ω)).trans (add_le_add w1 w2)
    rw [← hK', ← ENNReal.ofReal_add (by positivity) (by rw [hK']; positivity)] at w3
    have := (ENNReal.ofReal_lt_ofReal_iff (by by_contra hc; rw [ENNReal.ofReal_of_nonpos (not_lt.1 hc)] at w3; exact not_lt.2 w3 ((zero_le (a := ENNReal.ofReal ε)).trans_lt h3))).1 (h3.trans_le w3)
    linarith

end MNL
