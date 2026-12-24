import Compare
import Mathlib.Topology.Sion

/-! **Theorem 4 in `L¹`, and convex problems.** The four values and the value with one common
rotation are ordered up to an error that is small in `L¹`. When the primary problem has no gap, for
instance because it is convex in one player and concave in the other, all of them agree. -/

open MeasureTheory ProbabilityTheory Matrix Real Set Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {m d s t : Type} [Fintype m] [Fintype d] [Fintype s] [Fintype t] [DecidableEq s]

/-- An integrable variable whose mean absolute deviation is at most `a`. -/
structure Near {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℝ) (a : ℝ) : Prop where
  int : Integrable F μ
  dev : ∫ x, |F x - ∫ y, F y ∂μ| ∂μ ≤ a

section near
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ν : Measure Ω'} [IsProbabilityMeasure ν]

theorem Conc.near {F : Ω → ℝ} {L a : ℝ} (h : Conc μ F L) (L0 : 0 ≤ L) (ha : 2 * L ≤ a) : Near μ F a :=
  ⟨h.int, (h.abs_dev L0).trans ha⟩

theorem mp_int {T : Ω → Ω'} (hT : MeasurePreserving T μ ν) {F : Ω' → ℝ} (hF : AEStronglyMeasurable F ν) :
    ∫ x, F (T x) ∂μ = ∫ y, F y ∂ν := by
  have := integral_map (μ := μ) hT.measurable.aemeasurable (f := F) (by rw [hT.map_eq]; exact hF)
  rw [hT.map_eq] at this
  exact this.symm

theorem Near.comp {F : Ω' → ℝ} {a : ℝ} (h : Near ν F a) {T : Ω → Ω'} (hT : MeasurePreserving T μ ν) :
    Near μ (fun x => F (T x)) a ∧ ∫ x, F (T x) ∂μ = ∫ y, F y ∂ν := by
  have e := mp_int hT h.int.1
  refine ⟨⟨(hT.integrable_comp h.int.1).2 h.int, ?_⟩, e⟩
  rw [e, mp_int hT (F := fun y => |F y - ∫ y, F y ∂ν|) (h.int.sub (integrable_const _)).abs.1]
  exact h.dev

theorem Near.neg {F : Ω → ℝ} {a : ℝ} (h : Near μ F a) : Near μ (fun x => -F x) a := by
  refine ⟨h.int.neg, ?_⟩
  rw [integral_neg]
  refine le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))) h.dev
  change |-F x - -∫ y, F y ∂μ| = |F x - ∫ y, F y ∂μ|
  rw [neg_sub_neg, abs_sub_comm]

theorem Near.mono {F : Ω → ℝ} {a b : ℝ} (h : Near μ F a) (hab : a ≤ b) : Near μ F b := ⟨h.int, h.dev.trans hab⟩

/-- An inequality of means gives an inequality in `L¹`. -/
theorem Near.pos {F G : Ω → ℝ} {a b e : ℝ} (hF : Near μ F a) (hG : Near μ G b) (e0 : 0 ≤ e)
    (h : ∫ x, G x ∂μ ≤ ∫ x, F x ∂μ + e) : ∫ x, max (G x - F x) 0 ∂μ ≤ a + b + e := by
  have i1 : Integrable (fun x => |F x - ∫ x, F x ∂μ|) μ := (hF.int.sub (integrable_const (∫ x, F x ∂μ))).abs
  have i2 : Integrable (fun x => |G x - ∫ x, G x ∂μ|) μ := (hG.int.sub (integrable_const (∫ x, G x ∂μ))).abs
  have i12 : Integrable (fun x => |F x - ∫ x, F x ∂μ| + |G x - ∫ x, G x ∂μ|) μ := i1.add i2
  have i3 : Integrable (fun x => |F x - ∫ x, F x ∂μ| + |G x - ∫ x, G x ∂μ| + e) μ := i12.add (integrable_const _)
  have := integral_mono ((hG.int.sub hF.int).sup (integrable_const (0 : ℝ))) i3 fun x => by
    have h1 := neg_abs_le (F x - ∫ x, F x ∂μ)
    have h2 := le_abs_self (G x - ∫ x, G x ∂μ)
    have h3 := abs_nonneg (F x - ∫ x, F x ∂μ)
    have h4 := abs_nonneg (G x - ∫ x, G x ∂μ)
    exact max_le (by simp only [Pi.sub_apply]; linarith) (by linarith)
  refine this.trans ?_
  have e1 : ∫ x, (|F x - ∫ x, F x ∂μ| + |G x - ∫ x, G x ∂μ| + e) ∂μ =
      ∫ x, |F x - ∫ x, F x ∂μ| ∂μ + ∫ x, |G x - ∫ x, G x ∂μ| ∂μ + e := by
    rw [integral_add i12 (integrable_const _), integral_add i1 i2, integral_const, probReal_univ, one_smul]
  rw [e1]
  linarith [hF.dev, hG.dev]

/-- Two variables with nearly equal means are close in `L¹`. -/
theorem Near.abs {F G : Ω → ℝ} {a b e : ℝ} (hF : Near μ F a) (hG : Near μ G b)
    (h : |∫ x, G x ∂μ - ∫ x, F x ∂μ| ≤ e) : ∫ x, |G x - F x| ∂μ ≤ a + b + e := by
  have i1 : Integrable (fun x => |F x - ∫ x, F x ∂μ|) μ := (hF.int.sub (integrable_const (∫ x, F x ∂μ))).abs
  have i2 : Integrable (fun x => |G x - ∫ x, G x ∂μ|) μ := (hG.int.sub (integrable_const (∫ x, G x ∂μ))).abs
  have i12 : Integrable (fun x => |F x - ∫ x, F x ∂μ| + |G x - ∫ x, G x ∂μ|) μ := i1.add i2
  have i3 : Integrable (fun x => |F x - ∫ x, F x ∂μ| + |G x - ∫ x, G x ∂μ| + e) μ := i12.add (integrable_const _)
  have := integral_mono (hG.int.sub hF.int).abs i3 fun x => by
    have h1 := abs_le.1 (le_refl |F x - ∫ x, F x ∂μ|)
    have h2 := abs_le.1 (le_refl |G x - ∫ x, G x ∂μ|)
    have h3 := abs_le.1 h
    exact abs_le.2 ⟨by simp only [Pi.sub_apply]; linarith, by simp only [Pi.sub_apply]; linarith⟩
  refine this.trans ?_
  have e1 : ∫ x, (|F x - ∫ x, F x ∂μ| + |G x - ∫ x, G x ∂μ| + e) ∂μ =
      ∫ x, |F x - ∫ x, F x ∂μ| ∂μ + ∫ x, |G x - ∫ x, G x ∂μ| ∂μ + e := by
    rw [integral_add i12 (integrable_const _), integral_add i1 i2, integral_const, probReal_univ, one_smul]
  rw [e1]
  linarith [hF.dev, hG.dev]

end near

/-- The Gaussian variables of the primary and the auxiliary problems, on one probability space. -/
def both (m d s : Type) [Fintype m] [Fintype d] [Fintype s] :
    Measure (Matrix m d ℝ × (Matrix m s ℝ × Matrix d s ℝ)) := (gmat m d).prod (two m d s)

instance : IsProbabilityMeasure (both m d s) := by unfold both two; infer_instance

/-- The values of one game: all are close to their means, and the means are ordered. -/
structure Ordered {P R : Type} [TopologicalSpace P] [TopologicalSpace R] (l : ℝ) (Q : P → Matrix d s ℝ)
    (B : R → Matrix m s ℝ) (c : P → R → ℝ) (ε : ℝ) : Prop where
  prim_min : Near (both m d s) (fun x => vmin (primPay l Q B c x.1)) ε
  rot : Near (both m d s) (fun x => vmin (rotPay l Q B c x.2)) ε
  low : Near (both m d s) (fun x => vmin (lowPay l Q B c x.2)) ε
  high : Near (both m d s) (fun x => vmax (highPay l Q B c x.2)) ε
  prim_max : Near (both m d s) (fun x => vmax (primPay l Q B c x.1)) ε
  first : ∫ x, vmin (rotPay l Q B c x.2) ∂(both m d s) ≤ ∫ x, vmin (primPay l Q B c x.1) ∂(both m d s) + ε
  second : ∀ q, vmin (lowPay l Q B c q) ≤ vmin (rotPay l Q B c q)
  third : ∫ x, vmax (highPay l Q B c x.2) ∂(both m d s) ≤ ∫ x, vmin (lowPay l Q B c x.2) ∂(both m d s) + ε
  fourth : ∫ x, vmax (primPay l Q B c x.1) ∂(both m d s) ≤ ∫ x, vmax (highPay l Q B c x.2) ∂(both m d s) + ε

set_option maxHeartbeats 800000 in
/-- The ordering holds for all large sizes in a bounded ratio. -/
theorem ordered (s : Type) [Fintype s] [DecidableEq s] {C Cd ε : ℝ} (C0 : 0 < C) (D0 : 0 < Cd) (ε0 : 0 < ε) :
    ∃ N : ℕ, ∀ (m d : Type) [Fintype m] [Fintype d], N ≤ Fintype.card m →
      (Fintype.card d : ℝ) ≤ Cd * Fintype.card m → (Fintype.card m : ℝ) ≤ Cd * Fintype.card d →
      ∀ (P R : Type) [TopologicalSpace P] [CompactSpace P] [Nonempty P] [TopologicalSpace R]
        [CompactSpace R] [Nonempty R] (Q : P → Matrix d s ℝ) (B : R → Matrix m s ℝ) (c : P → R → ℝ),
        Duel P R Q B c C → Ordered (1 / √(Fintype.card m)) Q B c ε := by
  classical
  obtain ⟨K, hK⟩ : ∃ z : ℝ, z = 1 + √Cd := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  obtain ⟨N₁, h₁⟩ := first s K C0 D0 ε0
  obtain ⟨N₂, h₂⟩ := last s K C0 D0 ε0
  obtain ⟨l₀, l₀0, h₃⟩ := middle s C0 K0 ε0
  obtain ⟨C', hC'⟩ : ∃ z : ℝ, z = max C (K * C) := ⟨_, rfl⟩
  have C'0 : 0 < C' := by rw [hC']; positivity
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = C ^ 2 * (2 + √(Fintype.card s)) := ⟨_, rfl⟩
  have z0 : 0 < z := by rw [hz]; positivity
  obtain ⟨N₄, h₄⟩ := exists_nat_ge (max (max ((1 / l₀) ^ 2) (max ((4 * C' ^ 2 / ε) ^ 2) ((√Cd * (4 * C' ^ 2) / ε) ^ 2))) (max ((2 * z / ε) ^ 2)
    (max (Cd * N₂) (Cd * Fintype.card s))))
  refine ⟨max (max N₁ N₄) (max (Fintype.card s) 1), fun m d _ _ hm hd hd' P R _ _ _ _ _ _ Q B c h => ?_⟩
  have hsm : Fintype.card s ≤ Fintype.card m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have m0 : 0 < Fintype.card m := lt_of_lt_of_le one_pos ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
  have hm1 : N₁ ≤ Fintype.card m := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have hm4 : N₄ ≤ Fintype.card m := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  have M4 := h₄.trans (show (N₄ : ℝ) ≤ Fintype.card m by exact_mod_cast hm4)
  have Ma : (1 / l₀) ^ 2 ≤ Fintype.card m := (le_max_left _ _).trans ((le_max_left _ _).trans M4)
  have Mb : (4 * C' ^ 2 / ε) ^ 2 ≤ Fintype.card m :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans M4))
  have Mb' : (√Cd * (4 * C' ^ 2) / ε) ^ 2 ≤ Fintype.card m :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans M4))
  have Mc : (2 * z / ε) ^ 2 ≤ Fintype.card m := (le_max_left _ _).trans ((le_max_right _ _).trans M4)
  have Md : Cd * N₂ ≤ Fintype.card m := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans M4))
  have Me : Cd * Fintype.card s ≤ Fintype.card m :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans M4))
  have hd2 : N₂ ≤ Fintype.card d := by
    have := le_of_mul_le_mul_left (Md.trans hd') D0
    exact_mod_cast this
  have hsd : Fintype.card s ≤ Fintype.card d := by
    have := le_of_mul_le_mul_left (Me.trans hd') D0
    exact_mod_cast this
  have m0' : (0 : ℝ) < Fintype.card m := by exact_mod_cast m0
  have d0 : 0 < Fintype.card d := by
    have : 0 < Cd * (Fintype.card d : ℝ) := lt_of_lt_of_le m0' hd'
    have := pos_of_mul_pos_right this D0.le
    exact_mod_cast this
  have r0 : 0 < √(Fintype.card m : ℝ) := sqrt_pos.2 m0'
  have big : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ Fintype.card m → x ≤ √(Fintype.card m) := fun x x0 hx => by
    rw [← sqrt_sq x0]; exact sqrt_le_sqrt hx
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 1 / √(Fintype.card m) := ⟨_, rfl⟩
  rw [← hl]
  have l0 : 0 < l := by rw [hl]; positivity
  have ll : l ≤ l₀ := by
    rw [hl, div_le_iff₀ r0, mul_comm, ← div_le_iff₀ l₀0]
    exact big _ (by positivity) Ma
  have lm : l * √(Fintype.card m) ≤ K := by
    rw [hl, one_div_mul_cancel r0.ne', hK]
    linarith [sqrt_nonneg Cd]
  have ld : l * √(Fintype.card d) ≤ K := by
    rw [hl, one_div_mul_eq_div, div_le_iff₀ r0]
    refine (sqrt_le_sqrt hd).trans ?_
    rw [sqrt_mul D0.le, hK]
    nlinarith
  have hs := h.swap
  have b1 : 2 * (C' / √(Fintype.card m) * C') ≤ ε := by
    have := big _ (by positivity) Mb
    rw [div_le_iff₀ ε0] at this
    have e : 2 * (C' / √(Fintype.card m) * C') = 2 * C' ^ 2 / √(Fintype.card m) := by ring
    rw [e, div_le_iff₀ r0]
    nlinarith [pow_pos C'0 2]
  have b2 : 2 * (C' / √(Fintype.card m) * (2 * C')) ≤ ε := by
    have := big _ (by positivity) Mb
    rw [div_le_iff₀ ε0] at this
    have e : 2 * (C' / √(Fintype.card m) * (2 * C')) = 4 * C' ^ 2 / √(Fintype.card m) := by ring
    rw [e, div_le_iff₀ r0]
    linarith
  have b3 : 2 * slope s l C ≤ ε := by
    have := big _ (by positivity) Mc
    rw [div_le_iff₀ ε0] at this
    unfold slope
    rw [← hz, hl]
    have e : 2 * (1 / √(Fintype.card m) * z) = 2 * z / √(Fintype.card m) := by ring
    rw [e, div_le_iff₀ r0]
    linarith
  have hloss := h.loss C0 l0 m0 lm
  rw [← hC'] at hloss
  have c1 : Conc (gmat m d) (fun X => vmin (primPay l Q B c X)) _ := hloss.prim_conc C'0 m0
  have c2 : Conc (two m d s) (fun q => vmin (rotPay l Q B c q)) _ := hloss.aux_conc C'0 m0 hsm
  have L0 := slope_pos s l0 C0
  have c3 := (h.low_pay C0 l0 hsm).vmin_conc L0
  have mpfst : MeasurePreserving (Prod.fst : _ × _ → _) (both m d s) (gmat m d) := by
    unfold both; exact measurePreserving_fst
  have mpsnd : MeasurePreserving (Prod.snd : _ × _ → _) (both m d s) (two m d s) := by
    unfold both; exact measurePreserving_snd
  have c4 := (hs.low_pay C0 l0 hsd).vmin_conc L0
  have n1 := (c1.near (by positivity) b1).comp mpfst
  have n2 := (c2.near (by positivity) b2).comp mpsnd
  have n3 := (c3.near L0.le b3).comp mpsnd
  have n4' : Near (two m d s) (fun q => vmax (highPay l Q B c q)) ε := by
    simp only [vmax_high]
    exact ((c4.near L0.le b3).comp flip_law).1.neg
  have n4 := n4'.comp mpsnd
  have ls : Loss R B (fun b (Y : Matrix d s ℝ) => ⨆ p, (-c p b + l * dot (Q p) Y)) C' := by
    have := hs.loss C0 l0 d0 ld
    rwa [← hC'] at this
  have c5 : Conc (gmat d m) (fun X => vmin (primPay l B Q (fun b p => -c p b) X)) _ := ls.prim_conc C'0 d0
  have b4 : 2 * (C' / √(Fintype.card d) * C') ≤ ε := by
    have h1 := big _ (by positivity) Mb'
    rw [div_le_iff₀ ε0] at h1
    have rd : 0 < √(Fintype.card d : ℝ) := sqrt_pos.2 (by exact_mod_cast d0)
    have e : 2 * (C' / √(Fintype.card d) * C') = 2 * C' ^ 2 / √(Fintype.card d) := by ring
    have h2 : √(Fintype.card m : ℝ) ≤ √Cd * √(Fintype.card d) := by
      rw [← sqrt_mul D0.le]; exact sqrt_le_sqrt hd'
    have h3 : √Cd * (4 * C' ^ 2) ≤ √Cd * (√(Fintype.card d) * ε) := by
      have := mul_le_mul_of_nonneg_right h2 ε0.le
      linarith
    have h4 := le_of_mul_le_mul_left h3 (sqrt_pos.2 D0)
    rw [e, div_le_iff₀ rd]
    linarith [pow_pos C'0 2]
  have n5' : Near (gmat m d) (fun X => vmax (primPay l Q B c X)) ε := by
    simp only [vmax_prim]
    exact ((c5.near (by positivity) b4).comp trans_law).1.neg
  have n5 := n5'.comp mpfst
  refine ⟨n1.1, n2.1, n3.1, n4.1, n5.1, ?_, fun q => h.low_le_rot l0 hsm C0 q, ?_, ?_⟩
  · rw [n1.2, n2.2]
    exact h₁ m d hm1 hsd hd l l0 lm P R Q B c h
  · rw [n3.2, n4.2]
    exact h₃ m d hsm hsd m0 d0 l l0 ll lm ld P R Q B c h
  · rw [n5.2, n4.2]
    exact h₂ m d hd2 hsd hsm hd' l l0 ld P R Q B c h

namespace Ordered
variable {P R : Type} [TopologicalSpace P] [TopologicalSpace R] {l ε : ℝ} {Q : P → Matrix d s ℝ}
    {B : R → Matrix m s ℝ} {c : P → R → ℝ} (h : Ordered l Q B c ε)
include h

/-- **Theorem 4.** The negative part of each successive difference is small in `L¹`. The second
line places the value with one common rotation between the first two values. -/
theorem chain (ε0 : 0 ≤ ε) :
    ∫ x, max (vmin (lowPay l Q B c x.2) - vmin (primPay l Q B c x.1)) 0 ∂(both m d s) ≤ 3 * ε ∧
    (∫ x, max (vmin (rotPay l Q B c x.2) - vmin (primPay l Q B c x.1)) 0 ∂(both m d s) ≤ 3 * ε ∧
      ∀ q, vmin (lowPay l Q B c q) ≤ vmin (rotPay l Q B c q)) ∧
    ∫ x, max (vmax (highPay l Q B c x.2) - vmin (lowPay l Q B c x.2)) 0 ∂(both m d s) ≤ 3 * ε ∧
    ∫ x, max (vmax (primPay l Q B c x.1) - vmax (highPay l Q B c x.2)) 0 ∂(both m d s) ≤ 3 * ε := by
  have h0 := (integral_mono h.low.int h.rot.int fun x => h.second x.2).trans h.first
  refine ⟨(h.prim_min.pos h.low ε0 h0).trans (by linarith), ⟨(h.prim_min.pos h.rot ε0 h.first).trans (by linarith),
    h.second⟩, (h.low.pos h.high ε0 h.third).trans (by linarith), (h.high.pos h.prim_max ε0 h.fourth).trans (by linarith)⟩

/-- All values agree when the expected gap of the primary problem is small. -/
theorem agree {δ : ℝ} (gap : ∫ x, vmin (primPay l Q B c x.1) ∂(both m d s) ≤
      ∫ x, vmax (primPay l Q B c x.1) ∂(both m d s) + δ) (δ0 : 0 ≤ δ) (ε0 : 0 ≤ ε) :
    ∫ x, |vmin (rotPay l Q B c x.2) - vmin (primPay l Q B c x.1)| ∂(both m d s) ≤ 5 * ε + δ ∧
    ∫ x, |vmin (lowPay l Q B c x.2) - vmin (primPay l Q B c x.1)| ∂(both m d s) ≤ 5 * ε + δ ∧
    ∫ x, |vmax (highPay l Q B c x.2) - vmin (primPay l Q B c x.1)| ∂(both m d s) ≤ 5 * ε + δ ∧
    ∫ x, |vmax (primPay l Q B c x.1) - vmin (primPay l Q B c x.1)| ∂(both m d s) ≤ 5 * ε + δ := by
  have h0 := integral_mono h.low.int h.rot.int fun x => h.second x.2
  have h1 := h.first
  have h3 := h.third
  have h4 := h.fourth
  refine ⟨(h.prim_min.abs h.rot (e := 3 * ε + δ) ?_).trans (by linarith),
    (h.prim_min.abs h.low (e := 3 * ε + δ) ?_).trans (by linarith),
    (h.prim_min.abs h.high (e := 3 * ε + δ) ?_).trans (by linarith),
    (h.prim_min.abs h.prim_max (e := 3 * ε + δ) ?_).trans (by linarith)⟩ <;>
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Ordered

/-- A continuous payoff on compact convex sets, convex in the first player and concave in the
second, has a value. -/
theorem value_exists {E F : Type} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [TopologicalSpace F] [AddCommGroup F] [Module ℝ F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] {X : Set E} {Y : Set F} (cX : Convex ℝ X) (kX : IsCompact X) (nX : X.Nonempty)
    (cY : Convex ℝ Y) (kY : IsCompact Y) (nY : Y.Nonempty) {f : E → F → ℝ}
    (hf : Continuous fun z : X × Y => f z.1 z.2) (h1 : ∀ y ∈ Y, ConvexOn ℝ X fun x => f x y)
    (h2 : ∀ x ∈ X, ConcaveOn ℝ Y fun y => f x y) :
    vmin (fun (x : X) (y : Y) => f x y) ≤ vmax (fun (x : X) (y : Y) => f x y) := by
  have : CompactSpace X := isCompact_iff_compactSpace.1 kX
  have : CompactSpace Y := isCompact_iff_compactSpace.1 kY
  have : Nonempty X := nX.to_subtype
  have : Nonempty Y := nY.to_subtype
  have c1 : ∀ y ∈ Y, ContinuousOn (fun x => f x y) X := fun y hy =>
    continuousOn_iff_continuous_domRestrict.2 (hf.comp (Continuous.prodMk_left (⟨y, hy⟩ : Y)))
  have c2 : ∀ x ∈ X, ContinuousOn (fun y => f x y) Y := fun x hx =>
    continuousOn_iff_continuous_domRestrict.2 (hf.comp (Continuous.prodMk_right (⟨x, hx⟩ : X)))
  obtain ⟨a, ha, b, hb, hs⟩ := Sion.exists_isSaddlePointOn (X := X) (Y := Y) (f := f) nX cX kX
    (fun y hy => (c1 y hy).lowerSemicontinuousOn) (fun y hy => (h1 y hy).quasiconvexOn) cY nY kY
    (fun x hx => (c2 x hx).upperSemicontinuousOn) (fun x hx => (h2 x hx).quasiconcaveOn)
  have s1 : vmin (fun (x : X) (y : Y) => f x y) ≤ f a b :=
    (inf_le (sup_cont hf) (⟨a, ha⟩ : X)).trans (ciSup_le fun y => hs a ha y y.2)
  have s2 : f a b ≤ vmax (fun (x : X) (y : Y) => f x y) := by
    refine le_trans (le_ciInf fun x : X => hs x x.2 b hb) ?_
    exact le_sup (φ := fun y : Y => ⨅ x : X, f x y)
      (inf_cont (φ := fun (y : Y) (x : X) => f x y) (hf.comp continuous_swap)) ⟨b, hb⟩
  exact s1.trans s2

end MNL
