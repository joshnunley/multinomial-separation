import Grid
import Mathlib.Probability.ProductMeasure

/-! **The matrix Gaussian min-max theorem (Theorem 4).** The four values are ordered up to an
error that is small uniformly in the size of the matrices, in mean and in `L¹`. -/

open MeasureTheory ProbabilityTheory Matrix Real Set Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {m d s t : Type} [Fintype m] [Fintype d] [Fintype s] [Fintype t] [DecidableEq s]

/-- The payoff with one common rotation. -/
def rotPay {P R : Type} (l : ℝ) (Q : P → Matrix d s ℝ) (B : R → Matrix m s ℝ) (c : P → R → ℝ)
    (q : Matrix m s ℝ × Matrix d s ℝ) (z : P × frames m s) (b : R) : ℝ :=
  c z.1 b + l * dot (B b) (aux (Q z.1) z.2.1 q)

namespace Duel
variable {P R : Type} [TopologicalSpace P] [CompactSpace P] [Nonempty P] [TopologicalSpace R]
    [CompactSpace R] [Nonempty R] {Q : P → Matrix d s ℝ}
    {B : R → Matrix m s ℝ} {c : P → R → ℝ} {C l : ℝ} (h : Duel P R Q B c C) (C0 : 0 < C) (l0 : 0 < l)
include h

theorem out_cont (l : ℝ) : Continuous fun x : (P × Matrix m s ℝ) × R => c x.1.1 x.2 + l * dot (B x.2) x.1.2 := by
  have c1 : Continuous fun x : (P × Matrix m s ℝ) × R => c x.1.1 x.2 :=
    h.contc.comp (f := fun x : (P × Matrix m s ℝ) × R => (x.1.1, x.2)) (by fun_prop)
  have c2 : Continuous fun x : (P × Matrix m s ℝ) × R => dot (B x.2) x.1.2 :=
    dot_cont.comp ((h.contB.comp continuous_snd).prodMk (continuous_snd.comp continuous_fst))
  exact c1.add (continuous_const.mul c2)

theorem out_slice (l : ℝ) (p : P) (Y : Matrix m s ℝ) : Continuous fun b => c p b + l * dot (B b) Y :=
  (h.out_cont l).comp (Continuous.prodMk_right (p, Y))

include C0 l0

/-- The loss that the minimizing player faces. -/
theorem loss {K : ℝ} (m0 : 0 < Fintype.card m) (hK : l * √(Fintype.card m) ≤ K) :
    Loss P Q (fun p (Y : Matrix m s ℝ) => ⨆ b, (c p b + l * dot (B b) Y)) (max C (K * C)) where
  contQ := h.contQ
  size p := (h.sizeQ p).trans (pow_le_pow_left₀ C0.le (le_max_left _ _) 2)
  cont := sup_cont (φ := fun (x : P × Matrix m s ℝ) b => c x.1 b + l * dot (B b) x.2) (h.out_cont l)
  lip p Y Z := by
    have r0 : 0 < √(Fintype.card m : ℝ) := sqrt_pos.2 (by exact_mod_cast m0)
    refine sup_close (h.out_slice l p Y) (h.out_slice l p Z) fun b => ?_
    have e : c p b + l * dot (B b) Y - (c p b + l * dot (B b) Z) = l * dot (B b) (Y - Z) := by
      rw [dot_sub_right]; ring
    rw [e, abs_mul, abs_of_pos l0]
    have h1 := mul_le_mul_of_nonneg_left (dot_le_norms (B b) (Y - Z) (root_le C0.le (h.sizeB b))) l0.le
    refine h1.trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)
    rw [le_div_iff₀ r0]
    calc l * C * √(Fintype.card m) = l * √(Fintype.card m) * C := by ring
      _ ≤ K * C := mul_le_mul_of_nonneg_right hK C0.le
      _ ≤ _ := le_max_right _ _

omit C0 in
/-- The value with a common rotation is at least the value with a rotation for each choice. -/
theorem low_le_rot (hsm : Fintype.card s ≤ Fintype.card m) (C0 : 0 < C) (q : Matrix m s ℝ × Matrix d s ℝ) :
    vmin (lowPay l Q B c q) ≤ vmin (rotPay l Q B c q) := by
  have : Nonempty (frames m s) := (frames_nonempty hsm).to_subtype
  have hl := h.low_pay C0 l0 hsm
  refine le_ciInf fun z => (inf_le (hl.top q) z.1).trans (ciSup_le fun b => ?_)
  refine le_trans ?_ (le_sup (h.out_slice l z.1 (aux (Q z.1) z.2.1 q)) b)
  unfold lowPay
  have h1 := dot_le_nuc hsm (B b * (Q z.1)ᵀ * q.2) (frames_sub z.2.2)
  have h2 : dot (B b) (z.2.1 * q.2ᵀ * Q z.1) = dot (B b * (Q z.1)ᵀ * q.2) z.2.1 := by
    rw [dot_eq_trace, dot_eq_trace]
    have e := trace_mul_comm ((B b)ᵀ * z.2.1 * q.2ᵀ) (Q z.1)
    have e' := trace_transpose ((B b * (Q z.1)ᵀ * q.2)ᵀ * z.2.1)
    have e'' := trace_mul_comm (Q z.1 * (B b)ᵀ * z.2.1) q.2ᵀ
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc] at e e' e'' ⊢
    rw [e, e'']
  rw [aux, dot_sub_right, h2]
  have := mul_le_mul_of_nonneg_left h1 l0.le
  linarith

end Duel

/-- The first two inequalities in mean: the primary value, the value with one common rotation, and
the value with a rotation for each choice. -/
theorem first (s : Type) [Fintype s] [DecidableEq s] {C Cd ε : ℝ} (K : ℝ) (C0 : 0 < C) (D0 : 0 < Cd) (ε0 : 0 < ε) :
    ∃ N : ℕ, ∀ (m d : Type) [Fintype m] [Fintype d], N ≤ Fintype.card m → Fintype.card s ≤ Fintype.card d →
      (Fintype.card d : ℝ) ≤ Cd * Fintype.card m → ∀ l : ℝ, 0 < l → l * √(Fintype.card m) ≤ K →
      ∀ (P R : Type) [TopologicalSpace P] [CompactSpace P] [Nonempty P] [TopologicalSpace R]
        [CompactSpace R] [Nonempty R] (Q : P → Matrix d s ℝ) (B : R → Matrix m s ℝ) (c : P → R → ℝ),
        Duel P R Q B c C →
        ∫ q, vmin (rotPay l Q B c q) ∂(two m d s) ≤ ∫ X, vmin (primPay l Q B c X) ∂(gmat m d) + ε := by
  obtain ⟨N, hN⟩ := rotate s (show 0 < max C (K * C) by positivity) D0 ε0
  refine ⟨max N 1, fun m d _ _ hm hsd hd l l0 hK P R _ _ _ _ _ _ Q B c h => ?_⟩
  exact hN m d ((le_max_left _ _).trans hm) hsd hd P Q _
    (h.loss C0 l0 (lt_of_lt_of_le one_pos ((le_max_right _ _).trans hm)) hK)

theorem turn_law : MeasurePreserving (fun X : Matrix m d ℝ => Xᵀ) (gmat m d) (gmat d m) := by
  have flat : ∀ (a b : Type) [Fintype a] [Fintype b], MeasurePreserving (MeasurableEquiv.curry a b ℝ).symm (gm a b)
      (Measure.pi fun _ : a × b => gaussianReal 0 1) := fun a b _ _ => by
    refine ⟨MeasurableEquiv.measurable _, ?_⟩
    have h := Measure.infinitePi_map_curry_symm (ι := a) (κ := b) (fun _ _ => gaussianReal 0 1)
    simp only [Measure.infinitePi_eq_pi] at h
    exact h
  have sw : MeasurePreserving (fun (f : m × d → ℝ) (p : d × m) => f p.swap) (Measure.pi fun _ : m × d => gaussianReal 0 1)
      (Measure.pi fun _ : d × m => gaussianReal 0 1) := by
    have h := measurePreserving_piCongrLeft (α := fun _ : d × m => ℝ) (fun _ => gaussianReal 0 1) (Equiv.prodComm m d)
    convert h using 1
    funext f p
    have := Equiv.piCongrLeft_apply_apply (P := fun _ : d × m => ℝ) (Equiv.prodComm m d) f p.swap
    exact this.symm
  exact ((flat d m).symm _).comp (sw.comp (flat m d))

theorem trans_law [DecidableEq m] : MeasurePreserving (fun X : Matrix m d ℝ => -Xᵀ) (gmat m d) (gmat d m) :=
  (neg_law (m := d) (s := m)).comp turn_law

theorem vmax_prim {P R : Type} (l : ℝ) (Q : P → Matrix d s ℝ) (B : R → Matrix m s ℝ) (c : P → R → ℝ)
    (X : Matrix m d ℝ) : vmax (primPay l Q B c X) = -vmin (primPay l B Q (fun b p => -c p b) (-Xᵀ)) := by
  have : primPay l B Q (fun b p => -c p b) (-Xᵀ) = fun b p => -primPay l Q B c X p b := by
    funext b p
    have e : dot (Q p) (-Xᵀ * B b) = -dot (B b) (X * Q p) := by
      rw [Matrix.neg_mul, dot_comm, dot_neg_left, dot_comm, dot_eq_trace, dot_eq_trace, ← trace_transpose]
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    unfold primPay
    rw [e]
    ring
  rw [this, vmin_neg, neg_neg]

/-- The last inequality in mean, from the transposed problem. -/
theorem last (s : Type) [Fintype s] [DecidableEq s] {C Cd ε : ℝ} (K : ℝ) (C0 : 0 < C) (D0 : 0 < Cd) (ε0 : 0 < ε) :
    ∃ N : ℕ, ∀ (m d : Type) [Fintype m] [Fintype d], N ≤ Fintype.card d → Fintype.card s ≤ Fintype.card d →
      Fintype.card s ≤ Fintype.card m →
      (Fintype.card m : ℝ) ≤ Cd * Fintype.card d → ∀ l : ℝ, 0 < l → l * √(Fintype.card d) ≤ K →
      ∀ (P R : Type) [TopologicalSpace P] [CompactSpace P] [Nonempty P] [TopologicalSpace R]
        [CompactSpace R] [Nonempty R] (Q : P → Matrix d s ℝ) (B : R → Matrix m s ℝ) (c : P → R → ℝ),
        Duel P R Q B c C →
        ∫ X, vmax (primPay l Q B c X) ∂(gmat m d) ≤ ∫ q, vmax (highPay l Q B c q) ∂(two m d s) + ε := by
  classical
  obtain ⟨N, hN⟩ := first s K C0 D0 ε0
  refine ⟨max N 1, fun m d _ _ hd hsd hsm hm l l0 hK P R _ _ _ _ _ _ Q B c h => ?_⟩
  have d0 : 0 < Fintype.card d := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hd)
  have hs := h.swap
  have h1 := hN d m ((le_max_left _ _).trans hd) hsm hm l l0 hK R P B Q _ hs
  have hlow := hs.low_pay C0 l0 hsd
  have hloss := hs.loss C0 l0 d0 hK
  have cp : Measurable fun X => vmin (primPay l B Q (fun b p => -c p b) X) :=
    (inf_cont (φ := fun X b => ⨆ p, (-c p b + l * dot (Q p) (X * B b))) hloss.prim_cont).measurable
  have e1 : ∫ X, vmax (primPay l Q B c X) ∂(gmat m d) = -∫ X, vmin (primPay l B Q (fun b p => -c p b) X) ∂(gmat d m) := by
    simp only [vmax_prim]
    rw [integral_neg]
    have mp := trans_law (m := m) (d := d)
    have := integral_map (μ := gmat m d) mp.measurable.aemeasurable (f := fun X => vmin (primPay l B Q (fun b p => -c p b) X))
      cp.aestronglyMeasurable
    rw [mp.map_eq] at this
    rw [this]
  have e2 : ∫ q, vmax (highPay l Q B c q) ∂(two m d s) = -∫ q, vmin (lowPay l B Q (fun b p => -c p b) q) ∂(two d m s) := by
    simp only [vmax_high]
    rw [integral_neg, mean_flip hlow.vmin_cont.measurable]
  have cr : Conc (two d m s) (fun q => vmin (rotPay l B Q (fun b p => -c p b) q)) _ :=
    hloss.aux_conc (lt_of_lt_of_le C0 (le_max_left _ _)) d0 hsd
  have h2 := integral_mono (hlow.vmin_conc (slope_pos s l0 C0)).int cr.int fun q => hs.low_le_rot l0 hsd C0 q
  rw [e1, e2]
  linarith

end MNL
