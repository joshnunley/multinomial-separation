import Game

/-! **The four payoffs.** The primary bilinear payoff, the payoffs with one common rotation for
either player, and the ordinary payoff. When the second root is nearly constant, the rotation can
be chosen before the game and does not change its mean value. -/

open MeasureTheory ProbabilityTheory Matrix Real Set Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {m d s t : Type} [Fintype m] [Fintype d] [Fintype s] [Fintype t] [DecidableEq s]

/-- Two compact spaces of choices, each with a matrix of size at most `C`, and an offset. -/
structure Duel (P R : Type) [TopologicalSpace P] [TopologicalSpace R] (Q : P → Matrix d s ℝ)
    (B : R → Matrix m s ℝ) (c : P → R → ℝ) (C : ℝ) : Prop where
  contQ : Continuous Q
  contB : Continuous B
  contc : Continuous fun x : P × R => c x.1 x.2
  sizeQ : ∀ p, sqn (Q p) ≤ C ^ 2
  sizeB : ∀ b, sqn (B b) ≤ C ^ 2

section pays
variable {P R : Type} (l : ℝ) (Q : P → Matrix d s ℝ) (B : R → Matrix m s ℝ) (c : P → R → ℝ)

/-- The primary payoff. -/
def primPay (X : Matrix m d ℝ) (p : P) (b : R) : ℝ := c p b + l * dot (B b) (X * Q p)

/-- The payoff with a rotation chosen against the maximizing player. -/
def lowPay (q : Matrix m s ℝ × Matrix d s ℝ) (p : P) (b : R) : ℝ :=
  c p b + l * (dot (B b) (q.1 * rt (Q p)) - nuc (B b * (Q p)ᵀ * q.2))

/-- The payoff with a rotation chosen against the minimizing player. -/
def highPay (q : Matrix m s ℝ × Matrix d s ℝ) (p : P) (b : R) : ℝ :=
  c p b + l * (dot (Q p) (q.2 * rt (B b)) + nuc (Q p * (B b)ᵀ * q.1))

/-- The ordinary payoff. -/
def zeroPay (q : Matrix m s ℝ × Matrix d s ℝ) (p : P) (b : R) : ℝ :=
  c p b + l * (dot (B b) (q.1 * rt (Q p)) + dot (Q p) (q.2 * rt (B b)))

/-- The ordinary payoff with a constant second root. -/
def flatPay (D : Matrix s s ℝ) (q : Matrix m s ℝ × Matrix d s ℝ) (p : P) (b : R) : ℝ :=
  c p b + l * (dot (B b) (q.1 * rt (Q p)) + dot (Q p) (q.2 * D))

end pays

theorem dot_le_norms (A : Matrix m s ℝ) (Z : Matrix m s ℝ) {c : ℝ} (hA : √(sqn A) ≤ c) :
    |dot A Z| ≤ c * √(sqn Z) := (abs_dot_le A Z).trans (mul_le_mul_of_nonneg_right hA (sqrt_nonneg _))

theorem root_le {A : Matrix m s ℝ} {C : ℝ} (C0 : 0 ≤ C) (h : sqn A ≤ C ^ 2) : √(sqn A) ≤ C := by
  rw [← sqrt_sq C0]
  exact sqrt_le_sqrt h

theorem dot_cont : Continuous fun x : Matrix m s ℝ × Matrix m s ℝ => dot x.1 x.2 := by
  unfold dot
  fun_prop

/-- The Lipschitz constant used for all payoffs. -/
def slope (s : Type) [Fintype s] (l C : ℝ) : ℝ := l * (C ^ 2 * (2 + √(Fintype.card s)))

theorem slope_pos (s : Type) [Fintype s] {l C : ℝ} (l0 : 0 < l) (C0 : 0 < C) : 0 < slope s l C := by
  unfold slope; positivity

theorem first_le {a b : ℝ} (hb : 0 ≤ b) : √a ≤ √(a + b) := sqrt_le_sqrt (by linarith)
theorem second_le {a b : ℝ} (ha : 0 ≤ a) : √b ≤ √(a + b) := sqrt_le_sqrt (by linarith)

namespace Duel
variable {P R : Type} [TopologicalSpace P] [TopologicalSpace R] {Q : P → Matrix d s ℝ}
    {B : R → Matrix m s ℝ} {c : P → R → ℝ} {C l : ℝ} (h : Duel P R Q B c C) (C0 : 0 < C) (l0 : 0 < l)
include h

theorem restrict (A : Set P) (E : Set R) : Duel A E (fun p => Q p) (fun b => B b) (fun p b => c p b) C where
  contQ := h.contQ.comp continuous_subtype_val
  contB := h.contB.comp continuous_subtype_val
  contc := h.contc.comp (f := fun x : A × E => (x.1.1, x.2.1)) (by fun_prop)
  sizeQ p := h.sizeQ p
  sizeB b := h.sizeB b

theorem swap : Duel R P B Q (fun b p => -c p b) C where
  contQ := h.contB
  contB := h.contQ
  contc := (h.contc.comp (f := fun x : R × P => (x.2, x.1)) (by fun_prop)).neg
  sizeQ := h.sizeB
  sizeB := h.sizeQ

include C0 in
theorem first_lip (Δ : Matrix m s ℝ) (p : P) (b : R) : |dot (B b) (Δ * rt (Q p))| ≤ C ^ 2 * √(sqn Δ) := by
  refine (dot_le_norms _ _ (root_le C0.le (h.sizeB b))).trans ?_
  rw [sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_mul_le _ _ C0.le (by rw [sqn_rt]; exact h.sizeQ p)) C0.le

theorem dotB_cont : Continuous fun x : (Matrix m s ℝ × Matrix d s ℝ) × P × R => dot (B x.2.2) (x.1.1 * rt (Q x.2.1)) := by
  have c1 : Continuous fun x : (Matrix m s ℝ × Matrix d s ℝ) × P × R => B x.2.2 :=
    h.contB.comp (continuous_snd.comp continuous_snd)
  have c2 : Continuous fun x : (Matrix m s ℝ × Matrix d s ℝ) × P × R => x.1.1 * rt (Q x.2.1) :=
    (continuous_fst.comp continuous_fst).matrix_mul
      (continuous_rt.comp (h.contQ.comp (continuous_fst.comp continuous_snd)))
  exact dot_cont.comp (c1.prodMk c2)

theorem off_cont : Continuous fun x : (Matrix m s ℝ × Matrix d s ℝ) × P × R => c x.2.1 x.2.2 :=
  h.contc.comp continuous_snd

include C0 l0

theorem flat_pay {D : Matrix s s ℝ} (hD : sqn D ≤ C ^ 2) : Pay (flatPay l Q B c D) (slope s l C) where
  cont := by
    have c1 : Continuous fun x : (Matrix m s ℝ × Matrix d s ℝ) × P × R => dot (Q x.2.1) (x.1.2 * D) :=
      dot_cont.comp ((h.contQ.comp (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_snd.comp continuous_fst).matrix_mul continuous_const))
    exact h.off_cont.add (continuous_const.mul (h.dotB_cont.add c1))
  lip q q' p b := by
    have e : flatPay l Q B c D q p b - flatPay l Q B c D q' p b =
        l * (dot (B b) ((q.1 - q'.1) * rt (Q p)) + dot (Q p) ((q.2 - q'.2) * D)) := by
      unfold flatPay
      rw [Matrix.sub_mul, Matrix.sub_mul, dot_sub_right, dot_sub_right]
      ring
    have h1 := h.first_lip C0 (q.1 - q'.1) p b
    have h2 : |dot (Q p) ((q.2 - q'.2) * D)| ≤ C ^ 2 * √(sqn (q.2 - q'.2)) := by
      refine (dot_le_norms _ _ (root_le C0.le (h.sizeQ p))).trans ?_
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_mul_le _ _ C0.le hD) C0.le
    rw [e, abs_mul, abs_of_pos l0, slope, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) l0.le
    have a1 := mul_le_mul_of_nonneg_left (first_le (a := sqn (q.1 - q'.1)) (sqn_nonneg (q.2 - q'.2))) (sq_nonneg C)
    have a2 := mul_le_mul_of_nonneg_left (second_le (b := sqn (q.2 - q'.2)) (sqn_nonneg (q.1 - q'.1))) (sq_nonneg C)
    have a3 : 0 ≤ C ^ 2 * √(Fintype.card s) * √(sqn (q.1 - q'.1) + sqn (q.2 - q'.2)) := by positivity
    nlinarith

theorem zero_pay : Pay (zeroPay l Q B c) (slope s l C) where
  cont := by
    have c1 : Continuous fun x : (Matrix m s ℝ × Matrix d s ℝ) × P × R => dot (Q x.2.1) (x.1.2 * rt (B x.2.2)) :=
      dot_cont.comp ((h.contQ.comp (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_snd.comp continuous_fst).matrix_mul
          (continuous_rt.comp (h.contB.comp (continuous_snd.comp continuous_snd)))))
    exact h.off_cont.add (continuous_const.mul (h.dotB_cont.add c1))
  lip q q' p b := (h.flat_pay C0 l0 (D := rt (B b)) (by rw [sqn_rt]; exact h.sizeB b)).lip q q' p b

theorem low_pay (hsm : Fintype.card s ≤ Fintype.card m) : Pay (lowPay l Q B c) (slope s l C) where
  cont := by
    have c1 : Continuous fun x : (Matrix m s ℝ × Matrix d s ℝ) × P × R => nuc (B x.2.2 * (Q x.2.1)ᵀ * x.1.2) :=
      nuc_cont.comp (((h.contB.comp (continuous_snd.comp continuous_snd)).matrix_mul
        (h.contQ.comp (continuous_fst.comp continuous_snd)).matrix_transpose).matrix_mul
          (continuous_snd.comp continuous_fst))
    exact h.off_cont.add (continuous_const.mul (h.dotB_cont.sub c1))
  lip q q' p b := by
    have e : lowPay l Q B c q p b - lowPay l Q B c q' p b = l * (dot (B b) ((q.1 - q'.1) * rt (Q p)) -
        (nuc (B b * (Q p)ᵀ * q.2) - nuc (B b * (Q p)ᵀ * q'.2))) := by
      unfold lowPay
      rw [Matrix.sub_mul, dot_sub_right]
      ring
    have h1 := h.first_lip C0 (q.1 - q'.1) p b
    have h2 : |nuc (B b * (Q p)ᵀ * q.2) - nuc (B b * (Q p)ᵀ * q'.2)| ≤
        √(Fintype.card s) * (C ^ 2 * √(sqn (q.2 - q'.2))) := by
      refine (nuc_lip hsm _ _).trans (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _))
      rw [← Matrix.mul_sub, ← sqrt_sq (sq_nonneg C), ← sqrt_mul (sq_nonneg _)]
      refine sqrt_le_sqrt ((sqn_mul _ _).trans (mul_le_mul_of_nonneg_right ((sqn_mul _ _).trans ?_) (sqn_nonneg _)))
      rw [sqn_transpose, sq (C ^ 2)]
      exact mul_le_mul (h.sizeB b) (h.sizeQ p) (sqn_nonneg _) (sq_nonneg _)
    rw [e, abs_mul, abs_of_pos l0, slope, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) l0.le
    have a1 := mul_le_mul_of_nonneg_left (first_le (a := sqn (q.1 - q'.1)) (sqn_nonneg (q.2 - q'.2))) (sq_nonneg C)
    have a2 := mul_le_mul_of_nonneg_left (second_le (b := sqn (q.2 - q'.2)) (sqn_nonneg (q.1 - q'.1)))
      (show 0 ≤ √(Fintype.card s) * C ^ 2 by positivity)
    have a3 : 0 ≤ C ^ 2 * √(sqn (q.1 - q'.1) + sqn (q.2 - q'.2)) := by positivity
    nlinarith

end Duel

/-! ### Exchanging the players -/

theorem nuc_neg (M : Matrix m s ℝ) : nuc (-M) = nuc M := by
  unfold nuc rt
  rw [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

section flip
variable {P R : Type} (l : ℝ) (Q : P → Matrix d s ℝ) (B : R → Matrix m s ℝ) (c : P → R → ℝ)

/-- The change of the noise when the players are exchanged. -/
def flip (q : Matrix m s ℝ × Matrix d s ℝ) : Matrix d s ℝ × Matrix m s ℝ := (-q.2, -q.1)

theorem low_flip (q : Matrix m s ℝ × Matrix d s ℝ) (p : P) (b : R) :
    lowPay l B Q (fun b p => -c p b) (flip q) b p = -highPay l Q B c q p b := by
  unfold lowPay highPay flip
  simp only [Matrix.neg_mul, Matrix.mul_neg, nuc_neg]
  rw [dot_comm (Q p) (-_), dot_neg_left, dot_comm _ (Q p)]
  ring

theorem zero_flip (q : Matrix m s ℝ × Matrix d s ℝ) (p : P) (b : R) :
    zeroPay l B Q (fun b p => -c p b) (flip q) b p = -zeroPay l Q B c q p b := by
  unfold zeroPay flip
  simp only [Matrix.neg_mul]
  rw [dot_comm (Q p) (-_), dot_neg_left, dot_comm _ (Q p), dot_comm (B b) (-_), dot_neg_left, dot_comm _ (B b)]
  ring

theorem neg_law : MeasurePreserving (fun X : Matrix m s ℝ => -X) (gmat m s) (gmat m s) := by
  have e := map_rmul (m := m) (-1 : Matrix s s ℝ) (1 : Matrix s s ℝ) (by simp)
  simp only [Matrix.mul_neg, Matrix.mul_one] at e
  exact ⟨measurable_neg, by rw [e]; exact Measure.map_id⟩

theorem flip_law : MeasurePreserving (flip (m := m) (d := d) (s := s)) (two m d s) (two d m s) :=
  (neg_law.prod neg_law).comp Measure.measurePreserving_swap

end flip

end MNL
