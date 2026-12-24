import Nuclear

/-! **Games driven by Gaussian matrices.** Payoffs on two compact spaces that are Lipschitz in the
noise. Their lower and upper values are concentrated, and finitely many restrictions of a player
cost little. -/

open MeasureTheory ProbabilityTheory Matrix Real Set Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {m d s t : Type} [Fintype m] [Fintype d] [Fintype s] [Fintype t] [DecidableEq s]

/-- The least payoff that the minimizing player can secure. -/
def vmin {P R : Type} (F : P → R → ℝ) : ℝ := ⨅ p, ⨆ b, F p b

/-- The largest payoff that the maximizing player can secure. -/
def vmax {P R : Type} (F : P → R → ℝ) : ℝ := ⨆ b, ⨅ p, F p b

theorem sup_neg {ι : Type} (f : ι → ℝ) : ⨆ i, -f i = -⨅ i, f i := by
  have h := Real.sInf_neg (-range f)
  rw [neg_neg] at h
  have e : range (fun i => -f i) = -range f := by
    ext x
    simp only [mem_range, Set.mem_neg]
    exact exists_congr fun i => neg_eq_iff_eq_neg
  rw [iSup, iInf, e, h, neg_neg]

theorem inf_neg' {ι : Type} (f : ι → ℝ) : ⨅ i, -f i = -⨆ i, f i := by
  have h := sup_neg fun i => -f i
  simp only [neg_neg] at h
  rw [h, neg_neg]

theorem vmin_neg {P R : Type} (F : P → R → ℝ) : vmin (fun b p => -F p b) = -vmax F := by
  unfold vmin vmax
  simp only [sup_neg, inf_neg']

theorem weak {P R : Type} [TopologicalSpace P] [CompactSpace P] [Nonempty P] [TopologicalSpace R]
    [CompactSpace R] [Nonempty R] {F : P → R → ℝ} (hF : Continuous fun x : P × R => F x.1 x.2) :
    vmax F ≤ vmin F := by
  have c1 : ∀ p, Continuous fun b => F p b := fun p => hF.comp (Continuous.prodMk_right p)
  have c2 : ∀ b, Continuous fun p => F p b := fun b => hF.comp (Continuous.prodMk_left b)
  exact ciSup_le fun b => le_ciInf fun p => (inf_le (c2 b) p).trans (le_sup (c1 p) b)

/-- A payoff that is continuous and Lipschitz in the noise. -/
structure Pay {P R : Type} [TopologicalSpace P] [TopologicalSpace R]
    (F : Matrix m s ℝ × Matrix d s ℝ → P → R → ℝ) (L : ℝ) : Prop where
  cont : Continuous fun x : (Matrix m s ℝ × Matrix d s ℝ) × P × R => F x.1 x.2.1 x.2.2
  lip : ∀ q q' p b, |F q p b - F q' p b| ≤ L * √(sqn (q.1 - q'.1) + sqn (q.2 - q'.2))

namespace Pay
variable {P R : Type} [TopologicalSpace P] [CompactSpace P] [Nonempty P] [TopologicalSpace R]
    [CompactSpace R] [Nonempty R] {F : Matrix m s ℝ × Matrix d s ℝ → P → R → ℝ} {L : ℝ} (h : Pay F L)
include h

theorem slice (q : Matrix m s ℝ × Matrix d s ℝ) : Continuous fun x : P × R => F q x.1 x.2 :=
  h.cont.comp (Continuous.prodMk_right q)

theorem row (q : Matrix m s ℝ × Matrix d s ℝ) (p : P) : Continuous fun b => F q p b :=
  (h.slice q).comp (Continuous.prodMk_right p)

theorem top (q : Matrix m s ℝ × Matrix d s ℝ) : Continuous fun p => ⨆ b, F q p b :=
  sup_cont (h.slice q)

theorem vmin_cont : Continuous fun q => vmin (F q) := by
  refine inf_cont (φ := fun q p => ⨆ b, F q p b) ?_
  exact sup_cont (φ := fun (x : (Matrix m s ℝ × Matrix d s ℝ) × P) b => F x.1 x.2 b)
    (h.cont.comp (f := fun x : ((Matrix m s ℝ × Matrix d s ℝ) × P) × R => (x.1.1, x.1.2, x.2)) (by fun_prop))

theorem vmin_conc (L0 : 0 < L) : Conc (two m d s) (fun q => vmin (F q)) L :=
  conc_two L0 (fun q q' => inf_close (h.top q) (h.top q') fun p =>
    sup_close (h.row q p) (h.row q' p) fun b => h.lip q q' p b) h.vmin_cont.measurable

theorem swap : Pay (fun q b p => -F q p b) L where
  cont := (h.cont.comp (f := fun x : (Matrix m s ℝ × Matrix d s ℝ) × R × P => (x.1, x.2.2, x.2.1)) (by fun_prop)).neg
  lip q q' b p := by
    rw [neg_sub_neg, abs_sub_comm]
    exact h.lip q q' p b

theorem vmax_conc (L0 : 0 < L) : Conc (two m d s) (fun q => vmax (F q)) L := by
  have c := h.swap.vmin_conc L0
  simp only [vmin_neg] at c
  have m1 := c.mem.neg
  have e1 : (-fun q => -vmax (F q)) = fun q => vmax (F q) := by
    funext q; exact neg_neg _
  rw [e1] at m1
  refine conc_two L0 (fun q q' => ?_) ?_
  · have := inf_close (h.swap.top q) (h.swap.top q') fun b =>
      sup_close (h.swap.row q b) (h.swap.row q' b) fun p => h.swap.lip q q' b p
    have e : ∀ q, (⨅ b, ⨆ p, -F q p b) = -vmax (F q) := fun q => vmin_neg (F q)
    rwa [e, e, neg_sub_neg, abs_sub_comm] at this
  · have := h.swap.vmin_cont.measurable.neg
    simp only [vmin_neg] at this
    have e2 : (-fun q => -vmax (F q)) = fun q => vmax (F q) := e1
    rwa [e2] at this

/-- The game in which both players are restricted. -/
theorem restrict (A : Set P) (B : Set R) : Pay (fun q (p : A) (b : B) => F q p b) L where
  cont := h.cont.comp (f := fun x : (Matrix m s ℝ × Matrix d s ℝ) × A × B => (x.1, x.2.1.1, x.2.2.1)) (by fun_prop)
  lip q q' p b := h.lip q q' p b

end Pay

end MNL
