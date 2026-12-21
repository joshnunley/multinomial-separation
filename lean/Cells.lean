import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-! Cell order in the min-max comparison. Select a minimizing row and a
maximizing column from different global games. Restrict to their cells
before applying weak duality to the common payoff. -/
noncomputable section
namespace MNL.Cells
open MeasureTheory
variable {X Y I J Ω : Type*} [MeasurableSpace Ω]

def Upper (F : X → Y → ℝ) (s : Set X) (t : Set Y) (p : ℝ) :=
  (∃ x ∈ s, ∀ y ∈ t, F x y ≤ p) ∧ ∀ x ∈ s, ∃ y ∈ t, p ≤ F x y
def Lower (F : X → Y → ℝ) (s : Set X) (t : Set Y) (q : ℝ) :=
  (∃ y ∈ t, ∀ x ∈ s, q ≤ F x y) ∧ ∀ y ∈ t, ∃ x ∈ s, F x y ≤ q

theorem weak {F : X → Y → ℝ} {s : Set X} {t : Set Y} {p q : ℝ}
    (a : Upper F s t p) (b : Lower F s t q) : q ≤ p := by
  obtain ⟨x,hx,h⟩ := a.1
  obtain ⟨y,hy,g⟩ := b.1
  exact (g x hx).trans (h y hy)

theorem expected {μ : Measure Ω} {F : Ω → X → Y → ℝ}
    {s : Set X} {t : Set Y} {p q : Ω → ℝ}
    (hp : Integrable p μ) (hq : Integrable q μ)
    (h : ∀ᵐ w ∂μ, Upper (F w) s t (p w) ∧ Lower (F w) s t (q w)) :
    (∫ w, q w ∂μ) ≤ ∫ w, p w ∂μ := by
  apply integral_mono_ae hq hp
  filter_upwards [h] with w a
  exact weak a.1 a.2

theorem order {L R : X → Y → ℝ}
    {s : I → Set X} {t : J → Set Y} (hs : ∀ x, ∃ i, x ∈ s i)
    (ht : ∀ y, ∃ j, y ∈ t j) {p q : ℝ}
    (a : Upper L Set.univ Set.univ p) (b : Lower R Set.univ Set.univ q)
    {u v : I → J → ℝ} (hl : ∀ i j, Upper L (s i) (t j) (u i j))
    (hr : ∀ i j, Lower R (s i) (t j) (v i j)) :
    ∃ i j, u i j ≤ p ∧ q ≤ v i j := by
  obtain ⟨x,_,hx⟩ := a.1
  obtain ⟨y,_,hy⟩ := b.1
  obtain ⟨i,hi⟩ := hs x
  obtain ⟨j,hj⟩ := ht y
  obtain ⟨z,_,hz⟩ := (hl i j).2 _ hi
  obtain ⟨w,_,hw⟩ := (hr i j).2 _ hj
  exact ⟨i,j,hz.trans (hx z (Set.mem_univ _)),(hy w (Set.mem_univ _)).trans hw⟩

theorem sandwich {L R : X → Y → ℝ} {μ : Measure Ω}
    {s : I → Set X} {t : J → Set Y} (hs : ∀ x, ∃ i, x ∈ s i)
    (ht : ∀ y, ∃ j, y ∈ t j) {p q : ℝ}
    (a : Upper L Set.univ Set.univ p) (b : Lower R Set.univ Set.univ q)
    {u v : I → J → ℝ} (hl : ∀ i j, Upper L (s i) (t j) (u i j))
    (hr : ∀ i j, Lower R (s i) (t j) (v i j))
    {F : Ω → X → Y → ℝ} {P Q : I → J → Ω → ℝ} {e f : ℝ}
    (cell : ∀ i j, ∀ᵐ w ∂μ, Upper (F w) (s i) (t j) (P i j w) ∧
      Lower (F w) (s i) (t j) (Q i j w))
    (hp : ∀ i j, Integrable (P i j) μ) (hq : ∀ i j, Integrable (Q i j) μ)
    (errL : ∀ i j, (∫ w, P i j w ∂μ) ≤ u i j + e)
    (errR : ∀ i j, v i j ≤ (∫ w, Q i j w ∂μ) + f) :
    q ≤ p+e+f := by
  obtain ⟨i,j,h,g⟩ := order hs ht a b hl hr
  have hd := expected (hp i j) (hq i j) (cell i j)
  linarith [errL i j, errR i j]

end MNL.Cells

#print axioms MNL.Cells.weak
#print axioms MNL.Cells.expected
#print axioms MNL.Cells.order
#print axioms MNL.Cells.sandwich
