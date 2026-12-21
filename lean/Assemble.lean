import Refine
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
namespace MNL.Split
open MeasureTheory
open scoped RealInnerProductSpace
variable {Ω I E : Type*} [Fintype I] [Nonempty I] [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem integrated {μ : Measure Ω} {D : Ω → I → ℝ} {h e : Ω → ℝ} {m : ℝ}
    (cases : ∀ᵐ w ∂μ, ∀ i, 2-e w ≤ D w i ∨ m-h w-e w ≤ D w i)
    (hb : Integrable (fun w => charge (D w)^2) μ)
    (h1 : Integrable (fun w => (max (e w-1) 0)^2) μ)
    (h2 : Integrable (fun w => (max (1+h w+e w-m) 0)^2) μ) :
    (∫ w, charge (D w)^2 ∂μ) ≤
      (∫ w, (max (e w-1) 0)^2 ∂μ) + (∫ w, (max (1+h w+e w-m) 0)^2 ∂μ) := by
  rw [← integral_add h1 h2]
  apply integral_mono_ae hb (h1.add h2)
  filter_upwards [cases] with w a
  exact tails (D w) a

/-- All Hilbert quantities are for one arbitrary unit direction. The
small tail requirements do not depend on that direction. -/
theorem assemble {μ : Measure Ω} {D : Ω → I → ℝ} {h e : Ω → ℝ} {m s u d : ℝ}
    {n r n' r' z x : E}
    (cases : ∀ᵐ w ∂μ, ∀ i, 2-e w ≤ D w i ∨ m-h w-e w ≤ D w i)
    (hb : Integrable (fun w => charge (D w)^2) μ)
    (h1 : Integrable (fun w => (max (e w-1) 0)^2) μ)
    (h2 : Integrable (fun w => (max (1+h w+e w-m) 0)^2) μ)
    (b : Coupled d n r n' r') (hs : 0 < s) (hu : (1+s)*d ≤ u)
    (ind : ⟪m • n+n',z⟫=0)
    (small : ‖x‖^2 ≤ ∫ w, charge (D w)^2 ∂μ)
    (first : 2*(1+s)*(∫ w, (max (e w-1) 0)^2 ∂μ) ≤ s*u*‖z‖^2)
    (second : 2*(1+s)*(∫ w, (max (1+h w+e w-m) 0)^2 ∂μ) ≤ s*u*‖z‖^2) :
    (∀ w i, 1 ≤ D w i + charge (D w)) ∧ Budget u (m • n+n'+z) (m • r+r'+x) := by
  refine ⟨fun w => repaired (D w), refine_budget b m hs hu ind ?_⟩
  have a := small.trans (integrated cases hb h1 h2)
  linarith only [first,second,mul_le_mul_of_nonneg_left a (show 0 ≤ 1+s by linarith)]

end MNL.Split
#print axioms MNL.Split.integrated
#print axioms MNL.Split.assemble
