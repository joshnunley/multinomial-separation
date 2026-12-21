import Softmax
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.Basic

noncomputable section
namespace MNL
open MeasureTheory Filter Topology
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

theorem weak_drop (y w : I → ℝ) {l : I} (h : ∀ i, w i ≤ w l) :
    loss (y+w) l ≤ loss y l := by
  apply Real.log_le_log (normal_pos _ _ (Finset.mem_univ _))
  apply Finset.sum_le_sum
  intro i _
  simp only [Pi.add_apply,Real.exp_le_exp]
  linarith [h i]

theorem population_drop {μ : Measure Ω} {l : Ω → I} (y w : Ω → I → ℝ)
    (h : ∀ᵐ z ∂μ, ∀ i, w z i ≤ w z (l z))
    (g : ∃ᶠ z in ae μ, ∃ i, w z i < w z (l z))
    (hi : Integrable (fun z => loss (y z) (l z)) μ)
    (hj : Integrable (fun z => loss (y z+w z) (l z)) μ) :
    (∫ z, loss (y z+w z) (l z) ∂μ) < ∫ z, loss (y z) (l z) ∂μ := by
  have e : (fun z => loss (y z+w z) (l z)) ≤ᵐ[μ] (fun z => loss (y z) (l z)) :=
    h.mono (fun z hz => weak_drop _ _ hz)
  apply lt_of_le_of_ne (integral_mono_ae hj hi e)
  intro a
  have eq := (integral_eq_zero_iff_of_nonneg_ae (e.mono (fun _ h => sub_nonneg.mpr h)) (hi.sub hj)).mp
    (by rw [integral_sub hi hj,← a,sub_self])
  apply g
  filter_upwards [eq,h] with z hz hw
  exact fun hg => (strict_drop hw hg).ne (sub_eq_zero.mp hz).symm

/-- On a good event for two fixed balls, a sufficiently accurate global
fit must be outside the smaller ball. -/
theorem escape {r b v w ε a c : ℝ} (gap : 3*ε < v-w)
    (small : v-ε ≤ a) (large : c ≤ w+ε)
    (bound : b ≤ r → a ≤ c+ε) : r < b := by
  by_contra! e
  linarith [bound e]

end MNL
#print axioms MNL.weak_drop
#print axioms MNL.population_drop
#print axioms MNL.escape
