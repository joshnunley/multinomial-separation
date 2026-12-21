import Break
import Mathlib.Topology.Instances.ENNReal.Lemmas

noncomputable section
open MeasureTheory Filter Topology
namespace MNL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def Below (μ : Measure Ω) (a : ℕ → Ω → ℝ) (v : ℝ) :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | a n ω < v-ε}) atTop (𝓝 0)

def Above (μ : Measure Ω) (a : ℕ → Ω → ℝ) (v : ℝ) :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | v+ε < a n ω}) atTop (𝓝 0)

theorem leave_ball {a c lossErr size : ℕ → Ω → ℝ} {v w r : ℝ}
    (gap : w < v) (small : Below μ a v) (large : Above μ c w) (err : Above μ lossErr 0)
    (comp : ∀ n ω, size n ω ≤ r → a n ω ≤ c n ω + lossErr n ω) :
    Tendsto (fun n => μ {ω | size n ω ≤ r}) atTop (𝓝 0) := by
  let ε := (v-w)/4
  have pos : 0 < ε := by unfold ε; linarith
  have h := ((small ε pos).add (large ε pos)).add (err ε pos)
  simp only [zero_add] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
  intro n
  have sub : {ω | size n ω ≤ r} ⊆
      ({ω | a n ω < v-ε} ∪ {ω | w+ε < c n ω}) ∪ {ω | ε < lossErr n ω} := by
    intro ω hω
    by_contra e
    simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_lt] at e
    exact (escape (by unfold ε; linarith : 3*ε < v-w) e.1.1 e.1.2
      (fun g => (comp n ω g).trans (add_le_add le_rfl e.2))).not_ge hω
  exact (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add
    (measure_union_le _ _) le_rfl))

/-- Y is an optimum on a fixed ball. W is a jointly coupled weak
separator. The large ball needs only the upper comparison at Y+W. -/
theorem divergence {Λ I : Type*} [MeasurableSpace Λ] [Fintype I]
    {ρ : Measure Λ} {l : Λ → I} (y w : Λ → I → ℝ)
    (h : ∀ᵐ z ∂ρ, ∀ i, w z i ≤ w z (l z))
    (g : ∃ᶠ z in ae ρ, ∃ i, w z i < w z (l z))
    (hi : Integrable (fun z => loss (y z) (l z)) ρ)
    (hj : Integrable (fun z => loss (y z+w z) (l z)) ρ)
    {a c lossErr size : ℕ → Ω → ℝ} {r : ℝ}
    (small : Below μ a (∫ z, loss (y z) (l z) ∂ρ))
    (large : Above μ c (∫ z, loss (y z+w z) (l z) ∂ρ))
    (err : Above μ lossErr 0)
    (comp : ∀ n ω, size n ω ≤ r → a n ω ≤ c n ω + lossErr n ω) :
    Tendsto (fun n => μ {ω | size n ω ≤ r}) atTop (𝓝 0) :=
  leave_ball (population_drop y w h g hi hj) small large err comp

end MNL
#print axioms MNL.divergence
#print axioms MNL.leave_ball
