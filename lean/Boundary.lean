import Escape
import Marginal

noncomputable section
namespace MNL
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {Λ I : Type*} [MeasurableSpace Λ] [Fintype I] {ρ : Measure Λ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {d : ℝ} {n r t : E} {l : Λ → I} {w : Λ → I → ℝ}

/-- Work with the vector of centered scores, identified with its L² class.
The supplied zero test merely expresses equality in the quotient. -/
theorem improving (hd : d < 1) (b : Budget d n r) (orth : ⟪n,t⟫ = 0)
    (nz : 0 < ‖n‖^2+‖t‖^2)
    (realized : (∀ᵐ z ∂ρ, ∀ i, w z i = 0) → n+t+r=0)
    (center : ∀ᵐ z ∂ρ, ∑ i, w z i = 0)
    (weak : ∀ᵐ z ∂ρ, ∀ i, w z i ≤ w z (l z)) :
    ∃ᶠ z in ae ρ, ∃ i, w z i < w z (l z) := by
  intro h
  apply no_flat hd b t orth nz
  apply realized
  filter_upwards [center,weak,h] with z hc hw hg
  have e (i : I) : w z i = w z (l z) :=
    le_antisymm (hw i) (le_of_not_gt (fun g => hg ⟨i,g⟩))
  have : Nonempty I := ⟨l z⟩
  have c : (Fintype.card I : ℝ) * w z (l z) = 0 := by
    simpa only [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using hc
  exact fun i => (e _).trans ((mul_eq_zero.mp c).resolve_left (by exact_mod_cast Fintype.card_ne_zero (α:=I)))

theorem boundary {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (y : Λ → I → ℝ)
    (hd : d < 1) (b : Budget d n r) (orth : ⟪n,t⟫ = 0)
    (nz : 0 < ‖n‖^2+‖t‖^2)
    (realized : (∀ᵐ z ∂ρ, ∀ i, w z i = 0) → n+t+r=0)
    (center : ∀ᵐ z ∂ρ, ∑ i, w z i = 0)
    (weak : ∀ᵐ z ∂ρ, ∀ i, w z i ≤ w z (l z))
    (hi : Integrable (fun z => loss (y z) (l z)) ρ)
    (hj : Integrable (fun z => loss (y z+w z) (l z)) ρ)
    {a c lossErr size : ℕ → Ω → ℝ} {rad : ℝ}
    (small : Below μ a (∫ z, loss (y z) (l z) ∂ρ))
    (large : Above μ c (∫ z, loss (y z+w z) (l z) ∂ρ))
    (err : Above μ lossErr 0)
    (comp : ∀ k ω, size k ω ≤ rad → a k ω ≤ c k ω + lossErr k ω) :
    Tendsto (fun k => μ {ω | size k ω ≤ rad}) atTop (𝓝 0) :=
  divergence y w weak (improving hd b orth nz realized center weak) hi hj small large err comp

end MNL
#print axioms MNL.improving
#print axioms MNL.boundary
