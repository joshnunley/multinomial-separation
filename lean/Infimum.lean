import Partial

noncomputable section
open Real Filter Topology
namespace MNL
variable {I R : Type*} [Fintype I] [Fintype R]

structure Groups (R I : Type*) where
  l : R → I
  s : R → Finset I
  member : ∀ i, l i ∈ s i
  feasible : Set (R → I → ℝ)

namespace Groups
variable (G : Groups R I)

def full (y : R → I → ℝ) := ∑ i, loss (y i) (G.l i)
def part (y : R → I → ℝ) := ∑ i, log (normal (y i) (G.l i) (G.s i))
def missed (y : R → I → ℝ) :=
  ∑ i, (1-normal (y i) (G.l i) (G.s i) / normal (y i) (G.l i) Finset.univ)

theorem error (y : R → I → ℝ) : G.missed y ≤ G.full y - G.part y :=
  across y G.l G.s G.member

theorem lower (y : R → I → ℝ) : G.part y ≤ G.full y := by
  have pos : 0 ≤ G.missed y := Finset.sum_nonneg (fun i _ => (group_gap _ _ (G.member i)).1)
  exact sub_nonneg.mp (pos.trans (G.error y))

theorem gap (y : R → I → ℝ) (split : ∃ i, G.s i ≠ Finset.univ) :
    G.part y < G.full y := by
  obtain ⟨i,hi⟩ := split
  apply Finset.sum_lt_sum
  · intro j _
    obtain ⟨a,b⟩ := group_gap (y j) _ (G.member j)
    exact sub_nonneg.mp (a.trans b)
  · exact ⟨i,Finset.mem_univ _,strict_group (y i) _ (G.member i) hi⟩

structure Witness (y w : R → I → ℝ) : Prop where
  optimal : ∀ z ∈ G.feasible, G.part y ≤ G.part z
  path : ∀ t : ℝ, y+t • w ∈ G.feasible
  tie : ∀ i j, j ∈ G.s i → w i j = w i (G.l i)
  beats : ∀ i j, j ∉ G.s i → w i j < w i (G.l i)

variable {G} {y w : R → I → ℝ} (h : G.Witness y w)
include h

theorem path_limit : Tendsto (fun t : ℝ => G.full (y+t • w)) atTop (𝓝 (G.part y)) := by
  classical
  exact tendsto_finsetSum Finset.univ
    (fun i _ => along (y i) (w i) _ (G.member i) (h.tie i) (h.beats i))

theorem exact_inf : IsGLB (G.full '' G.feasible) (G.part y) := by
  constructor
  · rintro _ ⟨z,hz,rfl⟩
    exact (h.optimal _ hz).trans (G.lower z)
  intro b hb
  exact ge_of_tendsto (path_limit h)
    (Eventually.of_forall (fun t => hb ⟨_,h.path t,rfl⟩))

theorem unattained (split : ∃ i, G.s i ≠ Finset.univ) :
    (IsGLB (G.full '' G.feasible) (G.part y)) ∧
    ∀ z ∈ G.feasible, G.part y < G.full z ∧ G.missed z ≤ G.full z - G.part y := by
  refine ⟨exact_inf h,?_⟩
  intro z hz
  exact ⟨lt_of_le_of_lt (h.optimal z hz) (G.gap z split),
    (G.error z).trans (sub_le_sub_left (h.optimal z hz) _)⟩

end Groups
end MNL
#print axioms MNL.Groups.error
#print axioms MNL.Groups.lower
#print axioms MNL.Groups.gap
#print axioms MNL.Groups.path_limit
#print axioms MNL.Groups.exact_inf
#print axioms MNL.Groups.unattained
