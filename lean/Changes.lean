import Halves

/-! **The finest separable partition changes at most `k - 1` times.** -/

open MeasureTheory Set
open scoped Topology

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

/-- A partition that is coarser with the same number of groups is the same partition. -/
theorem same_blocks {κ : Type} [Fintype κ] {π π' : Setoid κ} (h : π ≤ π') (c : Nat.card (Quotient π) = Nat.card (Quotient π')) : π = π' := by
  have s : Function.Surjective (Quotient.map' (s₁ := π) (s₂ := π') id fun _ _ hab => h hab) := fun q => by
    induction q using Quotient.inductionOn' with
    | h a => exact ⟨Quotient.mk'' a, rfl⟩
  have i := ((Nat.bijective_iff_surjective_and_card _).2 ⟨s, c⟩).1
  refine le_antisymm h fun a b hab => ?_
  exact Quotient.eq''.1 (i (show Quotient.map' (s₁ := π) (s₂ := π') id (fun _ _ hab => h hab) (Quotient.mk'' a) = Quotient.map' id (fun _ _ hab => h hab) (Quotient.mk'' b) from Quotient.sound' hab))

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ]

theorem finest_anti {δ δ' : ℝ} (h : δ ≤ δ') : finest ρ δ' ≤ finest ρ δ := sInf_le_sInf fun _ hπ => lt_of_lt_of_le hπ h

/-- **As the ratio grows the finest separable partition only gets finer**, and it takes at most `k` values, so that it changes at most `k - 1` times. -/
theorem finest_changes [Nonempty κ] : (range fun δ : ℝ => finest ρ δ).ncard ≤ Fintype.card κ := by
  have inj : InjOn (fun π : Setoid κ => Nat.card (Quotient π)) (range fun δ : ℝ => finest ρ δ) := by
    rintro _ ⟨δ, rfl⟩ _ ⟨δ', rfl⟩ e
    rcases le_total δ δ' with h | h
    · exact (same_blocks (finest_anti h) e.symm).symm
    · exact same_blocks (finest_anti h) e
  have sub : (fun π : Setoid κ => Nat.card (Quotient π)) '' (range fun δ : ℝ => finest ρ δ) ⊆ Finset.Icc 1 (Fintype.card κ) := by
    rintro _ ⟨π, -, rfl⟩
    have ne : Nonempty (Quotient π) := ⟨Quotient.mk'' (Classical.arbitrary κ)⟩
    refine Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨Nat.card_pos, ?_⟩)
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective _ (Quotient.mk''_surjective (s₁ := π))
  rw [← inj.ncard_image]
  refine (Set.ncard_le_ncard sub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset, Nat.card_Icc, Nat.add_sub_cancel]

end MNL
