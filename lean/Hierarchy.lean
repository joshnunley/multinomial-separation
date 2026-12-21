import Partitions

noncomputable section
namespace MNL.Threshold
variable {I : Type*} [Fintype I] (T : Threshold I)

theorem finest {d} (hd : 0 < d) (away : ∀ i j, i ≠ j → d ≠ T.tau i j) :
    ∃ p, T.price p < d ∧ (∀ i j, p.r i j ↔ i=j ∨ d < T.tau i j) ∧
      (∀ q, T.price q < d → p ≤ q) := by
  obtain ⟨p,h,a⟩ := T.collect hd Finset.univ
  have f (i j : I) (n : i ≠ j) (r : p.r i j) : d < T.tau i j := by
    rcases lt_or_gt_of_ne (away i j n) with g|g
    · exact g
    exact (a (i,j) (Finset.mem_univ _) n g r).elim
  refine ⟨p,h,?_,?_⟩
  · intro i j
    constructor
    · intro e
      exact or_iff_not_imp_left.mpr (fun n => f _ _ n e)
    rintro (rfl|lt)
    · exact p.refl _
    by_contra bad
    exact (lt.trans_le (T.le_split (p:=p) (i:=i) (j:=j) bad)).not_ge h.le
  intro q g i j e
  by_contra bad
  have n : i ≠ j := by rintro rfl; exact bad (q.refl _)
  exact ((f _ _ n e).trans_le (T.le_split (p:=q) (i:=i) (j:=j) bad)).not_ge g.le

theorem complete {d} (hd : 0 < d) :
    T.price ⊥ < d ↔ ∀ i j, i ≠ j → T.tau i j < d := by
  constructor
  · intro h i j n
    exact lt_of_le_of_lt (T.le_split (p:=⊥) (i:=i) (j:=j) n) h
  intro h
  obtain ⟨p,hp,g⟩ := T.collect hd Finset.univ
  have e : p = ⊥ := by
    apply le_bot_iff.mp
    intro i j r
    change i=j
    by_contra ne
    exact g (i,j) (Finset.mem_univ _) ne (h _ _ ne) r
  rwa [← e]

theorem half : T.price ⊥ ≤ 1/2 := by
  by_contra! g
  obtain ⟨d,h,b⟩ := exists_between g
  exact b.not_ge ((T.complete (d:=d) (by linarith)).mpr
    (fun _ _ n => lt_of_le_of_lt (T.tau_le n) h)).le

end MNL.Threshold
#print axioms MNL.Threshold.finest
#print axioms MNL.Threshold.complete
#print axioms MNL.Threshold.half
