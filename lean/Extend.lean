import Pair
import Absorb

/-! **Lemma 8, extending a conditional split.** -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ G : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ] [Fintype G] [DecidableEq G] [Nonempty G]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {f : G → κ}

/-- The scores of a conditional split of the group `f`: they vanish outside the group, and within it they are glued by `θ`. -/
def local' (f : G → κ) (θ : Setoid G) (m : ℝ) (l : κ) : Set (κ → ℝ) :=
  {y | (∀ j, j ∉ range f → y j = 0) ∧ (l ∈ range f → (fun i => y (f i)) ∈ glue θ m (Function.invFun f l))}

theorem local_closed (θ : Setoid G) (m : ℝ) (l : κ) : IsClosed (local' f θ m l) := by
  have e : local' f θ m l = (⋂ j, {y | j ∉ range f → y j = 0}) ∩ {y | l ∈ range f → (fun i => y (f i)) ∈ glue θ m (Function.invFun f l)} := by
    ext y; simp only [local', mem_ofPred_eq, mem_iInter, mem_inter_iff]
  rw [e]
  refine (isClosed_iInter fun j => ?_).inter ?_
  · by_cases h : j ∈ range f
    · simp only [h, not_true_eq_false, IsEmpty.forall_iff]; exact isClosed_univ
    · simp only [h, not_false_eq_true, forall_const]; exact isClosed_eq (continuous_apply j) continuous_const
  · by_cases h : l ∈ range f
    · simp only [h, forall_const]; exact (glue_closed θ m _).preimage (continuous_pi fun i => continuous_apply (f i))
    · simp only [h, IsEmpty.forall_iff]; exact isClosed_univ

theorem local_convex (θ : Setoid G) (m : ℝ) (l : κ) : Convex ℝ (local' f θ m l) := by
  intro y hy z hz a b a0 b0 hab
  refine ⟨fun j hj => ?_, fun hl => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, hy.1 j hj, hz.1 j hj, smul_zero, add_zero]
  · exact glue_convex θ m _ (hy.2 hl) (hz.2 hl) a0 b0 hab

/-- **A conditional witness is a witness on all rows** with zero scores outside the group. -/
theorem Parted.spread (hρ : Model ρ o) (hf : Function.Injective f) {θ : Setoid G} [IsProbabilityMeasure (part ρ f)] (h : Parted (part ρ f) (δ / mass ρ f) θ) {m : ℝ} (m0 : 0 ≤ m) :
    ∃ A L, Meets ρ δ (local' f θ m) A L := by
  have hp := hρ.mass_pos f
  obtain ⟨A, L, h⟩ := h
  have h := h.scale m0
  rw [mul_one] at h
  obtain ⟨r, h1, h2⟩ := h
  obtain ⟨R, a1, a2, a3⟩ := h1.extend hp
  rw [mul_div_cancel₀ _ hp.ne'] at a1
  obtain ⟨E, hE⟩ : ∃ E : Matrix κ G ℝ, E = (reads f)ᵀ := ⟨_, rfl⟩
  have Ein : ∀ (y : G → ℝ) i, (E *ᵥ y) (f i) = y i := fun y i => by
    rw [hE]
    simp only [mulVec, dotProduct, transpose_apply, reads, of_apply, hf.eq_iff]
    simp
  have Eout : ∀ (y : G → ℝ) j, j ∉ range f → (E *ᵥ y) j = 0 := fun y j hj => by
    rw [hE]
    simp only [mulVec, dotProduct, transpose_apply, reads, of_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [if_neg fun hc => hj ⟨i, hc⟩, zero_mul]
  refine ⟨_, _, (a1.push E).meets (L := (m • L) * Eᵀ) (local_closed θ m) (local_convex θ m) ?_⟩
  have mset : MeasurableSet {x : ((G → ℝ) × Row η G) × (G → ℝ) | root (m ^ 2 • A) *ᵥ x.1.1 + (m • L)ᵀ *ᵥ x.1.2.1 + x.2 ∈ glue θ m x.1.2.2} := by
    have c : Continuous fun x : ((G → ℝ) × Row η G) × (G → ℝ) => (x.1.2, root (m ^ 2 • A) *ᵥ x.1.1 + (m • L)ᵀ *ᵥ x.1.2.1 + x.2) :=
      (continuous_snd.comp continuous_fst).prodMk (((continuous_const.matrix_mulVec (continuous_fst.comp continuous_fst)).add
        (continuous_const.matrix_mulVec (continuous_fst.comp (continuous_snd.comp continuous_fst)))).add continuous_snd)
    exact ((joint_closed (glue_closed θ m)).preimage c).measurableSet
  filter_upwards [a3 (fun x => root (m ^ 2 • A) *ᵥ x.1.1 + (m • L)ᵀ *ᵥ x.1.2.1 + x.2 ∈ glue θ m x.1.2.2) mset h2] with ω hω
  obtain ⟨y, hy⟩ : ∃ y, y = root (m ^ 2 • A) *ᵥ ω.1 + (m • L)ᵀ *ᵥ ω.2.1 + R ω := ⟨_, rfl⟩
  have e : E *ᵥ (root (m ^ 2 • A) *ᵥ ω.1) + ((m • L) * Eᵀ)ᵀ *ᵥ ω.2.1 + E *ᵥ R ω = E *ᵥ y := by
    rw [transpose_mul, transpose_transpose, ← mulVec_mulVec, ← mulVec_add, ← mulVec_add, ← hy]
  rw [e]
  refine ⟨fun j hj => Eout y j hj, fun hl => ?_⟩
  simp only [Ein]
  have := hω hl
  rw [hy]
  exact this

/-- The partition `π` refined by the partition `θ` of its group `f`. -/
def refined (π : Setoid κ) (f : G → κ) (θ : Setoid G) : Setoid κ := by
  classical
  exact π ⊓ Setoid.ker fun j => if j ∈ range f then some (cls θ (Function.invFun f j)) else none

theorem refined_iff {π : Setoid κ} {θ : Setoid G} {i j : κ} : refined π f θ i j ↔ π i j ∧ ((i ∈ range f ↔ j ∈ range f) ∧ (i ∈ range f → θ (Function.invFun f i) (Function.invFun f j))) := by
  classical
  have e : refined π f θ i j ↔ π i j ∧ (if i ∈ range f then some (cls θ (Function.invFun f i)) else none) = (if j ∈ range f then some (cls θ (Function.invFun f j)) else none) := Iff.rfl
  rw [e]
  refine and_congr_right fun _ => ?_
  by_cases hi : i ∈ range f <;> by_cases hj : j ∈ range f <;> simp [hi, hj, cls_eq]

/-- **Lemma 8.** Let `f` list a group of `π`, and let `π` have threshold at most `δ`. If the conditional problem on
the group splits by `θ` with threshold at most `δ / p`, where `p` is the probability of the group, then the refined
partition has threshold at most `δ`. -/
theorem refine_split (hρ : Model ρ o) (d0 : 0 ≤ δ) (hf : Function.Injective f) {π : Setoid κ} (grp : ∀ i j, i ∈ range f → (π i j ↔ j ∈ range f)) {θ : Setoid G}
    [IsProbabilityMeasure (part ρ f)] (h1 : splitThr ρ π ≤ δ) (h2 : splitThr (part ρ f) θ ≤ δ / mass ρ f) : splitThr ρ (refined π f θ) ≤ δ := by
  have hp := hρ.mass_pos f
  refine splitThr_le (fun μ hμ => ?_) d0
  obtain ⟨l, l1, l2⟩ := exists_between hμ
  have l0 : 0 < l := d0.trans_lt l1
  obtain ⟨A₁, L₁, r₁, g₁, k₁⟩ := (splits_above l0).2 (h1.trans_lt l1)
  have h3 : Parted (part ρ f) (l / mass ρ f) θ := (splits_above (div_pos l0 hp)).2 (h2.trans_lt (div_lt_div_of_pos_right l1 hp))
  obtain ⟨A₂, L₂, r₂, g₂, k₂⟩ := h3.spread hρ hf (m := 2) zero_le_two
  obtain ⟨C, z, mz, -, -, fit⟩ := couple l0 g₁ g₂
  obtain ⟨π', hπ'⟩ : ∃ π', π' = refined π f θ := ⟨_, rfl⟩
  rw [← hπ']
  obtain ⟨a, h, a0, -, h0, abs⟩ := absorb (merge (cls π') ρ) (ε := 1) (e := 1) l0.le l2 one_pos one_pos
  let Y₁ : Twin κ κ (Row η κ) → κ → ℝ := fun ω => out A₁ L₁ r₁ (ω.1.1, ω.2)
  let Y₂ : Twin κ κ (Row η κ) → κ → ℝ := fun ω => out A₂ L₂ r₂ (z ω, ω.2)
  have mp1 : MeasurePreserving (fun ω : Twin κ κ (Row η κ) => (ω.1.1, ω.2)) (twin κ κ ρ) (base κ ρ) := fst_law
  have mY₂ : Measurable Y₂ := (out_meas g₂).comp mz.measurable
  have tY₂ : MemLp Y₂ 2 (twin κ κ ρ) := (Fits.two hρ.two g₂.2 (fun _ => rfl) L₂).2.comp_measurePreserving mz
  obtain ⟨n, H, mH, H0, H2, Hs, Hn⟩ := high_level mY₂ tY₂ (e := 2) two_pos h0
  have F := fit κ ((n : ℝ) • 1) 1
  obtain ⟨s, hs⟩ := (cls_onto (π := π')).hasRightInverse
  obtain ⟨F', val⟩ := F.gather (L := (n : ℝ) • L₁ + L₂) (cls π') s
  have res := abs _ _ _ _ _ H _ ((((n : ℝ) • L₁ + L₂)) * (reads s)ᵀ) (even (Block π') 1) F' mH H0 H2 Hs ?_
  · have := res.lift
    rw [cls_ker] at this
    exact ⟨_, _, this⟩
  filter_upwards [mp1.quasiMeasurePreserving.ae k₁, mz.quasiMeasurePreserving.ae k₂] with ω b1 b2 j hj
  have hj : j ≠ cls π' ω.2.2 := hj
  have b1 : Y₁ ω ∈ glue π 1 ω.2.2 := b1
  have b2 : Y₂ ω ∈ local' f θ 2 ω.2.2 := b2
  have hn := Hn ω
  have S : ∀ k, (((n : ℝ) • (1 : Matrix κ κ ℝ)) *ᵥ (root A₁ *ᵥ ω.1.1) + (1 : Matrix κ κ ℝ) *ᵥ (root A₂ *ᵥ z ω) + ((n : ℝ) • L₁ + L₂)ᵀ *ᵥ ω.2.1 +
      (((n : ℝ) • (1 : Matrix κ κ ℝ)) *ᵥ r₁ (seen A₁ (ω.1.1, ω.2)) + (1 : Matrix κ κ ℝ) *ᵥ r₂ (seen A₂ (z ω, ω.2)))) k = n * Y₁ ω k + Y₂ ω k := fun k => by
    simp only [smul_mulVec, one_mulVec, transpose_add, transpose_smul, add_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Y₁, Y₂, out]
    ring
  rw [val ω, val ω, S, S]
  -- the representative of the true group has the same scores
  have rel : π' (s (cls π' ω.2.2)) ω.2.2 := cls_eq.1 (hs _)
  have nrel : ¬π' (s j) ω.2.2 := fun hc => hj (by rw [← hs j]; exact cls_eq.2 hc)
  obtain ⟨t, ht⟩ : ∃ t, t = s (cls π' ω.2.2) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = s j := ⟨_, rfl⟩
  have e1 : s (rename (cls π') ω.2).2 = t := ht.symm
  rw [e1, ← hk]
  rw [← ht] at rel
  rw [← hk] at nrel
  rw [hπ', refined_iff] at rel nrel
  have t1 : Y₁ ω t = Y₁ ω ω.2.2 := (b1 t).1 rel.1
  have t2 : Y₂ ω t = Y₂ ω ω.2.2 := by
    by_cases hi : t ∈ range f
    · obtain ⟨t', ht'⟩ := hi
      obtain ⟨l', hl'⟩ := rel.2.1.1 ⟨t', ht'⟩
      have q := rel.2.2 ⟨t', ht'⟩
      have q2 := (b2.2 ⟨l', hl'⟩ t').1 (by rw [← ht', Function.leftInverse_invFun hf] at q; exact q)
      have e3 : f (Function.invFun f ω.2.2) = ω.2.2 := by rw [← hl', Function.leftInverse_invFun hf]
      simp only [e3, ht'] at q2
      exact q2
    · rw [b2.1 t hi, b2.1 _ fun hc => hi (rel.2.1.2 hc)]
  rw [t1, t2]
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have gap2 : -(2 * nm (Y₂ ω)) ≤ Y₂ ω ω.2.2 - Y₂ ω k := by
    have c1 : ∀ i, |Y₂ ω i| ≤ nm (Y₂ ω) := fun i => by
      refine Real.abs_le_sqrt ?_
      have := Finset.single_le_sum (fun i _ => mul_self_nonneg (Y₂ ω i)) (Finset.mem_univ i)
      rw [pow_two]; exact this
    have := abs_le.1 (c1 ω.2.2); have := abs_le.1 (c1 k)
    linarith
  change (1 : ℝ) + 1 ≤ _
  by_cases hk1 : π k ω.2.2
  · have y1 : Y₁ ω k = Y₁ ω ω.2.2 := (b1 k).1 hk1
    -- the same coarse group: the split is inside the group
    have hin : ω.2.2 ∈ range f ∧ k ∈ range f := by
      by_cases hl : ω.2.2 ∈ range f
      · exact ⟨hl, (grp _ _ hl).1 (π.symm hk1)⟩
      · have hk2 : k ∉ range f := fun hc => hl ((grp _ _ hc).1 hk1)
        exact absurd ⟨hk1, ⟨fun hc => absurd hc hk2, fun hc => absurd hc hl⟩, fun hc => absurd hc hk2⟩ nrel
    obtain ⟨hl, k', hk'⟩ := hin
    have q := (b2.2 hl k').2 fun hc => nrel ⟨hk1, ⟨fun _ => hl, fun _ => ⟨k', hk'⟩⟩, fun _ => by rw [← hk', Function.leftInverse_invFun hf]; exact hc⟩
    obtain ⟨l', hl'⟩ := hl
    have e3 : f (Function.invFun f ω.2.2) = ω.2.2 := by rw [← hl', Function.leftInverse_invFun hf]
    simp only [e3, hk'] at q
    rw [y1]
    linarith [H0 ω]
  · have y1 := (b1 k).2 hk1
    have := mul_le_mul_of_nonneg_left y1 n0
    linarith

end MNL
