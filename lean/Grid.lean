import Middle

/-! **All cells.** Finitely many cells of roots cover the choices of both players, and weak duality
on each pair of cells joins the two sides. -/

open MeasureTheory ProbabilityTheory Matrix Real Set Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {m d s t : Type} [Fintype m] [Fintype d] [Fintype s] [Fintype t] [DecidableEq s]

/-- Finitely many centers for the roots of all matrices of size at most `C`. -/
theorem centers (s : Type) [Fintype s] [DecidableEq s] (C : ℝ) {η : ℝ} (η0 : 0 < η) :
    ∃ T : Finset (Matrix s s ℝ), (∀ D ∈ T, sqn D ≤ C ^ 2) ∧ ∀ (m : Type) [Fintype m] (A : Matrix m s ℝ),
      sqn A ≤ C ^ 2 → ∃ D ∈ T, sqn (rt A - D) ≤ η ^ 2 := by
  classical
  have cK : IsCompact {D : Matrix s s ℝ | sqn D ≤ C ^ 2} :=
    compact_sqn (isClosed_le continuous_sqn continuous_const) fun _ h => h
  obtain ⟨T, h1, h2⟩ := cK.elim_nhds_subcover (fun D => {D' | sqn (D' - D) < η ^ 2}) fun D _ =>
    (isOpen_lt (continuous_sqn.comp (continuous_id.sub continuous_const)) continuous_const).mem_nhds (by
      change sqn (D - D) < _
      rw [sub_self, sqn_zero]
      positivity)
  refine ⟨T, h1, fun m _ A hA => ?_⟩
  obtain ⟨D, hD, h⟩ := mem_iUnion₂.1 (h2 (show rt A ∈ {D | sqn D ≤ C ^ 2} by change sqn _ ≤ _; rwa [sqn_rt]))
  exact ⟨D, hD, le_of_lt h⟩

section restrict
variable {P R : Type} [TopologicalSpace P] [CompactSpace P] [Nonempty P] [TopologicalSpace R]
    [CompactSpace R] [Nonempty R] {F : Matrix m s ℝ × Matrix d s ℝ → P → R → ℝ} {L : ℝ} (h : Pay F L)
include h

/-- Restricting the maximizing player lowers the value. -/
theorem Pay.drop (q : Matrix m s ℝ × Matrix d s ℝ) {A : Set P} (hA : IsCompact A) (nA : A.Nonempty)
    {E : Set R} (hE : IsCompact E) (nE : E.Nonempty) :
    vmin (fun (p : A) (b : E) => F q p b) ≤ vmin (fun (p : A) (b : R) => F q p b) := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have : Nonempty A := nA.to_subtype
  have : CompactSpace E := isCompact_iff_compactSpace.1 hE
  have : Nonempty E := nE.to_subtype
  refine le_ciInf fun p => (inf_le ((h.restrict A E).top q) p).trans (ciSup_le fun b => ?_)
  exact le_sup (h.row q p) b.1

/-- The minimizing player uses one of the cells. -/
theorem Pay.pick (q : Matrix m s ℝ × Matrix d s ℝ) : ∃ p : P, ∀ A : Set P, IsCompact A → p ∈ A →
    vmin (fun (p : A) (b : R) => F q p b) ≤ vmin (F q) := by
  obtain ⟨p, hp⟩ := inf_att (h.top q)
  refine ⟨p, fun A hA pA => ?_⟩
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have : Nonempty A := ⟨⟨p, pA⟩⟩
  have hc : Continuous fun p : A => ⨆ b, F q p b := (h.top q).comp continuous_subtype_val
  exact (inf_le hc ⟨p, pA⟩).trans hp.le

end restrict

/-- One side of the comparison: restricting the minimizing player to the best cell. -/
theorem cells_low {P R : Type} [TopologicalSpace P] [CompactSpace P] [Nonempty P] [TopologicalSpace R]
    [CompactSpace R] [Nonempty R] {F : Matrix m s ℝ × Matrix d s ℝ → P → R → ℝ} {L : ℝ} (L0 : 0 < L)
    (h : Pay F L) {ι κ : Type} [Fintype ι] [Nonempty ι] (A : ι → Set P) (E : κ → Set R)
    (cA : ∀ i, IsCompact (A i)) (nA : ∀ i, (A i).Nonempty) (cov : ∀ p, ∃ i, p ∈ A i)
    (cE : ∀ j, IsCompact (E j)) (nE : ∀ j, (E j).Nonempty) {a : ℝ}
    (ha : ∀ i, ∃ j, a ≤ ∫ q, vmin (fun (p : A i) (b : E j) => F q p b) ∂(two m d s)) :
    a - Fintype.card ι * (2 * L) ≤ ∫ q, vmin (F q) ∂(two m d s) := by
  have ci : ∀ i, CompactSpace (A i) := fun i => isCompact_iff_compactSpace.1 (cA i)
  have ni : ∀ i, Nonempty (A i) := fun i => (nA i).to_subtype
  have ce : ∀ i, CompactSpace (E i) := fun i => isCompact_iff_compactSpace.1 (cE i)
  have ne : ∀ i, Nonempty (E i) := fun i => (nE i).to_subtype
  have res (i : ι) : Pay (fun q (p : A i) (b : R) => F q p b) L :=
    { cont := h.cont.comp (f := fun x : (Matrix m s ℝ × Matrix d s ℝ) × A i × R => (x.1, x.2.1.1, x.2.2)) (by fun_prop)
      lip := fun q q' p b => h.lip q q' p b }
  refine Conc.min_mean (F := fun i q => vmin (fun (p : A i) (b : R) => F q p b))
    (fun i => (res i).vmin_conc L0) L0.le (fun i => ?_) (h.vmin_conc L0).int fun q => ?_
  · obtain ⟨j, hj⟩ := ha i
    exact hj.trans (integral_mono ((h.restrict (A i) (E j)).vmin_conc L0).int ((res i).vmin_conc L0).int
      fun q => h.drop q (cA i) (nA i) (cE j) (nE j))
  · obtain ⟨p, hp⟩ := h.pick q
    obtain ⟨i, hi⟩ := cov p
    exact ⟨i, hp (A i) (cA i) hi⟩

theorem vmax_high {P R : Type} (l : ℝ) (Q : P → Matrix d s ℝ) (B : R → Matrix m s ℝ) (c : P → R → ℝ)
    (q : Matrix m s ℝ × Matrix d s ℝ) :
    vmax (highPay l Q B c q) = -vmin (lowPay l B Q (fun b p => -c p b) (flip q)) := by
  have : lowPay l B Q (fun b p => -c p b) (flip q) = fun b p => -highPay l Q B c q p b := by
    funext b p; exact low_flip l Q B c q p b
  rw [this, vmin_neg, neg_neg]

theorem vmax_zero {P R : Type} (l : ℝ) (Q : P → Matrix d s ℝ) (B : R → Matrix m s ℝ) (c : P → R → ℝ)
    (q : Matrix m s ℝ × Matrix d s ℝ) :
    vmax (zeroPay l Q B c q) = -vmin (zeroPay l B Q (fun b p => -c p b) (flip q)) := by
  have : zeroPay l B Q (fun b p => -c p b) (flip q) = fun b p => -zeroPay l Q B c q p b := by
    funext b p; exact zero_flip l Q B c q p b
  rw [this, vmin_neg, neg_neg]

theorem mean_flip {g : Matrix d s ℝ × Matrix m s ℝ → ℝ} (hg : Measurable g) :
    ∫ q, g (flip q) ∂(two m d s) = ∫ q, g q ∂(two d m s) := by
  have mp := flip_law (m := m) (d := d) (s := s)
  have := integral_map (μ := two m d s) mp.measurable.aemeasurable (f := g) hg.aestronglyMeasurable
  rw [mp.map_eq] at this
  exact this.symm

/-- **The middle comparison.** The value with a rotation against the maximizing player is at least
the value with a rotation against the minimizing player. -/
theorem middle (s : Type) [Fintype s] [DecidableEq s] {C K ε : ℝ} (C0 : 0 < C) (K0 : 0 < K) (ε0 : 0 < ε) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ (m d : Type) [Fintype m] [Fintype d], Fintype.card s ≤ Fintype.card m →
      Fintype.card s ≤ Fintype.card d → 0 < Fintype.card m → 0 < Fintype.card d →
      ∀ l : ℝ, 0 < l → l ≤ l₀ → l * √(Fintype.card m) ≤ K → l * √(Fintype.card d) ≤ K →
      ∀ (P R : Type) [TopologicalSpace P] [CompactSpace P] [Nonempty P] [TopologicalSpace R]
        [CompactSpace R] [Nonempty R] (Q : P → Matrix d s ℝ) (B : R → Matrix m s ℝ) (c : P → R → ℝ),
        Duel P R Q B c C →
        ∫ q, vmax (highPay l Q B c q) ∂(two m d s) ≤ ∫ q, vmin (lowPay l Q B c q) ∂(two m d s) + ε := by
  classical
  obtain ⟨η, η0, l₁, l₁0, hcell⟩ := cell_low s C0 K0 (show 0 < ε / 4 by positivity)
  obtain ⟨T, hTs, hT⟩ := centers s C η0
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = C ^ 2 * (2 + √(Fintype.card s)) := ⟨_, rfl⟩
  have z0 : 0 < z := by rw [hz]; positivity
  refine ⟨min l₁ (ε / (4 * ((T.card + 1) * (2 * z)))), by positivity,
    fun m d _ _ hsm hsd m0 d0 l l0 hl hKm hKd P R _ _ _ _ _ _ Q B c h => ?_⟩
  have hl1 := hl.trans (min_le_left _ _)
  have hl2 := hl.trans (min_le_right _ _)
  have hs := h.swap
  have L0 := slope_pos s l0 C0
  have small : ((T.card : ℝ) + 1) * (2 * slope s l C) ≤ ε / 4 := by
    rw [le_div_iff₀ (by positivity)] at hl2
    unfold slope
    rw [← hz]
    linarith
  let A : Matrix s s ℝ → Set P := fun D => {p | sqn (rt (Q p) - D) ≤ η ^ 2}
  let E : Matrix s s ℝ → Set R := fun D => {b | sqn (rt (B b) - D) ≤ η ^ 2}
  have cA : ∀ D, IsCompact (A D) := fun D => (isClosed_le (continuous_sqn.comp
    ((continuous_rt.comp h.contQ).sub continuous_const)) continuous_const).isCompact
  have cE : ∀ D, IsCompact (E D) := fun D => (isClosed_le (continuous_sqn.comp
    ((continuous_rt.comp h.contB).sub continuous_const)) continuous_const).isCompact
  let ι := {D : T // (A D.1).Nonempty}
  let κ := {D : T // (E D.1).Nonempty}
  have covA : ∀ p, ∃ i : ι, p ∈ A i.1.1 := fun p => by
    obtain ⟨D, hD, hh⟩ := hT d (Q p) (h.sizeQ p)
    exact ⟨⟨⟨D, hD⟩, ⟨p, hh⟩⟩, hh⟩
  have covE : ∀ b, ∃ j : κ, b ∈ E j.1.1 := fun b => by
    obtain ⟨D, hD, hh⟩ := hT m (B b) (h.sizeB b)
    exact ⟨⟨⟨D, hD⟩, ⟨b, hh⟩⟩, hh⟩
  have nι : Nonempty ι := ⟨(covA (Classical.arbitrary P)).choose⟩
  have nκ : Nonempty κ := ⟨(covE (Classical.arbitrary R)).choose⟩
  have cι : (Fintype.card ι : ℝ) ≤ T.card := by
    have := Fintype.card_subtype_le fun D : T => (A D.1).Nonempty
    rw [Fintype.card_coe] at this
    exact_mod_cast this
  have cκ : (Fintype.card κ : ℝ) ≤ T.card := by
    have := Fintype.card_subtype_le fun D : T => (E D.1).Nonempty
    rw [Fintype.card_coe] at this
    exact_mod_cast this
  have ci : ∀ i, CompactSpace (A i) := fun i => isCompact_iff_compactSpace.1 (cA i)
  have ce : ∀ i, CompactSpace (E i) := fun i => isCompact_iff_compactSpace.1 (cE i)
  have ni : ∀ i : ι, Nonempty (A i.1.1) := fun i => i.2.to_subtype
  have ne : ∀ j : κ, Nonempty (E j.1.1) := fun j => j.2.to_subtype
  let pv : ι → κ → ℝ := fun i j => ∫ q, vmin (zeroPay l (fun p : A i.1.1 => Q p) (fun b : E j.1.1 => B b)
    (fun p b => c p b) q) ∂(two m d s)
  let qv : ι → κ → ℝ := fun i j => ∫ q, vmax (zeroPay l (fun p : A i.1.1 => Q p) (fun b : E j.1.1 => B b)
    (fun p b => c p b) q) ∂(two m d s)
  have weakly : ∀ i j, qv i j ≤ pv i j := fun i j => by
    have hh := (h.restrict (A i.1.1) (E j.1.1)).zero_pay C0 l0
    exact integral_mono (hh.vmax_conc L0).int (hh.vmin_conc L0).int fun q => weak (hh.slice q)
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => ⨆ j, pv i j
  obtain ⟨j₀, hj₀⟩ := Finite.exists_max fun j => ⨅ i, qv i j
  have cross : (⨅ i, qv i j₀) ≤ ⨆ j, pv i₀ j :=
    (ciInf_le (Finite.bddBelow_range _) i₀).trans ((weakly i₀ j₀).trans (le_ciSup (Finite.bddAbove_range (pv i₀)) j₀))
  have low : (⨆ j, pv i₀ j) - ε / 4 - ε / 4 ≤ ∫ q, vmin (lowPay l Q B c q) ∂(two m d s) := by
    have := cells_low L0 (h.low_pay C0 l0 hsm) (fun i : ι => A i.1.1) (fun j : κ => E j.1.1) (fun i => cA _)
      (fun i => i.2) covA (fun j => cE _) (fun j => j.2) (a := (⨆ j, pv i₀ j) - ε / 4) fun i => by
        obtain ⟨j, hj⟩ := Finite.exists_max (pv i)
        refine ⟨j, ?_⟩
        have h1 := hcell m d hsm d0 l l0 hl1 hKd (A i.1.1) (E j.1.1) _ _ _ (h.restrict (A i.1.1) (E j.1.1)) j.1.1
          (hTs _ j.1.2) fun b => b.2
        have h2 := (hi₀ i).trans (ciSup_le hj)
        have h3 : pv i j ≤ ∫ q, vmin (fun (p : A i.1.1) (b : E j.1.1) => lowPay l Q B c q p b) ∂(two m d s) + ε / 4 := h1
        linarith
    have h4 : (Fintype.card ι : ℝ) * (2 * slope s l C) ≤ (T.card + 1) * (2 * slope s l C) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have high : ∫ q, vmax (highPay l Q B c q) ∂(two m d s) ≤ (⨅ i, qv i j₀) + ε / 4 + ε / 4 := by
    have hlow := hs.low_pay C0 l0 hsd
    have e1 : ∫ q, vmax (highPay l Q B c q) ∂(two m d s) =
        -∫ q, vmin (lowPay l B Q (fun b p => -c p b) q) ∂(two d m s) := by
      simp only [vmax_high]
      rw [integral_neg, mean_flip hlow.vmin_cont.measurable]
    have := cells_low L0 hlow (fun j : κ => E j.1.1) (fun i : ι => A i.1.1) (fun j => cE _)
      (fun j => j.2) covE (fun i => cA _) (fun i => i.2) (a := -(⨅ i, qv i j₀) - ε / 4) fun j => by
        obtain ⟨i, hi⟩ := Finite.exists_min fun i => qv i j
        refine ⟨i, ?_⟩
        have hr := hs.restrict (E j.1.1) (A i.1.1)
        have h1 := hcell d m hsd m0 l l0 hl1 hKm (E j.1.1) (A i.1.1) _ _ _ hr i.1.1
          (hTs _ i.1.2) fun b => b.2
        have h2 : qv i j ≤ ⨅ i, qv i j₀ := (le_ciInf hi).trans (hj₀ j)
        have h3 : qv i j = -∫ q, vmin (zeroPay l (fun b : E j.1.1 => B b) (fun p : A i.1.1 => Q p)
            (fun b p => -c p b) q) ∂(two d m s) := by
          change ∫ q, vmax _ ∂_ = _
          simp only [vmax_zero]
          rw [integral_neg, mean_flip (hr.zero_pay C0 l0).vmin_cont.measurable]
        have h4 : ∫ q, vmin (zeroPay l (fun b : E j.1.1 => B b) (fun p : A i.1.1 => Q p)
            (fun b p => -c p b) q) ∂(two d m s) ≤
            ∫ q, vmin (fun (b : E j.1.1) (p : A i.1.1) => lowPay l B Q (fun b p => -c p b) q b p) ∂(two d m s) + ε / 4 := h1
        linarith
    have h4 : (Fintype.card κ : ℝ) * (2 * slope s l C) ≤ (T.card + 1) * (2 * slope s l C) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [e1]
    linarith
  linarith

end MNL
