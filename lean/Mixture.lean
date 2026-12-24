import Grouped
import Classes

/-! **The limit of the fitted probabilities.** Off the pair thresholds the least average loss and the fitted probabilities
of all labels converge to mixtures over the groups of the finest partition. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {n d : ℕ} {π : Setoid κ}

open Classical in
/-- The probability outside the group of the label `l`. -/
def leak (π : Setoid κ) (l : κ) (y : κ → ℝ) : ℝ := ∑ j with ¬π j l, soft y j

/-- Probabilities within one group, extended by zero. -/
def plus (π : Setoid κ) (g : Block π) (v : Mem π g → ℝ) (j : κ) : ℝ := if h : cls π j = g then v ⟨j, h⟩ else 0

theorem plus_cont (g : Block π) : Continuous (plus π g) := by
  refine continuous_pi fun j => ?_
  unfold plus
  by_cases h : cls π j = g
  · simp only [dif_pos h]; exact continuous_apply _
  · simp only [dif_neg h]; exact continuous_const

theorem soft_cont {G : Type} [Fintype G] [DecidableEq G] : Continuous (soft : (G → ℝ) → G → ℝ) := by
  refine continuous_pi fun i => ?_
  unfold soft
  exact (Real.continuous_exp.comp (continuous_apply i)).div (continuous_finsetSum _ fun j _ => Real.continuous_exp.comp (continuous_apply j)) fun y => (exp_sum_pos y i).ne'

theorem soft_cent {G : Type} [Fintype G] [DecidableEq G] (y : G → ℝ) : soft (cent G *ᵥ y) = soft y := by
  have e : ∀ i, y i = (cent G *ᵥ y) i + (∑ i, y i) * (Fintype.card G : ℝ)⁻¹ := fun i => by
    unfold cent
    rw [sub_mulVec, one_mulVec]
    change y i = (y i - ∑ j, (Fintype.card G : ℝ)⁻¹ * y j) + _
    rw [← Finset.mul_sum]; ring
  funext i
  unfold soft
  have : ∀ i, Real.exp (y i) = Real.exp ((cent G *ᵥ y) i) * Real.exp ((∑ i, y i) * (Fintype.card G : ℝ)⁻¹) := fun i => by rw [← Real.exp_add, ← e]
  simp only [this]
  rw [← Finset.sum_mul, mul_div_mul_right _ _ (Real.exp_pos _).ne']

theorem leak_nonneg (l : κ) (y : κ → ℝ) : 0 ≤ leak π l y := Finset.sum_nonneg fun i _ => (soft_pos y i).le

/-- **The distance of the full probabilities from the extended probabilities within the group** is twice the probability outside. -/
theorem leak_dist (l : κ) (y : κ → ℝ) : ∑ j, |soft y j - plus π (cls π l) (soft fun i : Mem π (cls π l) => y i.1) j| = 2 * leak π l y := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset κ, S = Finset.univ.filter fun j => π j l := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ∑ j ∈ S, soft y j := ⟨_, rfl⟩
  have lS : l ∈ S := by rw [hS]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, π.refl l⟩
  have q0 : 0 < q := by rw [hq]; exact Finset.sum_pos (fun i _ => soft_pos y i) ⟨l, lS⟩
  have tot : q + leak π l y = 1 := by
    unfold leak
    rw [hq, hS, ← soft_sum y l]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => π j l) (soft y)
  have q1 : q ≤ 1 := by have := leak_nonneg (π := π) l y; linarith
  have E0 := exp_sum_pos y l
  have inS : ∀ j ∈ S, plus π (cls π l) (soft fun i : Mem π (cls π l) => y i.1) j = soft y j / q := fun j hj => by
    have hj' : cls π j = cls π l := by rw [hS] at hj; exact cls_eq.2 (Finset.mem_filter.1 hj).2
    unfold plus
    rw [dif_pos hj']
    unfold soft at hq ⊢
    have : ∑ i : Mem π (cls π l), Real.exp (y i.1) = ∑ i ∈ S, Real.exp (y i) := by
      refine (Finset.sum_subtype S (fun i => ?_) fun i => Real.exp (y i)).symm
      rw [hS, Finset.mem_filter, cls_eq]; simp
    rw [this, hq, ← Finset.sum_div]
    field_simp
  have outS : ∀ j ∈ Finset.univ.filter (fun j => ¬π j l), plus π (cls π l) (soft fun i : Mem π (cls π l) => y i.1) j = 0 := fun j hj => by
    unfold plus
    rw [dif_neg fun h => (Finset.mem_filter.1 hj).2 (cls_eq.1 h)]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => π j l), ← hS]
  have a1 : ∑ j ∈ S, |soft y j - plus π (cls π l) (soft fun i : Mem π (cls π l) => y i.1) j| = leak π l y := by
    have : ∀ j ∈ S, |soft y j - plus π (cls π l) (soft fun i : Mem π (cls π l) => y i.1) j| = soft y j * (1 / q - 1) := fun j hj => by
      rw [inS j hj, abs_sub_comm, abs_of_nonneg]
      · ring
      · rw [sub_nonneg, le_div_iff₀ q0]
        exact (mul_le_mul_of_nonneg_left q1 (soft_pos y j).le).trans (le_of_eq (mul_one _))
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, ← hq]
    field_simp
    linarith
  have a2 : ∑ j with ¬π j l, |soft y j - plus π (cls π l) (soft fun i : Mem π (cls π l) => y i.1) j| = leak π l y := by
    unfold leak
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [outS j hj, sub_zero, abs_of_pos (soft_pos y j)]
  rw [a1, a2]; ring

theorem missed_leak (l : κ) (y : κ → ℝ) {S : Finset κ} (hS : ∀ j, j ∈ S ↔ π j l) : 1 - normal y l S / normal y l Finset.univ = leak π l y := by
  classical
  have e : ∀ T : Finset κ, normal y l T = (∑ i ∈ T, Real.exp (y i)) * Real.exp (-y l) := fun T => by
    unfold normal
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [← Real.exp_add, sub_eq_add_neg]
  have eS : S = Finset.univ.filter fun j => π j l := by ext j; simp [hS]
  have tot := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => π j l) (soft y)
  rw [soft_sum y l, ← eS] at tot
  have : normal y l S / normal y l Finset.univ = ∑ i ∈ S, soft y i := by
    rw [e, e, mul_div_mul_right _ _ (Real.exp_pos _).ne', Finset.sum_div]
    rfl
  rw [this]
  unfold leak
  linarith

/-- **The excess of a fit over the infimum** bounds the probability outside the groups and the excess of each group. -/
theorem Split.excess (hn : 0 < n) {x : Sample η κ n d} (S : Split π x) : minLoss x = ∑ g, bottom (only (into π g) nll) x ∧
    ∀ Q L, (n : ℝ)⁻¹ * ∑ i, leak π (x.1 i).2 (scores x Q L i) ≤ avgLoss x Q L - minLoss x ∧
      ∀ g, bill (only (into π g) nll) x.1 (predictor x (cols π g Q) (cols π g L)) ≤ bottom (only (into π g) nll) x + (avgLoss x Q L - minLoss x) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  choose c hc using fun g => (S.estimates g).exists
  have hb : ∀ g, bottom (only (into π g) nll) x = (n : ℝ)⁻¹ * groupLoss (into π g) x (c g).1 (c g).2 := fun g => by
    refine IsLeast.csInf_eq ⟨⟨(c g), only_bill _ _ _ _⟩, ?_⟩
    rintro _ ⟨q, rfl⟩
    simp only [only_bill]
    exact mul_le_mul_of_nonneg_left ((hc g).2 _ _) (inv_nonneg.2 n0.le)
  have hm : minLoss x = ∑ g, bottom (only (into π g) nll) x := by
    simp only [hb]
    rw [← Finset.mul_sum]
    obtain ⟨g1, g2⟩ := (S.infimum c hc).1
    refine IsGLB.csInf_eq ⟨?_, fun b hb => ?_⟩ (range_nonempty _)
    · rintro _ ⟨q, rfl⟩
      exact mul_le_mul_of_nonneg_left (g1 ⟨q, rfl⟩) (inv_nonneg.2 n0.le)
    · have : (n : ℝ) * b ≤ _ := g2 (by
        rintro _ ⟨q, rfl⟩
        have := hb ⟨q, rfl⟩
        change b ≤ (n : ℝ)⁻¹ * fullLoss x q.1 q.2 at this
        rwa [le_inv_mul_iff₀ n0] at this)
      rwa [le_inv_mul_iff₀ n0]
  refine ⟨hm, fun Q L => ?_⟩
  have er := (table π x).error (scores x Q L)
  rw [table_part, table_full] at er
  have em : (table π x).missed (scores x Q L) = ∑ i, leak π (x.1 i).2 (scores x Q L i) := by
    unfold Groups.missed
    exact Finset.sum_congr rfl fun i _ => missed_leak _ _ fun j => table_mem
  rw [em] at er
  have er' := mul_le_mul_of_nonneg_left er (inv_nonneg.2 n0.le)
  rw [mul_sub, Finset.mul_sum Finset.univ fun g => groupLoss (into π g) x (cols π g Q) (cols π g L)] at er'
  have e1 : (n : ℝ)⁻¹ * fullLoss x Q L = avgLoss x Q L := rfl
  rw [e1] at er'
  have ge : ∀ g, bottom (only (into π g) nll) x ≤ (n : ℝ)⁻¹ * groupLoss (into π g) x (cols π g Q) (cols π g L) := fun g => by
    rw [← only_bill]; exact bottom_le (nll_toll.only zero_le_two _) x _ _
  have l0 : 0 ≤ (n : ℝ)⁻¹ * ∑ i, leak π (x.1 i).2 (scores x Q L i) := mul_nonneg (inv_nonneg.2 n0.le) (Finset.sum_nonneg fun _ _ => leak_nonneg _ _)
  have s0 : ∀ g, 0 ≤ (n : ℝ)⁻¹ * groupLoss (into π g) x (cols π g Q) (cols π g L) - bottom (only (into π g) nll) x := fun g => sub_nonneg.2 (ge g)
  have s1 : ∑ g, ((n : ℝ)⁻¹ * groupLoss (into π g) x (cols π g Q) (cols π g L) - bottom (only (into π g) nll) x) ≤ avgLoss x Q L - minLoss x - (n : ℝ)⁻¹ * ∑ i, leak π (x.1 i).2 (scores x Q L i) := by
    rw [Finset.sum_sub_distrib, ← hm]; linarith
  constructor
  · have := (Finset.sum_nonneg fun g _ => s0 g).trans s1
    linarith
  · intro g
    have := (Finset.single_le_sum (fun g _ => s0 g) (Finset.mem_univ g)).trans s1
    rw [only_bill]
    linarith

/-- A test function on the rows of one group, read from scores within the group. -/
def piece (F : Row η κ × (κ → ℝ) → ℝ) (g : Block π) (q : Row η κ × (Mem π g → ℝ)) : ℝ := (if cls π q.1.2 = g then 1 else 0) * F (q.1, plus π g (soft q.2))

theorem piece_cont {F : Row η κ × (κ → ℝ) → ℝ} (hF : Continuous F) (g : Block π) : Continuous (piece F g) := by
  have c1 : Continuous fun l : κ => (if cls π l = g then 1 else 0 : ℝ) := continuous_of_discreteTopology
  have c2 : Continuous fun q : Row η κ × (Mem π g → ℝ) => q.1.2 := continuous_snd.comp continuous_fst
  exact (c1.comp c2).mul (hF.comp (continuous_fst.prodMk ((plus_cont g).comp (soft_cont.comp continuous_snd))))

/-- The test function with its bound. -/
def pieceB {F : Row η κ × (κ → ℝ) → ℝ} (hF : Continuous F) {M : ℝ} (hM : ∀ q, |F q| ≤ M) (g : Block π) : BoundedContinuousFunction (Row η κ × (Mem π g → ℝ)) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (piece F g) (piece_cont hF g) M fun q => by
    have M0 : 0 ≤ M := (abs_nonneg _).trans (hM (q.1, plus π g (soft q.2)))
    unfold piece
    rw [Real.norm_eq_abs, abs_mul]
    split_ifs
    · rw [abs_one, one_mul]; exact hM _
    · rw [abs_zero, zero_mul]; exact M0

/-- **The mean of a test function** over the rows of one group. -/
theorem piece_mean (hρ : Model ρ o) {F : Row η κ × (κ → ℝ) → ℝ} (hF : Continuous F) (g : Block π) {A : Matrix (Mem π g) (Mem π g) ℝ} {L : Matrix η (Mem π g) ℝ}
    {r : (Mem π g → ℝ) × Row η (Mem π g) → Mem π g → ℝ} (mr : Measurable r) :
    ∫ ω, piece F g (ω.2, pred A L (stretch (into π g) r) ω) ∂(base (Mem π g) ρ) =
      mass ρ (into π g) * ∫ ω, F ((ω.2.1, ω.2.2.1), plus π g (soft (out A L r ω))) ∂(base (Mem π g) (part ρ (into π g))) := by
  classical
  have hp := hρ.mass_pos (into π g)
  have pr := part_prob hp
  have mp := part_base (s := Mem π g) hp
  obtain ⟨H, hH⟩ : ∃ H : (Mem π g → ℝ) × Row η (Mem π g) → ℝ, H = fun ω => F ((ω.2.1, ω.2.2.1), plus π g (soft (out A L r ω))) := ⟨_, rfl⟩
  have mout : Measurable (out A L r) := (((mulVec_cont _).measurable.comp measurable_fst).add ((mulVec_cont _).measurable.comp (measurable_fst.comp measurable_snd))).add (mr.comp (MNL.seen_law (part ρ (into π g)) A).measurable)
  have mH : Measurable H := by
    rw [hH]
    have m2 : Measurable fun ω : (Mem π g → ℝ) × Row η (Mem π g) => ω.2.2.1 := (measurable_of_finite (fun i : Mem π g => i.1)).comp (measurable_snd.comp measurable_snd)
    exact hF.measurable.comp (((measurable_fst.comp measurable_snd).prodMk m2).prodMk (((plus_cont g).comp soft_cont).measurable.comp mout))
  have E : MeasurableSet (Prod.snd ⁻¹' within (into π g) : Set ((Mem π g → ℝ) × Row η κ)) := measurable_snd (inside_meas (into π g))
  have q0 : (base (Mem π g) ρ) (Prod.snd ⁻¹' within (into π g)) = ρ (within (into π g)) := (measurePreserving_snd (μ := gv (Mem π g)) (ν := ρ)).measure_preimage (inside_meas _).nullMeasurableSet
  have e : ∀ ω : (Mem π g → ℝ) × Row η κ, piece F g (ω.2, pred A L (stretch (into π g) r) ω) = (Prod.snd ⁻¹' within (into π g)).indicator (fun ω => H (ω.1, rename (Function.invFun (into π g)) ω.2)) ω := fun ω => by
    unfold piece
    by_cases h : ω.2 ∈ within (into π g)
    · have h' : cls π ω.2.2 = g := (range_into π g _).1 h
      have iv : Function.invFun (into π g) ω.2.2 = ⟨ω.2.2, h'⟩ := Function.leftInverse_invFun Subtype.val_injective ⟨ω.2.2, h'⟩
      rw [indicator_of_mem (show ω ∈ Prod.snd ⁻¹' within (into π g) from h), if_pos h', one_mul, hH]
      have k : pred A L (stretch (into π g) r) ω = out A L r (ω.1, rename (Function.invFun (into π g)) ω.2) := by
        unfold pred
        rw [stretch_in (a := seen A ω) h]; rfl
      rw [k]
      change _ = F ((ω.2.1, (Function.invFun (into π g) ω.2.2).1), _)
      rw [iv]
    · have h' : ¬cls π ω.2.2 = g := fun hc => h ((range_into π g _).2 hc)
      rw [indicator_of_notMem (show ω ∉ Prod.snd ⁻¹' within (into π g) from h), if_neg h', zero_mul]
  simp only [e]
  rw [integral_indicator E]
  have hint : ∫ ω, H ω ∂(base (Mem π g) (part ρ (into π g))) = ∫ ω, H (ω.1, rename (Function.invFun (into π g)) ω.2) ∂((base (Mem π g) ρ)[|Prod.snd ⁻¹' within (into π g)]) := by
    have := integral_map (μ := (base (Mem π g) ρ)[|Prod.snd ⁻¹' within (into π g)]) mp.measurable.aemeasurable mH.aestronglyMeasurable
    rwa [mp.map_eq] at this
  have fin : ∫ ω, F ((ω.2.1, ω.2.2.1), plus π g (soft (out A L r ω))) ∂(base (Mem π g) (part ρ (into π g))) = ∫ ω, H ω ∂(base (Mem π g) (part ρ (into π g))) := by rw [hH]
  rw [fin, hint]
  unfold ProbabilityTheory.cond
  rw [integral_smul_measure, ENNReal.toReal_inv, q0, smul_eq_mul, ← mul_assoc]
  have : mass ρ (into π g) * (ρ (within (into π g))).toReal⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  rw [this, one_mul]

end MNL
