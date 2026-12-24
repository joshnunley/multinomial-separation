import Margin

/-! **The cost of a witness.** Bounded cost bounds all parameters, including a free intercept, so a
finite least cost is attained. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]

/-- The rows of `L` that are charged: all rows except the optional free row. -/
def paid (o : Option η) (L : Matrix η κ ℝ) : Matrix η κ ℝ := Matrix.of fun i j => if o = some i then 0 else L i j

/-- The penalty on the coefficients of the marks. -/
def pen (o : Option η) (L : Matrix η κ ℝ) : ℝ := sqn (paid o L)

/-- The intercept: the free row, or zero if there is none. -/
def shift (o : Option η) (L : Matrix η κ ℝ) (j : κ) : ℝ := ∑ i, if o = some i then L i j else 0

/-- Coefficients whose rows sum to zero over the classes. -/
def Flat {ι : Type} (M : Matrix ι κ ℝ) : Prop := M *ᵥ 1 = 0

/-- The cost of a fit. -/
def cost (o : Option η) (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) : ℝ := A.trace + pen o L

theorem pen_nonneg (o : Option η) (L : Matrix η κ ℝ) : 0 ≤ pen o L := sqn_nonneg _

theorem paid_cont (o : Option η) : Continuous (paid (κ := κ) o) := continuous_matrix fun i j => by
  unfold paid
  simp only [of_apply]
  split_ifs
  · exact continuous_const
  · exact continuous_id.matrix_elem i j

theorem pen_cont (o : Option η) : Continuous (pen (κ := κ) o) := continuous_sqn.comp (paid_cont o)

theorem cost_cont (o : Option η) : Continuous fun p : Matrix κ κ ℝ × Matrix η κ ℝ => cost o p.1 p.2 :=
  (continuous_fst.matrix_trace).add ((pen_cont o).comp continuous_snd)

theorem flat_closed {ι : Type} [Fintype ι] : IsClosed {M : Matrix ι κ ℝ | Flat M} :=
  isClosed_eq (continuous_id.matrix_mulVec continuous_const) continuous_const

theorem Flat.sum {ι : Type} {M : Matrix ι κ ℝ} (h : Flat M) (i : ι) : ∑ j, M i j = 0 := by
  have := congrFun h i
  simpa [mulVec, dotProduct] using this

theorem split_marks (o : Option η) (L : Matrix η κ ℝ) {t : η → ℝ} (h : ∀ i, o = some i → t i = 1) :
    Lᵀ *ᵥ t = (paid o L)ᵀ *ᵥ t + shift o L := by
  ext j
  simp only [mulVec, dotProduct, transpose_apply, Pi.add_apply, paid, of_apply, shift]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [h i hi]; ring
  · ring

theorem sqn_split (o : Option η) (L : Matrix η κ ℝ) : sqn L = pen o L + ∑ j, shift o L j ^ 2 := by
  have e : ∀ j, shift o L j ^ 2 = ∑ i, if o = some i then L i j ^ 2 else 0 := fun j => by
    unfold shift
    rcases o with _ | i₀
    · simp
    · simp [Finset.sum_ite_eq]
  simp only [e, pen, sqn, paid, of_apply]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j i => if o = some i then L i j ^ 2 else 0), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem Flat.shift {o : Option η} {L : Matrix η κ ℝ} (h : Flat L) : ∑ j, shift o L j = 0 := by
  unfold MNL.shift
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs
  · exact h.sum i
  · simp

/-- Numbers with sum zero and bounded differences are bounded. -/
theorem centered_bound {β : κ → ℝ} (h0 : ∑ j, β j = 0) {M : ℝ} (h : ∀ i j, i ≠ j → -M ≤ β i - β j) (M0 : 0 ≤ M) (i : κ) : |β i| ≤ M := by
  have h' : ∀ i j, -M ≤ β i - β j := fun i j => by
    by_cases e : i = j
    · subst e; simpa using M0
    · exact h i j e
  have n0 : 0 < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have s1 : ∑ j, (β i - β j) = Fintype.card κ * β i := by
    rw [Finset.sum_sub_distrib, h0]; simp
  have s2 : -(Fintype.card κ * M) ≤ ∑ j, (β i - β j) := by
    have : ∑ _j : κ, -M ≤ ∑ j, (β i - β j) := Finset.sum_le_sum fun j _ => h' i j
    simpa using this
  have s3 : ∑ j, (β i - β j) ≤ Fintype.card κ * M := by
    have : ∑ j, (β i - β j) ≤ ∑ _j : κ, M := Finset.sum_le_sum fun j _ => by have := h' j i; linarith
    simpa using this
  rw [s1] at s2 s3
  rw [abs_le]
  constructor
  · refine le_of_mul_le_mul_left ?_ n0; linarith
  · exact le_of_mul_le_mul_left s3 n0

/-- **A free intercept is bounded.** The margins on the rows of each class bound its differences. -/
theorem free_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {l : Ω → κ} (ml : Measurable l) {S : Ω → κ → ℝ}
    (hS : MemLp S 2 P) {c p : ℝ} (c0 : 0 ≤ c) (hc : ∀ i, ∫ ω, S ω i ^ 2 ∂P ≤ c ^ 2) (p0 : 0 < p) (hp : ∀ i, p ≤ P.real {ω | l ω = i})
    {m : κ → κ → ℝ} {β : κ → ℝ} (hk : ∀ᵐ ω ∂P, Keeps m (l ω) (S ω + β)) {i j : κ} (hij : i ≠ j) : -(|m i j| + 2 * c / p) ≤ β i - β j := by
  have mE : MeasurableSet {ω | l ω = i} := ml (measurableSet_singleton i)
  have m1 : ∀ k, Integrable (fun ω => S ω k) P := fun k => (memLp_pi_iff.1 hS k).integrable one_le_two
  have b1 : ∀ k, ∫ ω, |S ω k| ∂P ≤ c := fun k => by
    have cs := int_mul_sq_le (memLp_pi_iff.1 hS k).abs (memLp_const (1 : ℝ))
    refine le_of_sq_le_sq ?_ c0
    simpa using cs.trans (by simpa using hc k)
  have i2 : Integrable (fun ω => |S ω i| + |S ω j|) P := (m1 i).abs.add (m1 j).abs
  have pt : ∀ᵐ ω ∂P, {ω | l ω = i}.indicator (fun _ => m i j - (β i - β j)) ω ≤ |S ω i| + |S ω j| := by
    filter_upwards [hk] with ω hω
    by_cases h : l ω = i
    · rw [indicator_of_mem (show ω ∈ {ω | l ω = i} from h)]
      rw [h] at hω
      have := hω j hij.symm
      simp only [Pi.add_apply] at this
      have a1 := le_abs_self (S ω i)
      have a2 := neg_abs_le (S ω j)
      linarith
    · rw [indicator_of_notMem (show ω ∉ {ω | l ω = i} from h)]
      positivity
  have int := integral_mono_ae ((integrable_const (m i j - (β i - β j))).indicator mE) i2 pt
  rw [integral_indicator_const _ mE, smul_eq_mul, integral_add (m1 i).abs (m1 j).abs] at int
  have int2 : P.real {ω | l ω = i} * (m i j - (β i - β j)) ≤ 2 * c := by linarith [b1 i, b1 j]
  by_contra hcon
  have g : 2 * c / p < m i j - (β i - β j) := by linarith [neg_abs_le (m i j), not_le.1 hcon]
  have g0 : 0 ≤ 2 * c / p := by positivity
  have g1 : p * (2 * c / p) < P.real {ω | l ω = i} * (m i j - (β i - β j)) := by
    calc p * (2 * c / p) ≤ P.real {ω | l ω = i} * (2 * c / p) := mul_le_mul_of_nonneg_right (hp i) g0
      _ < _ := mul_lt_mul_of_pos_left g (p0.trans_le (hp i))
  have : p * (2 * c / p) = 2 * c := by field_simp
  linarith

/-- The assumptions on the law of a row, with an optional free row. -/
structure Model (ρ : Measure (Row η κ)) (o : Option η) : Prop where
  two : MemLp (fun b : Row η κ => b.1) 2 ρ
  gram : ∀ v : η → ℝ, v ≠ 0 → 0 < ∫ b, (v ⬝ᵥ b.1) ^ 2 ∂ρ
  overlap : ∀ (j : κ) (S : Set (η → ℝ)), MeasurableSet S → ρ {b | b.1 ∈ S ∧ b.2 = j} = 0 → ρ {b | b.1 ∈ S} = 0
  sign : (∃ c : η → ℝ, ∀ᵐ b ∂ρ, c ⬝ᵥ b.1 = 1) ∨ ∀ c : η → ℝ, c ≠ 0 → ¬∀ᵐ b ∂ρ, 0 ≤ c ⬝ᵥ b.1
  free : ∀ i, o = some i → ∀ᵐ b ∂ρ, b.1 i = 1

variable {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ} {m : κ → κ → ℝ} {o : Option η}

theorem Model.label_pos (h : Model ρ o) (j : κ) : 0 < ρ.real {b | b.2 = j} := by
  refine measureReal_nonneg.lt_of_ne fun h0 => ?_
  have h1 : ρ {b | b.1 ∈ (univ : Set (η → ℝ)) ∧ b.2 = j} = 0 := by
    simpa using (measureReal_eq_zero_iff (measure_ne_top ρ _)).1 h0.symm
  have := h.overlap j univ MeasurableSet.univ h1
  simp at this

/-- The least probability of a class. -/
theorem Model.label_low (h : Model ρ o) : ∃ p : ℝ, 0 < p ∧ ∀ j, p ≤ ρ.real {b | b.2 = j} := by
  rcases isEmpty_or_nonempty κ with _ | _
  · exact ⟨1, one_pos, fun j => isEmptyElim j⟩
  · obtain ⟨j, hj⟩ := Finite.exists_min fun j => ρ.real {b : Row η κ | b.2 = j}
    exact ⟨_, h.label_pos j, hj⟩

theorem entry_sum (A : Matrix κ κ ℝ) (h : A.PosSemidef) : sqn (root A) = A.trace := by
  rw [sqn_trace, root_symm, root_sq h]

/-- Bounded cost bounds the coefficients of the marks. -/
theorem Passes.bound (hρ : Model ρ o) (c M δ' : ℝ) : ∃ C, ∀ (δ : ℝ) (m : κ → κ → ℝ) (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ), 0 ≤ δ → δ ≤ δ' → (∀ i j, |m i j| ≤ M) →
    Flat L → Passes ρ δ m A L → cost o A L ≤ c → sqn L ≤ C := by
  obtain ⟨p, p0, hp⟩ := hρ.label_low
  obtain ⟨c1, hc1⟩ : ∃ c, c = ∫ ω, len ω.1 ∂(base κ ρ) := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c, c = ∫ ω, len ω.2.1 ∂(base κ ρ) := ⟨_, rfl⟩
  have c10 : 0 ≤ c1 := hc1 ▸ integral_nonneg fun _ => len_nonneg _
  have c20 : 0 ≤ c2 := hc2 ▸ integral_nonneg fun _ => len_nonneg _
  have b2 := base_two (s := κ) hρ.two
  obtain ⟨K, hK⟩ : ∃ K, K = 3 * (|c| * c1 + |c| * c2 + |δ'| * |c|) := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨|c| + ∑ _j : κ, (|M| + 2 * √K / p) ^ 2, fun δ m A L d0 dd hm fL hP hcost => ?_⟩
  obtain ⟨r, h1, h2⟩ := hP
  have tr : 0 ≤ A.trace := h1.2.psd.trace_nonneg
  have pe := pen_nonneg o L
  unfold cost at hcost
  have lc := le_abs_self c
  let S : (κ → ℝ) × Row η κ → κ → ℝ := fun ω => root A *ᵥ ω.1 + (paid o L)ᵀ *ᵥ ω.2.1 + r (seen A ω)
  have m1 : MemLp (fun ω : (κ → ℝ) × Row η κ => root A *ᵥ ω.1) 2 (base κ ρ) := memLp_mulVec _ b2.1
  have m2 : MemLp (fun ω : (κ → ℝ) × Row η κ => (paid o L)ᵀ *ᵥ ω.2.1) 2 (base κ ρ) := memLp_mulVec _ b2.2
  have m3 : MemLp (fun ω : (κ → ℝ) × Row η κ => r (seen A ω)) 2 (base κ ρ) := h1.2.sq
  have mS : MemLp S 2 (base κ ρ) := (m1.add m2).add m3
  have bS : ∀ i, ∫ ω, S ω i ^ 2 ∂(base κ ρ) ≤ √K ^ 2 := fun i => by
    rw [Real.sq_sqrt K0]
    have i1 := (len_int b2.1).1
    have i2 := (len_int b2.2).1
    have i3 := (memLp_pi_iff.1 m3 i).integrable_sq
    have pt : ∀ ω, S ω i ^ 2 ≤ 3 * (sqn (root A) * len ω.1) + 3 * (sqn (paid o L)ᵀ * len ω.2.1) + 3 * r (seen A ω) i ^ 2 := fun ω => by
      have a1 := entry_mulVec (root A) ω.1 i
      have a2 := entry_mulVec (paid o L)ᵀ ω.2.1 i
      change ((root A *ᵥ ω.1) i + ((paid o L)ᵀ *ᵥ ω.2.1) i + r (seen A ω) i) ^ 2 ≤ _
      nlinarith [sq_nonneg ((root A *ᵥ ω.1) i - ((paid o L)ᵀ *ᵥ ω.2.1) i), sq_nonneg ((root A *ᵥ ω.1) i - r (seen A ω) i),
        sq_nonneg (((paid o L)ᵀ *ᵥ ω.2.1) i - r (seen A ω) i)]
    have j1 : Integrable (fun ω : (κ → ℝ) × Row η κ => 3 * (sqn (root A) * len ω.1)) (base κ ρ) := (i1.const_mul _).const_mul _
    have j2 : Integrable (fun ω : (κ → ℝ) × Row η κ => 3 * (sqn (paid o L)ᵀ * len ω.2.1)) (base κ ρ) := (i2.const_mul _).const_mul _
    have j3 : Integrable (fun ω : (κ → ℝ) × Row η κ => 3 * r (seen A ω) i ^ 2) (base κ ρ) := i3.const_mul _
    have j12 : Integrable (fun ω : (κ → ℝ) × Row η κ => 3 * (sqn (root A) * len ω.1) + 3 * (sqn (paid o L)ᵀ * len ω.2.1)) (base κ ρ) := j1.add j2
    have st := integral_mono (memLp_pi_iff.1 mS i).integrable_sq (j12.add j3) pt
    refine st.trans ?_
    change ∫ ω, (3 * (sqn (root A) * len ω.1) + 3 * (sqn (paid o L)ᵀ * len ω.2.1) + 3 * r (seen A ω) i ^ 2) ∂(base κ ρ) ≤ K
    rw [integral_add j12 j3, integral_add j1 j2, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      ← hc1, ← hc2, sqn_transpose, entry_sum A h1.2.psd]
    have bu := h1.2.budget (Pi.single i 1)
    have e1 : ∀ ω, (Pi.single i 1 ⬝ᵥ r (seen A ω)) ^ 2 = r (seen A ω) i ^ 2 := fun ω => by rw [single_one_dotProduct]
    simp only [e1] at bu
    have e2 : (Pi.single i 1 : κ → ℝ) ⬝ᵥ A *ᵥ Pi.single i 1 = A i i := by rw [single_one_dotProduct, mulVec_single_one]; rfl
    rw [e2] at bu
    have dg : ∀ k, 0 ≤ A k k := fun k => h1.2.psd.diag_nonneg
    have e3 : A i i ≤ A.trace := Finset.single_le_sum (f := fun k => A k k) (fun k _ => dg k) (Finset.mem_univ i)
    have t1 : A.trace * c1 ≤ |c| * c1 := mul_le_mul_of_nonneg_right (by linarith) c10
    have t2 : sqn (paid o L) * c2 ≤ |c| * c2 := mul_le_mul_of_nonneg_right (by unfold pen at hcost pe; linarith) c20
    have t3 : δ * A i i ≤ |δ'| * |c| := mul_le_mul (dd.trans (le_abs_self _)) (by linarith) (dg i) (abs_nonneg _)
    rw [hK]
    linarith
  have lab : ∀ i, p ≤ (base κ ρ).real {ω | ω.2.2 = i} := fun i => by
    have mp : MeasurePreserving (fun ω : (κ → ℝ) × Row η κ => ω.2) (base κ ρ) ρ := measurePreserving_snd (μ := gv κ) (ν := ρ)
    have := mp.measureReal_preimage (s := {b | b.2 = i}) (measurable_snd (measurableSet_singleton i)).nullMeasurableSet
    exact (hp i).trans this.ge
  have fr : ∀ᵐ ω ∂(base κ ρ), ∀ i, o = some i → ω.2.1 i = 1 := by
    have mp : MeasurePreserving (fun ω : (κ → ℝ) × Row η κ => ω.2) (base κ ρ) ρ := measurePreserving_snd (μ := gv κ) (ν := ρ)
    refine ae_all_iff.2 fun i => ?_
    by_cases hi : o = some i
    · exact (mp.quasiMeasurePreserving.ae (hρ.free i hi)).mono fun ω h _ => h
    · exact Eventually.of_forall fun ω h => absurd h hi
  have k : ∀ᵐ ω ∂(base κ ρ), Keeps m ω.2.2 (S ω + shift o L) := by
    filter_upwards [h2, fr] with ω hω hf
    have : S ω + shift o L = root A *ᵥ ω.1 + Lᵀ *ᵥ ω.2.1 + r (seen A ω) := by
      rw [split_marks o L hf]
      simp only [S]
      abel
    rw [this]
    exact hω
  have bb : ∀ j, |shift o L j| ≤ |M| + 2 * √K / p := centered_bound fL.shift (fun i j hij => by
    have := free_bound (l := fun ω : (κ → ℝ) × Row η κ => ω.2.2) (measurable_snd.comp measurable_snd) mS (Real.sqrt_nonneg K) bS p0 lab k hij
    have := (hm i j).trans (le_abs_self M)
    linarith) (by positivity)
  rw [sqn_split o L]
  refine add_le_add (by linarith) (Finset.sum_le_sum fun j _ => ?_)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (bb j) 2

/-- **Compactness of witnesses.** Witnesses of bounded cost have a convergent subsequence. -/
theorem Passes.extract (hρ : Model ρ o) {An : ℕ → Matrix κ κ ℝ} {Ln : ℕ → Matrix η κ ℝ} {dn : ℕ → ℝ} {mn : ℕ → κ → κ → ℝ} {c : ℝ}
    (h : ∀ n, Passes ρ (dn n) (mn n) (An n) (Ln n)) (fA : ∀ n, Flat (An n)) (fL : ∀ n, Flat (Ln n)) (hc : ∀ n, cost o (An n) (Ln n) ≤ c)
    (d0 : ∀ n, 0 ≤ dn n) (hd : Tendsto dn atTop (𝓝 δ)) (hm : ∀ i j, Tendsto (fun n => mn n i j) atTop (𝓝 (m i j))) :
    ∃ (φ : ℕ → ℕ) (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ), StrictMono φ ∧ Tendsto (fun n => An (φ n)) atTop (𝓝 A) ∧ Tendsto (fun n => Ln (φ n)) atTop (𝓝 L) ∧
      Flat A ∧ Flat L ∧ Passes ρ δ m A L := by
  obtain ⟨δ', hδ'⟩ := hd.bddAbove_range
  have bm : ∀ i j, ∃ M, ∀ n, |mn n i j| ≤ M := fun i j => by
    obtain ⟨M, hM⟩ := (hm i j).abs.bddAbove_range
    exact ⟨M, fun n => hM ⟨n, rfl⟩⟩
  choose Mf hMf using bm
  obtain ⟨M, hM⟩ : ∃ M, ∀ i j, Mf i j ≤ M := by
    refine ⟨∑ i, ∑ j, |Mf i j|, fun i j => (le_abs_self _).trans ?_⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, |Mf i j|) (fun i _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j => |Mf i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  obtain ⟨C, hC⟩ := Passes.bound hρ c M δ'
  have bL : ∀ n, sqn (Ln n) ≤ C := fun n => hC (dn n) (mn n) (An n) (Ln n) (d0 n) (hδ' ⟨n, rfl⟩) (fun i j => (hMf i j n).trans (hM i j)) (fL n) (h n) (hc n)
  have bA : ∀ n, sqn (An n) ≤ |c| * |c| := fun n => by
    have p := (h n).psd
    have tr : (An n).trace ≤ |c| := by
      have := hc n
      have := pen_nonneg o (Ln n)
      unfold cost at *
      linarith [le_abs_self c]
    have e : An n = root (An n) * root (An n) := (root_sq p).symm
    rw [e]
    refine (sqn_mul _ _).trans ?_
    rw [entry_sum _ p]
    exact mul_le_mul tr tr p.trace_nonneg (abs_nonneg _)
  have kM : ∀ {ι τ : Type} [Fintype ι] [Fintype τ] (b : ℝ), IsCompact {M : Matrix ι τ ℝ | sqn M ≤ b} := fun b =>
    compact_sqn (isClosed_le continuous_sqn continuous_const) fun _ h => h
  obtain ⟨⟨A, L⟩, -, φ, hφ, hAL⟩ := ((kM (ι := κ) (τ := κ) (|c| * |c|)).prod (kM (ι := η) (τ := κ) C)).tendsto_subseq
    (x := fun n => (An n, Ln n)) fun n => ⟨bA n, bL n⟩
  have lA : Tendsto (fun n => An (φ n)) atTop (𝓝 A) := (continuous_fst.tendsto _).comp hAL
  have lL : Tendsto (fun n => Ln (φ n)) atTop (𝓝 L) := (continuous_snd.tendsto _).comp hAL
  exact ⟨φ, A, L, hφ, lA, lL, flat_closed.mem_of_tendsto lA (Eventually.of_forall fun n => fA _), flat_closed.mem_of_tendsto lL (Eventually.of_forall fun n => fL _),
    Passes.limit hρ.two (fun n => h (φ n)) lA lL (hd.comp hφ.tendsto_atTop) fun i j => (hm i j).comp hφ.tendsto_atTop⟩

/-- The least cost of a witness, infinite if there is none. -/
def worth (ρ : Measure (Row η κ)) (o : Option η) (δ : ℝ) (m : κ → κ → ℝ) : ℝ≥0∞ :=
  ⨅ (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) (_ : Flat A ∧ Flat L ∧ Passes ρ δ m A L), ENNReal.ofReal (cost o A L)

theorem cost_nonneg (h : Passes ρ δ m A L) : 0 ≤ cost o A L := add_nonneg h.psd.trace_nonneg (pen_nonneg o L)

theorem worth_le (fA : Flat A) (fL : Flat L) (h : Passes ρ δ m A L) : worth ρ o δ m ≤ ENNReal.ofReal (cost o A L) :=
  iInf_le_of_le A (iInf_le_of_le L (iInf_le _ ⟨fA, fL, h⟩))

theorem worth_lt {c : ℝ≥0∞} (h : worth ρ o δ m < c) : ∃ A L, Flat A ∧ Flat L ∧ Passes ρ δ m A L ∧ ENNReal.ofReal (cost o A L) < c := by
  unfold worth at h
  simp only [iInf_lt_iff] at h
  obtain ⟨A, L, ⟨h1, h2, h3⟩, h4⟩ := h
  exact ⟨A, L, h1, h2, h3, h4⟩

/-- **A finite least cost is attained.** -/
theorem worth_attained (hρ : Model ρ o) (d0 : 0 ≤ δ) (h : worth ρ o δ m < ⊤) :
    ∃ A L, Flat A ∧ Flat L ∧ Passes ρ δ m A L ∧ worth ρ o δ m = ENNReal.ofReal (cost o A L) := by
  obtain ⟨v, hv⟩ : ∃ v, v = worth ρ o δ m := ⟨_, rfl⟩
  rw [← hv] at h
  have st : ∀ n : ℕ, ∃ A L, Flat A ∧ Flat L ∧ Passes ρ δ m A L ∧ cost o A L ≤ v.toReal + 1 / ((n : ℝ) + 1) := fun n => by
    have e0 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have : worth ρ o δ m < v + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      rw [← hv]
      exact ENNReal.lt_add_right h.ne (by simpa using e0)
    obtain ⟨A, L, h1, h2, h3, h4⟩ := worth_lt this
    refine ⟨A, L, h1, h2, h3, ?_⟩
    have := ENNReal.toReal_mono (by finiteness) h4.le
    rwa [ENNReal.toReal_ofReal (cost_nonneg h3), ENNReal.toReal_add h.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal e0.le] at this
  choose An Ln a1 a2 a3 a4 using st
  obtain ⟨φ, A, L, hφ, lA, lL, fA, fL, hP⟩ := Passes.extract hρ (c := v.toReal + 1) a3 a1 a2 (fun n => (a4 n).trans (by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith)) (fun _ => d0) (tendsto_const_nhds (x := δ)) fun i j => tendsto_const_nhds (x := m i j)
  refine ⟨A, L, fA, fL, hP, le_antisymm (worth_le fA fL hP) ?_⟩
  rw [← hv]
  have lc : Tendsto (fun n => cost o (An (φ n)) (Ln (φ n))) atTop (𝓝 (cost o A L)) := ((cost_cont o).tendsto (A, L)).comp (lA.prodMk_nhds lL)
  have lv : Tendsto (fun n : ℕ => v.toReal + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 v.toReal) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_add v.toReal
  rw [← ENNReal.ofReal_toReal h.ne]
  exact ENNReal.ofReal_le_ofReal (le_of_tendsto_of_tendsto' lc lv fun n => a4 (φ n))

end MNL
