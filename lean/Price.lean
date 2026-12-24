import Fraction

/-! **The price test.** The matrix test over all prices holds exactly when a single displacement exists. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ}

/-- The quadratic form of a price matrix. -/
def quad (P : Matrix κ κ ℝ) (v : κ → ℝ) : ℝ := v ⬝ᵥ P *ᵥ v

theorem quad_cont (P : Matrix κ κ ℝ) : Continuous (quad P) := by unfold quad dotProduct mulVec dotProduct; fun_prop

/-- The squared distance in the price `P` from a score to the scores that keep margin `t` for label `l`. -/
def price (P : Matrix κ κ ℝ) (t : ℝ) (l : κ) (s : κ → ℝ) : ℝ := sInf ((fun y => quad P (y - s)) '' {y | Keeps (even κ t) l y})

/-- A price: positive definite on the vectors with sum zero, of trace one. -/
structure Price (P : Matrix κ κ ℝ) : Prop where
  psd : P.PosSemidef
  flat : Flat P
  pos : ∀ v : κ → ℝ, ∑ i, v i = 0 → v ≠ 0 → 0 < quad P v
  unit : P.trace = 1

/-- **The matrix test** at margin `t`. -/
def Affordable (ρ : Measure (Row η κ)) (δ t : ℝ) (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) : Prop :=
  ∀ P, Price P → ∫ ω, price P t ω.2.2 (plain A L ω) ∂(base κ ρ) ≤ δ * (P * A).trace

/-- A score with the margin. -/
def peak (t : ℝ) (l : κ) : κ → ℝ := Pi.single l t

theorem peak_keeps (t : ℝ) (l : κ) : Keeps (even κ t) l (peak t l) := fun j hj => by
  simp [peak, even, Pi.single_eq_of_ne hj]

theorem quad_nonneg' {P : Matrix κ κ ℝ} (h : P.PosSemidef) (v : κ → ℝ) : 0 ≤ quad P v := by
  have := root_len h v
  unfold quad
  rw [← this]
  exact len_nonneg _

theorem price_le {P : Matrix κ κ ℝ} (h : P.PosSemidef) {t : ℝ} {l : κ} {s y : κ → ℝ} (hy : Keeps (even κ t) l y) : price P t l s ≤ quad P (y - s) :=
  csInf_le ⟨0, by rintro _ ⟨y, -, rfl⟩; exact quad_nonneg' h _⟩ ⟨y, hy, rfl⟩

theorem price_nonneg {P : Matrix κ κ ℝ} (h : P.PosSemidef) (t : ℝ) (l : κ) (s : κ → ℝ) : 0 ≤ price P t l s :=
  Real.sInf_nonneg (by rintro _ ⟨y, -, rfl⟩; exact quad_nonneg' h _)

/-- The quadratic price of a displacement. -/
theorem quad_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {R : Ω → κ → ℝ} (hR : MemLp R 2 μ) {P : Matrix κ κ ℝ} (h : P.PosSemidef) :
    Integrable (fun ω => quad P (R ω)) μ ∧ ∫ ω, quad P (R ω) ∂μ = ∑ i, ∫ ω, (root P i ⬝ᵥ R ω) ^ 2 ∂μ := by
  have e : ∀ ω, quad P (R ω) = ∑ i, (root P i ⬝ᵥ R ω) ^ 2 := fun ω => by
    unfold quad
    rw [← root_len h]
    unfold len
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  have i : ∀ i, Integrable (fun ω => (root P i ⬝ᵥ R ω) ^ 2) μ := fun i => (dot_memLp hR (root P i)).integrable_sq
  simp only [e]
  exact ⟨integrable_finsetSum _ fun j _ => i j, integral_finsetSum _ fun j _ => i j⟩

theorem trace_rows {P : Matrix κ κ ℝ} (h : P.PosSemidef) (A : Matrix κ κ ℝ) : (P * A).trace = ∑ i, root P i ⬝ᵥ A *ᵥ root P i := by
  have e : (P * A).trace = (root P * A * root P).trace := by
    conv_lhs => rw [← root_sq h]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [e, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have := congrFun (congrFun (root_symm P) i) k
  exact this

/-- **A displacement passes the test.** -/
theorem Passes.affordable {t : ℝ} (h : Passes ρ δ (even κ t) A L) : Affordable ρ δ t A L := fun P hP => by
  obtain ⟨r, h1, h2⟩ := h
  have q := quad_mean h1.2.sq hP.psd
  have b : ∫ ω, price P t ω.2.2 (plain A L ω) ∂(base κ ρ) ≤ ∫ ω, quad P (r (seen A ω)) ∂(base κ ρ) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => price_nonneg hP.psd _ _ _) q.1 (h2.mono fun ω hω => ?_)
    have := price_le hP.psd (s := plain A L ω) hω
    have e : root A *ᵥ ω.1 + Lᵀ *ᵥ ω.2.1 + r (seen A ω) - plain A L ω = r (seen A ω) := by
      change plain A L ω + r (seen A ω) - plain A L ω = _
      rw [add_sub_cancel_left]
    rwa [e] at this
  refine b.trans ?_
  rw [q.2, trace_rows hP.psd, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h1.2.budget (root P i)

theorem quad_cent {P : Matrix κ κ ℝ} (h : P.PosSemidef) (f : Flat P) (v : κ → ℝ) : quad P (cent κ *ᵥ v) = quad P v := by
  have e : cent κ *ᵥ v = v - ((Fintype.card κ : ℝ)⁻¹ * ∑ i, v i) • (1 : κ → ℝ) := by
    ext i
    unfold cent
    rw [sub_mulVec, one_mulVec]
    simp [mulVec, dotProduct, Finset.mul_sum]
  have f' : (1 : κ → ℝ) ᵥ* P = 0 := by
    rw [← mulVec_transpose, psd_symm h]; exact f
  have f : P *ᵥ 1 = 0 := f
  unfold quad
  rw [e, mulVec_sub, mulVec_smul, f, smul_zero, sub_zero, sub_dotProduct, smul_dotProduct, dotProduct_mulVec 1, f', zero_dotProduct, smul_zero, sub_zero]

/-- **Nearly closest admissible scores** can be chosen measurably, with sum zero displacement. -/
theorem select {P : Matrix κ κ ℝ} (h : P.PosSemidef) (f : Flat P) {e : ℝ} (e0 : 0 < e) (low : ∀ v : κ → ℝ, ∑ i, v i = 0 → e * len v ≤ quad P v) (t : ℝ)
    {S : (κ → ℝ) × Row η κ → κ → ℝ} (mS : Measurable S) (hS : MemLp S 2 (base κ ρ)) {γ : ℝ} (γ0 : 0 < γ) :
    Integrable (fun ω => price P t ω.2.2 (S ω)) (base κ ρ) ∧ ∃ R : (κ → ℝ) × Row η κ → κ → ℝ, Measurable R ∧ MemLp R 2 (base κ ρ) ∧ (∀ ω, Keeps (even κ t) ω.2.2 (S ω + R ω)) ∧
      (∀ ω, ∑ i, R ω i = 0) ∧ ∀ ω, quad P (R ω) ≤ price P t ω.2.2 (S ω) + γ := by
  classical
  have ne : Nonempty κ := by
    obtain ⟨b⟩ := nonempty_of_isProbabilityMeasure ρ
    exact ⟨b.2⟩
  have ns : ∀ l : κ, Nonempty {y : κ → ℝ | Keeps (even κ t) l y} := fun l => ⟨⟨peak t l, peak_keeps t l⟩⟩
  let y : κ → ℕ → κ → ℝ := fun l k => (TopologicalSpace.denseSeq {y : κ → ℝ | Keeps (even κ t) l y} k : κ → ℝ)
  have yk : ∀ l k, Keeps (even κ t) l (y l k) := fun l k => (TopologicalSpace.denseSeq {y : κ → ℝ | Keeps (even κ t) l y} k).2
  have near : ∀ (l : κ) (s z : κ → ℝ), Keeps (even κ t) l z → ∀ c, quad P (z - s) < c → ∃ k, quad P (y l k - s) < c := fun l s z hz c hc => by
    have op : IsOpen {w : {y : κ → ℝ | Keeps (even κ t) l y} | quad P ((w : κ → ℝ) - s) < c} :=
      isOpen_lt ((quad_cont P).comp (continuous_subtype_val.sub continuous_const)) continuous_const
    obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq {y : κ → ℝ | Keeps (even κ t) l y}).exists_mem_open op ⟨⟨z, hz⟩, hc⟩
    exact ⟨k, hk⟩
  -- the infimum over the dense sequence
  let g : (κ → ℝ) × Row η κ → ℝ := fun ω => ⨅ k, quad P (y ω.2.2 k - S ω)
  have ml : ∀ k, Measurable fun ω : (κ → ℝ) × Row η κ => y ω.2.2 k := fun k => (measurable_of_finite fun l => y l k).comp (measurable_snd.comp measurable_snd)
  have mk : ∀ k, Measurable fun ω => quad P (y ω.2.2 k - S ω) := fun k => (quad_cont P).measurable.comp ((ml k).sub mS)
  have mg : Measurable g := Measurable.iInf mk
  have bd : ∀ ω, BddBelow (range fun k => quad P (y ω.2.2 k - S ω)) := fun ω => ⟨0, by rintro _ ⟨k, rfl⟩; exact quad_nonneg' h _⟩
  have gp : ∀ ω, g ω ≤ price P t ω.2.2 (S ω) := fun ω => by
    refine le_csInf (Set.Nonempty.image _ ⟨peak t ω.2.2, peak_keeps t _⟩) ?_
    rintro _ ⟨z, hz, rfl⟩
    refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    obtain ⟨k, hk⟩ := near ω.2.2 (S ω) z hz c hc
    exact (ciInf_le (bd ω) k).trans hk.le
  have ex : ∀ ω, ∃ k, quad P (y ω.2.2 k - S ω) < g ω + γ := fun ω => exists_lt_of_ciInf_lt (lt_add_of_pos_right _ γ0)
  let K : (κ → ℝ) × Row η κ → ℕ := fun ω => Nat.find (ex ω)
  have mK : Measurable K := measurable_find ex fun k => measurableSet_lt (mk k) (mg.add_const γ)
  have my : Measurable fun ω : (κ → ℝ) × Row η κ => y ω.2.2 (K ω) := by
    have : Measurable fun p : κ × ℕ => y p.1 p.2 := measurable_from_prod_countable_right fun l => measurable_of_countable _
    exact this.comp ((measurable_snd.comp measurable_snd).prodMk mK)
  let R : (κ → ℝ) × Row η κ → κ → ℝ := fun ω => cent κ *ᵥ (y ω.2.2 (K ω) - S ω)
  have mR : Measurable R := (mulVec_cont _).measurable.comp (my.sub mS)
  have qR : ∀ ω, quad P (R ω) ≤ price P t ω.2.2 (S ω) + γ := fun ω => by
    change quad P (cent κ *ᵥ (y ω.2.2 (K ω) - S ω)) ≤ _
    rw [quad_cent h f]
    exact (Nat.find_spec (ex ω)).le.trans (by linarith [gp ω])
  have sR : ∀ ω, ∑ i, R ω i = 0 := fun ω => by
    have := cent_flat (κ := κ)
    unfold Flat at this
    have e : ∑ i, R ω i = 1 ⬝ᵥ cent κ *ᵥ (y ω.2.2 (K ω) - S ω) := by simp [R, dotProduct]
    rw [e, dotProduct_mulVec, ← mulVec_transpose, cent_symm, this, zero_dotProduct]
  have m1 : Measurable fun ω : (κ → ℝ) × Row η κ => peak t ω.2.2 := (measurable_of_finite fun l => peak t l).comp (measurable_snd.comp measurable_snd)
  have p2 : MemLp (fun ω : (κ → ℝ) × Row η κ => peak t ω.2.2) 2 (base κ ρ) := by
    refine MemLp.of_bound m1.aestronglyMeasurable |t| (Eventually.of_forall fun ω => ?_)
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg t)).2 fun i => ?_
    unfold peak
    by_cases hi : i = ω.2.2
    · rw [hi, Pi.single_eq_same, Real.norm_eq_abs]
    · rw [Pi.single_eq_of_ne hi, norm_zero]; exact abs_nonneg t
  have q := (quad_mean (p2.sub hS) h).1
  refine ⟨?_, R, mR, ?_, fun ω j hj => ?_, sR, qR⟩
  · have eg : (fun ω => price P t ω.2.2 (S ω)) = g := funext fun ω => le_antisymm (le_ciInf fun k => price_le h (yk _ k)) (gp ω)
    rw [eg]
    refine q.mono' mg.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    have g0 : 0 ≤ g ω := Real.iInf_nonneg fun k => quad_nonneg' h _
    rw [Real.norm_eq_abs, abs_of_nonneg g0]
    exact (gp ω).trans (price_le h (peak_keeps t ω.2.2))
  · -- a square integrable bound
    refine memLp_pi_iff.2 fun i => (memLp_two_iff_integrable_sq ((measurable_pi_apply i).comp mR).aestronglyMeasurable).2 ?_
    refine Integrable.mono' ((q.add (integrable_const γ)).div_const e) (((measurable_pi_apply i).comp mR).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), le_div_iff₀ e0]
    have a1 : R ω i ^ 2 ≤ len (R ω) := by
      rw [sq]
      exact Finset.single_le_sum (f := fun i => R ω i * R ω i) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
    have a2 := low (R ω) (sR ω)
    have a3 := price_le h (s := S ω) (peak_keeps t ω.2.2)
    have a4 : quad P (peak t ω.2.2 - S ω) = quad P (((fun ω : (κ → ℝ) × Row η κ => peak t ω.2.2) - S) ω) := rfl
    have a5 := mul_le_mul_of_nonneg_right a1 e0.le
    change (R ω i) ^ 2 * e ≤ quad P (((fun ω : (κ → ℝ) × Row η κ => peak t ω.2.2) - S) ω) + γ
    rw [← a4]
    linarith [qR ω]
  · have := yk ω.2.2 (K ω) j hj
    have c := cent_gap (y ω.2.2 (K ω) - S ω) ω.2.2 j
    change even κ t ω.2.2 j ≤ (S ω ω.2.2 + R ω ω.2.2) - (S ω j + R ω j)
    have c : R ω ω.2.2 - R ω j = (y ω.2.2 (K ω) ω.2.2 - S ω ω.2.2) - (y ω.2.2 (K ω) j - S ω j) := c
    linarith

end MNL
