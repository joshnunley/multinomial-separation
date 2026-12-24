import Couple
import Optimum

/-! **Uniqueness at the least cost.** Two optimal fits have the same noise covariance, the same paid
coefficients and the same displacement, and the budget is met with equality. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

section algebra
variable {s t : Type} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]

theorem cov_quad {κ : Type} [Fintype κ] (A₁ : Matrix s s ℝ) (A₂ : Matrix t t ℝ) (C : Matrix s t ℝ) (M₁ : Matrix κ s ℝ) (M₂ : Matrix κ t ℝ) (v : κ → ℝ) :
    v ⬝ᵥ cov A₁ A₂ C M₁ M₂ *ᵥ v = (M₁ᵀ *ᵥ v) ⬝ᵥ A₁ *ᵥ (M₁ᵀ *ᵥ v) + (M₂ᵀ *ᵥ v) ⬝ᵥ A₂ *ᵥ (M₂ᵀ *ᵥ v) + 2 * ((M₁ᵀ *ᵥ v) ⬝ᵥ C *ᵥ (M₂ᵀ *ᵥ v)) := by
  have mv : ∀ {ι τ : Type} [Fintype ι] [Fintype τ] (M : Matrix ι τ ℝ) (v : ι → ℝ) (x : τ → ℝ), v ⬝ᵥ (M *ᵥ x) = (Mᵀ *ᵥ v) ⬝ᵥ x :=
    fun M v x => by rw [dotProduct_mulVec, mulVec_transpose]
  have f4 : v ⬝ᵥ (M₂ * Cᵀ * M₁ᵀ) *ᵥ v = (M₁ᵀ *ᵥ v) ⬝ᵥ C *ᵥ (M₂ᵀ *ᵥ v) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, mv M₂, dotProduct_comm, ← mv C]
  unfold cov
  simp only [add_mulVec, dotProduct_add]
  rw [f4, ← mulVec_mulVec, ← mulVec_mulVec, mv M₁, ← mulVec_mulVec, ← mulVec_mulVec, mv M₂, ← mulVec_mulVec, ← mulVec_mulVec, mv M₁]
  ring

theorem cov_scalar (A₁ A₂ C : Matrix s s ℝ) (a b : ℝ) :
    cov A₁ A₂ C (a • (1 : Matrix s s ℝ)) (b • (1 : Matrix s s ℝ)) = a ^ 2 • A₁ + b ^ 2 • A₂ + (a * b) • (C + Cᵀ) := by
  unfold cov
  simp only [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, smul_add, sq, mul_comm b a]
  abel

/-- If the difference of two jointly normal vectors has no variance their covariances agree. -/
theorem cov_eq {A₁ A₂ C : Matrix s s ℝ} (s₁ : A₁ᵀ = A₁) (h : ∀ x y : s → ℝ, 0 ≤ x ⬝ᵥ A₁ *ᵥ x + y ⬝ᵥ A₂ *ᵥ y + 2 * (x ⬝ᵥ C *ᵥ y)) (s₂ : A₂ᵀ = A₂)
    (h0 : A₁ + A₂ = C + Cᵀ) : A₁ = C ∧ A₂ = C := by
  have lin : ∀ p q : ℝ, (∀ t : ℝ, 0 ≤ t ^ 2 * p + 2 * t * q) → q = 0 := fun p q h => by
    by_contra hq
    have h1 := h (-q / (|p| + 1))
    have p1 : 0 < |p| + 1 := by positivity
    have e : (-q / (|p| + 1)) ^ 2 * p + 2 * (-q / (|p| + 1)) * q = q ^ 2 / (|p| + 1) * (p / (|p| + 1) - 2) := by
      field_simp
      ring
    rw [e] at h1
    have h2 : p / (|p| + 1) ≤ 1 := by rw [div_le_one p1]; linarith [le_abs_self p]
    have h3 : 0 < q ^ 2 / (|p| + 1) := by positivity
    nlinarith
  have sw : ∀ (M : Matrix s s ℝ) (x y : s → ℝ), x ⬝ᵥ M *ᵥ y = y ⬝ᵥ Mᵀ *ᵥ x := fun M x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  have zero : ∀ x : s → ℝ, x ⬝ᵥ A₁ *ᵥ x + x ⬝ᵥ A₂ *ᵥ x - 2 * (x ⬝ᵥ C *ᵥ x) = 0 := fun x => by
    have : x ⬝ᵥ (A₁ + A₂) *ᵥ x = x ⬝ᵥ (C + Cᵀ) *ᵥ x := by rw [h0]
    rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, ← sw C] at this
    linarith
  have key1 : ∀ x z : s → ℝ, z ⬝ᵥ A₁ *ᵥ x - z ⬝ᵥ C *ᵥ x = 0 := fun x z => by
    refine lin (z ⬝ᵥ A₁ *ᵥ z) _ fun t => ?_
    have h1 := h (x + t • z) (-x)
    simp only [mulVec_add, mulVec_smul, mulVec_neg, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, neg_dotProduct, dotProduct_neg, smul_eq_mul, neg_neg] at h1
    have h2 := zero x
    have h3 : x ⬝ᵥ A₁ *ᵥ z = z ⬝ᵥ A₁ *ᵥ x := by rw [sw, s₁]
    rw [h3] at h1
    nlinarith
  have key2 : ∀ x z : s → ℝ, z ⬝ᵥ A₂ *ᵥ x - x ⬝ᵥ C *ᵥ z = 0 := fun x z => by
    refine lin (z ⬝ᵥ A₂ *ᵥ z) _ fun t => ?_
    have h1 := h (-x) (x + t • z)
    simp only [mulVec_add, mulVec_smul, mulVec_neg, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, neg_dotProduct, dotProduct_neg, smul_eq_mul, neg_neg] at h1
    have h2 := zero x
    have h3 : x ⬝ᵥ A₂ *ᵥ z = z ⬝ᵥ A₂ *ᵥ x := by rw [sw, s₂]
    rw [h3] at h1
    nlinarith
  have ext_of : ∀ M M' : Matrix s s ℝ, (∀ x z : s → ℝ, z ⬝ᵥ M *ᵥ x = z ⬝ᵥ M' *ᵥ x) → M = M' := fun M M' h => by
    ext i j
    have := h (Pi.single j 1) (Pi.single i 1)
    simpa using this
  have e1 : A₁ = C := ext_of _ _ fun x z => sub_eq_zero.1 (key1 x z)
  have e2 : A₂ = Cᵀ := ext_of _ _ fun x z => by rw [← sw C]; exact sub_eq_zero.1 (key2 x z)
  exact ⟨e1, by rw [e2, ← e1, s₁]⟩

end algebra

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η}

/-- The scores of a fit in standard form. -/
def out (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) (r : (κ → ℝ) × Row η κ → κ → ℝ) (ω : (κ → ℝ) × Row η κ) : κ → ℝ :=
  root A *ᵥ ω.1 + Lᵀ *ᵥ ω.2.1 + r (seen A ω)

/-- The pair `(A, L)` admits scores in the target sets `K`. -/
def Meets (ρ : Measure (Row η κ)) (δ : ℝ) (K : κ → Set (κ → ℝ)) (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) : Prop :=
  ∃ r : (κ → ℝ) × Row η κ → κ → ℝ, Fit ρ δ A r ∧ ∀ᵐ ω ∂(base κ ρ), out A L r ω ∈ K ω.2.2

/-- The targets of margins `m`. -/
def wedge (m : κ → κ → ℝ) (l : κ) : Set (κ → ℝ) := {y | Keeps m l y}

theorem passes_iff {m : κ → κ → ℝ} {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ} : Passes ρ δ m A L ↔ Meets ρ δ (wedge m) A L := Iff.rfl

theorem joint_closed {K : κ → Set (κ → ℝ)} (cl : ∀ l, IsClosed (K l)) : IsClosed {p : Row η κ × (κ → ℝ) | p.2 ∈ K p.1.2} := by
  have : {p : Row η κ × (κ → ℝ) | p.2 ∈ K p.1.2} = ⋂ l : κ, ({p | p.1.2 = l}ᶜ ∪ {p | p.2 ∈ K l}) := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
    exact ⟨fun h l => (em (p.1.2 = l)).elim (fun hl => Or.inr (hl ▸ h)) Or.inl, fun h => (h p.1.2).resolve_left fun h => h rfl⟩
  rw [this]
  refine isClosed_iInter fun l => IsClosed.union ?_ ((cl l).preimage continuous_snd)
  exact ((isOpen_discrete {l}).preimage (continuous_snd.comp continuous_fst)).isClosed_compl

/-- Any fit with scores in the targets gives a witness. -/
theorem Fits.meets {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N R : Ω → κ → ℝ} {b : Ω → Row η κ} {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ}
    {K : κ → Set (κ → ℝ)} (cl : ∀ l, IsClosed (K l)) (cv : ∀ l, Convex ℝ (K l))
    (h : Fits ρ δ A P N b R) (hk : ∀ᵐ ω ∂P, N ω + Lᵀ *ᵥ (b ω).1 + R ω ∈ K (b ω).2) : Meets ρ δ K A L := by
  obtain ⟨r, h1, h2, -, -⟩ := h.standard
  refine ⟨r, h1, h2 (fun a => {y | a.1 + Lᵀ *ᵥ a.2.1 + y ∈ K a.2.2}) ?_ (fun a => ?_) (fun a => ?_) hk⟩
  · have c : Continuous fun p : ((κ → ℝ) × Row η κ) × (κ → ℝ) => (p.1.2, p.1.1 + Lᵀ *ᵥ p.1.2.1 + p.2) :=
      (continuous_snd.comp continuous_fst).prodMk (((continuous_fst.comp continuous_fst).add
        (continuous_const.matrix_mulVec (continuous_fst.comp (continuous_snd.comp continuous_fst)))).add continuous_snd)
    exact ((joint_closed cl).preimage c).measurableSet
  · exact (cv a.2.2).affine_preimage (AffineMap.const ℝ (κ → ℝ) (a.1 + Lᵀ *ᵥ a.2.1) + AffineMap.id ℝ (κ → ℝ))
  · exact (cl a.2.2).preimage (continuous_const.add continuous_id)

theorem out_meas {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ} {r : (κ → ℝ) × Row η κ → κ → ℝ} (h : Fit ρ δ A r) : Measurable (out A L r) :=
  (((mulVec_cont _).measurable.comp measurable_fst).add ((mulVec_cont _).measurable.comp (measurable_fst.comp measurable_snd))).add h.2.mR

theorem flat_root {A : Matrix κ κ ℝ} (h : A.PosSemidef) (f : Flat A) : root A *ᵥ 1 = 0 := by
  have := root_len h 1
  rw [show A *ᵥ 1 = 0 from f, dotProduct_zero] at this
  exact dotProduct_self_eq_zero.1 this

/-- **Joining two witnesses.** Nonnegative combinations are witnesses at the same ratio, with a
covariance that is at most the combination of the covariances. -/
theorem Meets.join (δ0 : 0 < δ) {K₁ K₂ K : κ → Set (κ → ℝ)} (cl : ∀ l, IsClosed (K l)) (cv : ∀ l, Convex ℝ (K l)) {A₁ A₂ : Matrix κ κ ℝ} {L₁ L₂ : Matrix η κ ℝ}
    (h₁ : Meets ρ δ K₁ A₁ L₁) (h₂ : Meets ρ δ K₂ A₂ L₂) {a b : ℝ} (hab : a + b = 1)
    (hK : ∀ l, ∀ y₁ ∈ K₁ l, ∀ y₂ ∈ K₂ l, a • y₁ + b • y₂ ∈ K l) (a0 : 0 ≤ a) (b0 : 0 ≤ b) :
    ∃ A, Meets ρ δ K A (a • L₁ + b • L₂) ∧ A.trace ≤ a * A₁.trace + b * A₂.trace := by
  obtain ⟨r₁, g₁, k₁⟩ := h₁
  obtain ⟨r₂, g₂, k₂⟩ := h₂
  obtain ⟨C, z, mz, -, -, h⟩ := couple δ0 g₁ g₂
  have f := h κ (a • 1) (b • 1)
  have g := (h κ 1 ((-1 : ℝ) • 1)).psd.trace_nonneg
  rw [show (1 : Matrix κ κ ℝ) = (1 : ℝ) • 1 by rw [one_smul], smul_smul, cov_scalar] at g
  rw [cov_scalar] at f
  have mp1 : MeasurePreserving (fun ω : Twin κ κ (Row η κ) => (ω.1.1, ω.2)) (twin κ κ ρ) (base κ ρ) := fst_law
  refine ⟨_, f.meets cl cv ?_, ?_⟩
  · filter_upwards [mp1.quasiMeasurePreserving.ae k₁, mz.quasiMeasurePreserving.ae k₂] with ω h1 h2
    have := hK ω.2.2 _ h1 _ h2
    convert this using 1
    unfold out
    simp only [smul_mulVec, one_mulVec, transpose_add, transpose_smul, add_mulVec, smul_add]
    abel
  · simp only [trace_add, trace_smul, trace_transpose, smul_eq_mul] at g ⊢
    have e : b = 1 - a := by linarith
    have ab : 0 ≤ a * b := mul_nonneg a0 b0
    have g' : 0 ≤ A₁.trace + A₂.trace - 2 * C.trace := by linarith
    have := mul_nonneg ab g'
    subst e
    nlinarith

theorem paid_add (a b : ℝ) (L₁ L₂ : Matrix η κ ℝ) : paid o (a • L₁ + b • L₂) = a • paid o L₁ + b • paid o L₂ := by
  ext i j
  simp only [paid, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem sqn_middle {m d : Type} [Fintype m] [Fintype d] (X Y : Matrix m d ℝ) {a b : ℝ} (hab : a + b = 1) :
    sqn (a • X + b • Y) = a * sqn X + b * sqn Y - a * b * sqn (X - Y) := by
  unfold sqn
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : b = 1 - a := by linarith
  subst this
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- **Two coupled fits whose noises agree** have the same covariance and the same displacement, and meet the budget with equality. -/
theorem agree {A₁ A₂ C : Matrix κ κ ℝ} {r₁ r₂ : (κ → ℝ) × Row η κ → κ → ℝ} {z : Twin κ κ (Row η κ) → κ → ℝ} (h₁ : Fit ρ δ A₁ r₁) (h₂ : Fit ρ δ A₂ r₂)
    (cross : ∀ (u v : κ → ℝ), ∫ ω, (u ⬝ᵥ r₁ (seen A₁ (ω.1.1, ω.2))) * (v ⬝ᵥ r₂ (seen A₂ (z ω, ω.2))) ∂(twin κ κ ρ) = δ * (u ⬝ᵥ C *ᵥ v))
    (h : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M₁ : Matrix ι κ ℝ) (M₂ : Matrix ι κ ℝ), Fits ρ δ (cov A₁ A₂ C M₁ M₂) (twin κ κ ρ)
      (fun ω => M₁ *ᵥ (root A₁ *ᵥ ω.1.1) + M₂ *ᵥ (root A₂ *ᵥ z ω)) Prod.snd (fun ω => M₁ *ᵥ r₁ (seen A₁ (ω.1.1, ω.2)) + M₂ *ᵥ r₂ (seen A₂ (z ω, ω.2))))
    (z1 : ((1 : ℝ) ^ 2 • A₁ + (-1 : ℝ) ^ 2 • A₂ + (1 * -1 : ℝ) • (C + Cᵀ)) = 0) :
    A₁ = A₂ ∧ (∀ᵐ ω ∂(base κ ρ), r₁ (seen A₁ ω) = r₂ (seen A₁ ω)) ∧ ∀ u : κ → ℝ, ∫ ω, (u ⬝ᵥ r₁ (seen A₁ ω)) ^ 2 ∂(base κ ρ) = δ * (u ⬝ᵥ A₁ *ᵥ u) := by
  have mp1 : MeasurePreserving (fun ω : Twin κ κ (Row η κ) => (ω.1.1, ω.2)) (twin κ κ ρ) (base κ ρ) := fst_law
  have g := h κ ((1 : ℝ) • 1) ((-1 : ℝ) • 1)
  rw [cov_scalar] at g
  obtain ⟨e1, e2⟩ := cov_eq (A₁ := A₁) (A₂ := A₂) (C := C) (psd_symm h₁.2.psd) (fun x y => by
    have q := quad_nonneg (h Unit (Matrix.of fun _ i => x i) (Matrix.of fun _ i => y i)).psd 1
    have t1 : ∀ x : κ → ℝ, (Matrix.of fun (_ : Unit) i => x i)ᵀ *ᵥ (1 : Unit → ℝ) = x := fun x => by ext i; simp [mulVec, dotProduct]
    rw [cov_quad, t1, t1] at q
    exact q) (psd_symm h₂.2.psd) (by
      have : A₁ + A₂ - (C + Cᵀ) = 0 := by rw [← z1]; module
      exact sub_eq_zero.1 this)
  have e3 : A₁ = A₂ := e1.trans e2.symm
  rw [z1] at g
  -- the displacements agree
  have dR : ∀ᵐ ω ∂(twin κ κ ρ), r₁ (seen A₁ (ω.1.1, ω.2)) = r₂ (seen A₂ (z ω, ω.2)) := by
    have : ∀ i, ∀ᵐ ω ∂(twin κ κ ρ), r₁ (seen A₁ (ω.1.1, ω.2)) i = r₂ (seen A₂ (z ω, ω.2)) i := fun i => by
      have b := g.budget (Pi.single i 1)
      rw [zero_mulVec, dotProduct_zero, mul_zero] at b
      simp only [single_one_dotProduct] at b
      have i1 := (memLp_pi_iff.1 g.sq i).integrable_sq
      have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) i1).1 (le_antisymm b (integral_nonneg fun _ => sq_nonneg _))
      refine this.mono fun ω hω => ?_
      have hω := pow_eq_zero_iff two_ne_zero |>.1 hω
      simp only [smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hω
      linarith
    exact (ae_all_iff.2 this).mono fun ω h => funext h
  -- the noises agree
  have dN : ∀ᵐ ω ∂(twin κ κ ρ), root A₁ *ᵥ ω.1.1 = root A₂ *ᵥ z ω := by
    have mp3 := g.seen_law
    have k : ∀ᵐ a ∂((gauss (0 : Matrix κ κ ℝ)).prod ρ), a.1 = 0 := by
      have mp4 := MNL.seen_law ρ (0 : Matrix κ κ ℝ)
      rw [← mp4.map_eq]
      refine (ae_map_iff mp4.measurable.aemeasurable (measurable_fst (measurableSet_singleton 0))).2 (Eventually.of_forall fun ω => ?_)
      have := root_len (A := (0 : Matrix κ κ ℝ)) PosSemidef.zero ω.1
      rw [zero_mulVec, dotProduct_zero] at this
      exact dotProduct_self_eq_zero.1 this
    refine (mp3.quasiMeasurePreserving.ae k).mono fun ω hω => ?_
    have hω : ((1 : ℝ) • (1 : Matrix κ κ ℝ)) *ᵥ (root A₁ *ᵥ ω.1.1) + ((-1 : ℝ) • (1 : Matrix κ κ ℝ)) *ᵥ (root A₂ *ᵥ z ω) = 0 := hω
    have e : root A₁ *ᵥ ω.1.1 - root A₂ *ᵥ z ω = ((1 : ℝ) • (1 : Matrix κ κ ℝ)) *ᵥ (root A₁ *ᵥ ω.1.1) + ((-1 : ℝ) • (1 : Matrix κ κ ℝ)) *ᵥ (root A₂ *ᵥ z ω) := by
      rw [smul_mulVec, smul_mulVec, one_mulVec, one_mulVec, one_smul, neg_one_smul, sub_eq_add_neg]
    exact eq_of_sub_eq_zero (e.trans hω)
  refine ⟨e3, ?_, fun u => ?_⟩
  · have k : ∀ᵐ ω ∂(twin κ κ ρ), r₁ (seen A₁ (ω.1.1, ω.2)) = r₂ (seen A₁ (ω.1.1, ω.2)) := by
      filter_upwards [dR, dN] with ω h1 h2
      rw [h1]
      unfold seen
      rw [← h2]
    have mq : Measurable (seen A₁ : (κ → ℝ) × Row η κ → (κ → ℝ) × Row η κ) := (MNL.seen_law ρ A₁).measurable
    have ms : MeasurableSet {ω : (κ → ℝ) × Row η κ | r₁ (seen A₁ ω) = r₂ (seen A₁ ω)} := measurableSet_eq_fun (h₁.1.comp mq) (h₂.1.comp mq)
    rw [← mp1.map_eq]
    exact (ae_map_iff mp1.measurable.aemeasurable ms).2 k
  · have c := cross u u
    rw [← e1] at c
    rw [← c, ← moved mp1 (dot_memLp h₁.2.sq u)]
    refine integral_congr_ae (dR.mono fun ω hω => ?_)
    change (u ⬝ᵥ r₁ (seen A₁ (ω.1.1, ω.2))) ^ 2 = (u ⬝ᵥ r₁ (seen A₁ (ω.1.1, ω.2))) * (u ⬝ᵥ r₂ (seen A₂ (z ω, ω.2)))
    rw [← hω, sq]

/-- **Uniqueness.** Two optimal fits agree up to a free intercept and meet the budget with equality. -/
theorem same (δ0 : 0 < δ) {K : κ → Set (κ → ℝ)} (cl : ∀ l, IsClosed (K l)) (cv : ∀ l, Convex ℝ (K l)) {v : ℝ}
    (opt : ∀ A L, Meets ρ δ K A L → v ≤ cost o A L) {A₁ A₂ : Matrix κ κ ℝ} {L₁ L₂ : Matrix η κ ℝ} {r₁ r₂ : (κ → ℝ) × Row η κ → κ → ℝ}
    (h₁ : Fit ρ δ A₁ r₁) (h₂ : Fit ρ δ A₂ r₂) (k₁ : ∀ᵐ ω ∂(base κ ρ), out A₁ L₁ r₁ ω ∈ K ω.2.2) (k₂ : ∀ᵐ ω ∂(base κ ρ), out A₂ L₂ r₂ ω ∈ K ω.2.2)
    (c₁ : cost o A₁ L₁ ≤ v) (c₂ : cost o A₂ L₂ ≤ v) :
    A₁ = A₂ ∧ paid o L₁ = paid o L₂ ∧ (∀ᵐ ω ∂(base κ ρ), r₁ (seen A₁ ω) = r₂ (seen A₁ ω)) ∧
      ∀ u : κ → ℝ, ∫ ω, (u ⬝ᵥ r₁ (seen A₁ ω)) ^ 2 ∂(base κ ρ) = δ * (u ⬝ᵥ A₁ *ᵥ u) := by
  obtain ⟨C, z, mz, -, cross, h⟩ := couple δ0 h₁ h₂
  have mp1 : MeasurePreserving (fun ω : Twin κ κ (Row η κ) => (ω.1.1, ω.2)) (twin κ κ ρ) (base κ ρ) := fst_law
  have f := h κ ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1)
  have g := h κ ((1 : ℝ) • 1) ((-1 : ℝ) • 1)
  rw [cov_scalar] at f g
  have mid : Meets ρ δ K ((1 / 2 : ℝ) ^ 2 • A₁ + (1 / 2 : ℝ) ^ 2 • A₂ + (1 / 2 * (1 / 2) : ℝ) • (C + Cᵀ)) ((1 / 2 : ℝ) • L₁ + (1 / 2 : ℝ) • L₂) := by
    refine f.meets cl cv ?_
    filter_upwards [mp1.quasiMeasurePreserving.ae k₁, mz.quasiMeasurePreserving.ae k₂] with ω h1 h2
    have := cv ω.2.2 h1 h2 (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    convert this using 1
    unfold out
    simp only [smul_mulVec, one_mulVec, transpose_add, transpose_smul, add_mulVec, smul_add]
    abel
  have c3 := opt _ _ mid
  have trD := g.psd.trace_nonneg
  have pD := sqn_nonneg (paid o L₁ - paid o L₂)
  unfold cost pen at c₁ c₂ c3
  rw [paid_add, sqn_middle _ _ (by norm_num)] at c3
  simp only [trace_add, trace_smul, trace_transpose, smul_eq_mul] at c3 trD
  have z1 : ((1 : ℝ) ^ 2 • A₁ + (-1 : ℝ) ^ 2 • A₂ + (1 * -1 : ℝ) • (C + Cᵀ)) = 0 := by
    refine g.psd.trace_eq_zero_iff.1 ?_
    simp only [trace_add, trace_smul, trace_transpose, smul_eq_mul]
    linarith
  have z2 : sqn (paid o L₁ - paid o L₂) = 0 := by linarith
  have z3 : paid o L₁ = paid o L₂ := by
    ext i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg ((paid o L₁ - paid o L₂) i j)).1 z2 i (Finset.mem_univ i)
    have h2 := pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ((paid o L₁ - paid o L₂) i j)).1 h1 j (Finset.mem_univ j))
    exact sub_eq_zero.1 h2
  obtain ⟨e1, e2, e3⟩ := agree h₁ h₂ cross h z1
  exact ⟨e1, z3, e2, e3⟩

/-- **A fit with extra randomness whose standard form saturates the budget** has no extra randomness. -/
theorem carry {A₁ : Matrix κ κ ℝ} {r₁ r₂ : (κ → ℝ) × Row η κ → κ → ℝ} (h₁ : Fit ρ δ A₁ r₁) (g1 : Fit ρ δ A₁ r₂)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N R : Ω → κ → ℝ} {b : Ω → Row η κ} (h : Fits ρ δ A₁ P N b R)
    (g3 : ∀ v : κ → ℝ, ∫ ω, (v ⬝ᵥ R ω) ^ 2 ∂P = ∫ ω, (v ⬝ᵥ r₂ (seen A₁ ω)) ^ 2 ∂(base κ ρ) + ∫ ω, (v ⬝ᵥ (R ω - r₂ (N ω, b ω))) ^ 2 ∂P)
    (e3 : ∀ᵐ ω ∂(base κ ρ), r₁ (seen A₁ ω) = r₂ (seen A₁ ω)) (e4 : ∀ u : κ → ℝ, ∫ ω, (u ⬝ᵥ r₁ (seen A₁ ω)) ^ 2 ∂(base κ ρ) = δ * (u ⬝ᵥ A₁ *ᵥ u)) :
    (∀ᵐ ω ∂P, R ω = r₁ (N ω, b ω)) ∧ ∀ u : κ → ℝ, ∫ ω, (u ⬝ᵥ R ω) ^ 2 ∂P = δ * (u ⬝ᵥ A₁ *ᵥ u) := by
  have sat : ∀ u : κ → ℝ, ∫ ω, (u ⬝ᵥ r₂ (seen A₁ ω)) ^ 2 ∂(base κ ρ) = δ * (u ⬝ᵥ A₁ *ᵥ u) := fun u => by
    rw [← e4 u]
    exact integral_congr_ae (e3.mono fun ω hω => by change (u ⬝ᵥ r₂ (seen A₁ ω)) ^ 2 = (u ⬝ᵥ r₁ (seen A₁ ω)) ^ 2; rw [hω])
  have m1 : MemLp (fun ω => r₂ (N ω, b ω)) 2 P := by
    have mp := MNL.seen_law ρ A₁
    have q : MemLp r₂ 2 ((gauss A₁).prod ρ) := by
      rw [← mp.map_eq]
      exact (memLp_map_measure_iff g1.1.aestronglyMeasurable mp.measurable.aemeasurable).2 g1.2.sq
    exact q.comp_measurePreserving h.seen_law
  have res : ∀ u : κ → ℝ, ∫ ω, (u ⬝ᵥ (R ω - r₂ (N ω, b ω))) ^ 2 ∂P = 0 := fun u => by
    have h1 := g3 u
    have h2 := h.budget u
    rw [sat] at h1
    exact le_antisymm (by linarith) (integral_nonneg fun _ => sq_nonneg _)
  have R1 : ∀ᵐ ω ∂P, R ω = r₂ (N ω, b ω) := by
    have : ∀ i, ∀ᵐ ω ∂P, R ω i = r₂ (N ω, b ω) i := fun i => by
      have b0 := res (Pi.single i 1)
      simp only [single_one_dotProduct] at b0
      have i1 : Integrable (fun ω => (R ω - r₂ (N ω, b ω)) i ^ 2) P := (memLp_pi_iff.1 (h.sq.sub m1) i).integrable_sq
      exact ((integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) i1).1 b0).mono fun ω hω => sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hω)
    exact (ae_all_iff.2 this).mono fun ω h => funext h
  have R2 : ∀ᵐ ω ∂P, r₁ (N ω, b ω) = r₂ (N ω, b ω) := by
    have mp := MNL.seen_law ρ A₁
    have ms : MeasurableSet {a : (κ → ℝ) × Row η κ | r₁ a = r₂ a} := measurableSet_eq_fun h₁.1 g1.1
    have q : ∀ᵐ a ∂((gauss A₁).prod ρ), r₁ a = r₂ a := by
      rw [← mp.map_eq]
      exact (ae_map_iff mp.measurable.aemeasurable ms).2 e3
    exact h.seen_law.quasiMeasurePreserving.ae q
  refine ⟨?_, fun u => ?_⟩
  · filter_upwards [R1, R2] with ω h1 h2
    rw [h1, h2]
  · rw [g3 u, sat, res, add_zero]

/-- **Uniqueness with extra randomness.** Any fit on any probability space that meets the targets at
the least cost has the same parameters, and its displacement is the same function of noise and row. -/
theorem same_fits (δ0 : 0 < δ) {K : κ → Set (κ → ℝ)} (cl : ∀ l, IsClosed (K l)) (cv : ∀ l, Convex ℝ (K l)) {v : ℝ}
    (opt : ∀ A L, Meets ρ δ K A L → v ≤ cost o A L) {A₁ A₂ : Matrix κ κ ℝ} {L₁ L₂ : Matrix η κ ℝ} {r₁ : (κ → ℝ) × Row η κ → κ → ℝ}
    (h₁ : Fit ρ δ A₁ r₁) (k₁ : ∀ᵐ ω ∂(base κ ρ), out A₁ L₁ r₁ ω ∈ K ω.2.2) (c₁ : cost o A₁ L₁ ≤ v)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N R : Ω → κ → ℝ} {b : Ω → Row η κ}
    (h : Fits ρ δ A₂ P N b R) (k : ∀ᵐ ω ∂P, N ω + L₂ᵀ *ᵥ (b ω).1 + R ω ∈ K (b ω).2) (c₂ : cost o A₂ L₂ ≤ v) :
    A₂ = A₁ ∧ paid o L₂ = paid o L₁ ∧ (∀ᵐ ω ∂P, R ω = r₁ (N ω, b ω)) ∧ ∀ u : κ → ℝ, ∫ ω, (u ⬝ᵥ R ω) ^ 2 ∂P = δ * (u ⬝ᵥ A₂ *ᵥ u) := by
  obtain ⟨r₂, g1, g2, -, g3⟩ := h.standard
  have k₂ : ∀ᵐ ω ∂(base κ ρ), out A₂ L₂ r₂ ω ∈ K ω.2.2 := by
    refine g2 (fun a => {y | a.1 + L₂ᵀ *ᵥ a.2.1 + y ∈ K a.2.2}) ?_ (fun a => ?_) (fun a => ?_) k
    · have c : Continuous fun p : ((κ → ℝ) × Row η κ) × (κ → ℝ) => (p.1.2, p.1.1 + L₂ᵀ *ᵥ p.1.2.1 + p.2) :=
        (continuous_snd.comp continuous_fst).prodMk (((continuous_fst.comp continuous_fst).add
          (continuous_const.matrix_mulVec (continuous_fst.comp (continuous_snd.comp continuous_fst)))).add continuous_snd)
      exact ((joint_closed cl).preimage c).measurableSet
    · exact (cv a.2.2).affine_preimage (AffineMap.const ℝ (κ → ℝ) (a.1 + L₂ᵀ *ᵥ a.2.1) + AffineMap.id ℝ (κ → ℝ))
    · exact (cl a.2.2).preimage (continuous_const.add continuous_id)
  obtain ⟨e1, e2, e3, e4⟩ := same δ0 cl cv opt h₁ g1 k₁ k₂ c₁ c₂
  subst e1
  exact ⟨rfl, e2.symm, carry h₁ g1 h g3 e3 e4⟩

section centering

/-- Targets that depend on the gaps only. -/
def Gappy (K : κ → Set (κ → ℝ)) : Prop := ∀ l y y', (∀ i j, y i - y j = y' i - y' j) → y ∈ K l → y' ∈ K l

theorem cent_gap (y : κ → ℝ) (i j : κ) : (cent κ *ᵥ y) i - (cent κ *ᵥ y) j = y i - y j := by
  unfold cent
  rw [sub_mulVec, one_mulVec]
  simp [mulVec, dotProduct]

theorem sqn_cent {ι : Type} [Fintype ι] [Nonempty κ] (X : Matrix ι κ ℝ) : sqn (X * cent κ) ≤ sqn X := by
  have c0 : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  unfold sqn
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [mul_cent]
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ k, X i k := ⟨_, rfl⟩
  rw [← hS]
  have e : ∑ j, (X i j - S * (Fintype.card κ : ℝ)⁻¹) ^ 2 = ∑ j, X i j ^ 2 - S ^ 2 * (Fintype.card κ : ℝ)⁻¹ := by
    have : ∀ j, (X i j - S * (Fintype.card κ : ℝ)⁻¹) ^ 2 = X i j ^ 2 - 2 * (S * (Fintype.card κ : ℝ)⁻¹) * X i j + (S * (Fintype.card κ : ℝ)⁻¹) ^ 2 := fun j => by ring
    simp only [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hS, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  rw [e]
  have : 0 ≤ S ^ 2 * (Fintype.card κ : ℝ)⁻¹ := by positivity
  linarith

theorem paid_cent (L : Matrix η κ ℝ) : paid o (L * cent κ) = paid o L * cent κ := by
  ext i j
  rw [mul_cent]
  simp only [paid, Matrix.of_apply, mul_cent]
  split_ifs <;> simp

/-- **Centering.** Witnesses for targets that depend on gaps may be centered at no cost. -/
theorem Meets.center {K : κ → Set (κ → ℝ)} (cl : ∀ l, IsClosed (K l)) (cv : ∀ l, Convex ℝ (K l)) (hK : Gappy K) {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ} (h : Meets ρ δ K A L) :
    ∃ A' L', Flat A' ∧ Flat L' ∧ Meets ρ δ K A' L' ∧ cost o A' L' ≤ cost o A L := by
  have ne : Nonempty κ := by
    obtain ⟨b⟩ := nonempty_of_isProbabilityMeasure ρ
    exact ⟨b.2⟩
  have cs : (cent κ)ᵀ = cent κ := by
    unfold cent
    rw [transpose_sub, transpose_one]
    rfl
  have cc : cent κ *ᵥ 1 = 0 := cent_flat
  obtain ⟨r, h1, h2⟩ := h
  have f := h1.2.push (cent κ)
  refine ⟨cent κ * A * (cent κ)ᵀ, L * cent κ, ?_, ?_, f.meets cl cv (h2.mono fun ω hω => ?_), ?_⟩
  · unfold Flat
    rw [cs, ← mulVec_mulVec, cc, mulVec_zero]
  · unfold Flat
    rw [← mulVec_mulVec, cc, mulVec_zero]
  · refine hK _ _ _ (fun i j => ?_) hω
    rw [← cent_gap (out A L r ω) i j]
    unfold out
    simp only [mulVec_add, transpose_mul, cs, mulVec_mulVec]
  · unfold cost pen
    rw [paid_cent]
    refine add_le_add ?_ (sqn_cent _)
    rw [← entry_sum A h1.2.psd, cs]
    have e : (cent κ * A * cent κ).trace = sqn (root A * cent κ) := by
      rw [sqn_trace, transpose_mul, cs, root_symm, Matrix.mul_assoc (cent κ) (root A), ← Matrix.mul_assoc (root A), root_sq h1.2.psd, Matrix.mul_assoc]
    rw [e]
    exact sqn_cent _

end centering

end MNL
