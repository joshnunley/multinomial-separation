import Root
import Weak
import Mean
import Access.Sums

/-! **Population fits.** A fit consists of a noise covariance `A` and a displacement `R` whose second
moment is at most `δ A`. The noise is independent of the row `b`, which carries the marks and the
label. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

/-- The square length of a vector. -/
def len {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ := v ⬝ᵥ v

theorem len_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ len v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem mulVec_cont {ι τ : Type*} [Fintype τ] (S : Matrix ι τ ℝ) : Continuous fun z : τ → ℝ => S *ᵥ z :=
  continuous_const.matrix_mulVec continuous_id

theorem dot_cont_right {ι : Type*} [Fintype ι] (v : ι → ℝ) : Continuous fun y : ι → ℝ => v ⬝ᵥ y := by
  unfold dotProduct; fun_prop

theorem image_char {κ α : Type*} [Fintype κ] [Fintype α] (K : Matrix κ α ℝ) (t : κ → ℝ) :
    ∫ x, Complex.exp ((x ⬝ᵥ t : ℝ) * Complex.I) ∂((gv α).map fun z => K *ᵥ z) =
      Complex.exp (-((t ⬝ᵥ (K * Kᵀ) *ᵥ t : ℝ) : ℂ) / 2) := by
  rw [integral_map (mulVec_cont K).measurable.aemeasurable (continuous_vec_char t).aestronglyMeasurable]
  have e : ∀ x : α → ℝ, (K *ᵥ x) ⬝ᵥ t = x ⬝ᵥ (Kᵀ *ᵥ t) := fun x => by
    rw [dotProduct_mulVec, vecMul_transpose]
  simp_rw [e, char_gv]
  rw [← mulVec_mulVec, dotProduct_mulVec t, ← mulVec_transpose]

/-- Two linear images of standard normal vectors with the same covariance have the same law. -/
theorem image_law {κ ι τ : Type*} [Fintype κ] [Fintype ι] [Fintype τ] (M : Matrix κ ι ℝ) (M' : Matrix κ τ ℝ)
    (h : M * Mᵀ = M' * M'ᵀ) : (gv ι).map (fun z => M *ᵥ z) = (gv τ).map fun z => M' *ᵥ z := by
  have p1 : IsProbabilityMeasure ((gv ι).map fun z => M *ᵥ z) :=
    Measure.isProbabilityMeasure_map (mulVec_cont M).measurable.aemeasurable
  have p2 : IsProbabilityMeasure ((gv τ).map fun z => M' *ᵥ z) :=
    Measure.isProbabilityMeasure_map (mulVec_cont M').measurable.aemeasurable
  refine ext_vec fun t => ?_
  rw [image_char, image_char, h]

variable {s B : Type} [Fintype s] [DecidableEq s] [MeasurableSpace B]

/-- The positive semidefinite root. -/
def root (A : Matrix s s ℝ) : Matrix s s ℝ := CFC.sqrt A

theorem root_psd (A : Matrix s s ℝ) : (root A).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

theorem root_symm (A : Matrix s s ℝ) : (root A)ᵀ = root A := psd_symm (root_psd A)

theorem root_sq {A : Matrix s s ℝ} (h : A.PosSemidef) : root A * root A = A :=
  CFC.sqrt_mul_sqrt_self _ (nonneg_iff_posSemidef.mpr h)

theorem root_gram {A : Matrix s s ℝ} (h : A.PosSemidef) : root A * (root A)ᵀ = A := by rw [root_symm, root_sq h]

theorem root_len {A : Matrix s s ℝ} (h : A.PosSemidef) (v : s → ℝ) : len (root A *ᵥ v) = v ⬝ᵥ A *ᵥ v := by
  unfold len
  rw [dotProduct_mulVec, vecMul_mulVec, root_symm, root_sq h, dotProduct_mulVec, dotProduct_comm]

/-- The centered normal law with covariance `A`. -/
def gauss (A : Matrix s s ℝ) : Measure (s → ℝ) := (gv s).map fun z => root A *ᵥ z

instance (A : Matrix s s ℝ) : IsProbabilityMeasure (gauss A) :=
  Measure.isProbabilityMeasure_map (mulVec_cont _).measurable.aemeasurable

/-- A linear image of a standard normal vector is normal. -/
theorem image_normal {ι : Type*} [Fintype ι] {A : Matrix s s ℝ} (h : A.PosSemidef) (M : Matrix s ι ℝ)
    (e : M * Mᵀ = A) : (gv ι).map (fun z => M *ᵥ z) = gauss A :=
  image_law M (root A) (by rw [e, root_gram h])

/-- A fit on a probability space with noise `N`, row `b` and displacement `R`. -/
structure Fits (ρ : Measure B) (δ : ℝ) (A : Matrix s s ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : Ω → s → ℝ) (b : Ω → B) (R : Ω → s → ℝ) : Prop where
  psd : A.PosSemidef
  mN : Measurable N
  mb : Measurable b
  mR : Measurable R
  law : P.map (fun ω => (N ω, b ω)) = (gauss A).prod ρ
  sq : MemLp R 2 P
  budget : ∀ v : s → ℝ, ∫ ω, (v ⬝ᵥ R ω) ^ 2 ∂P ≤ δ * (v ⬝ᵥ A *ᵥ v)

/-- The standard probability space of a fit. -/
def base (s : Type) [Fintype s] (ρ : Measure B) : Measure ((s → ℝ) × B) := (gv s).prod ρ

instance (ρ : Measure B) [IsProbabilityMeasure ρ] : IsProbabilityMeasure (base s ρ) := by
  unfold base; infer_instance

/-- The noise and the row on the standard space. -/
def seen (A : Matrix s s ℝ) (ω : (s → ℝ) × B) : (s → ℝ) × B := (root A *ᵥ ω.1, ω.2)

/-- A fit in standard form: its displacement is a function `r` of the noise and the row. -/
def Fit (ρ : Measure B) (δ : ℝ) (A : Matrix s s ℝ) (r : (s → ℝ) × B → s → ℝ) : Prop :=
  Measurable r ∧ Fits ρ δ A (base s ρ) (fun ω => root A *ᵥ ω.1) Prod.snd (fun ω => r (seen A ω))

variable {ρ : Measure B} [IsProbabilityMeasure ρ] {δ : ℝ} {A : Matrix s s ℝ}

theorem seen_law (ρ : Measure B) [IsProbabilityMeasure ρ] (A : Matrix s s ℝ) :
    MeasurePreserving (seen A) (base s ρ) ((gauss A).prod ρ) := by
  refine ⟨((mulVec_cont _).measurable.comp measurable_fst).prodMk measurable_snd, ?_⟩
  have h := Measure.map_prod_map (gv s) ρ (mulVec_cont (root A)).measurable measurable_id
  rw [Measure.map_id] at h
  exact h.symm

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → s → ℝ} {b : Ω → B}
  {R : Ω → s → ℝ}

theorem Fits.seen_law (h : Fits ρ δ A P N b R) :
    MeasurePreserving (fun ω => (N ω, b ω)) P ((gauss A).prod ρ) := ⟨h.mN.prodMk h.mb, h.law⟩

/-- **Every fit has a standard form.** Its displacement is a function `r` of the noise and the row.
It meets every closed convex row constraint that the given fit meets, does not increase a convex row
loss, and its second moment is smaller by the variance that was removed. -/
theorem Fits.standard (h : Fits ρ δ A P N b R) :
    ∃ r : (s → ℝ) × B → s → ℝ, Fit ρ δ A r ∧
      (∀ C : (s → ℝ) × B → Set (s → ℝ), MeasurableSet {p : ((s → ℝ) × B) × (s → ℝ) | p.2 ∈ C p.1} →
        (∀ a, Convex ℝ (C a)) → (∀ a, IsClosed (C a)) → (∀ᵐ ω ∂P, R ω ∈ C (N ω, b ω)) →
        ∀ᵐ ω ∂(base s ρ), r (seen A ω) ∈ C (seen A ω)) ∧
      (∀ φ : (s → ℝ) × B → (s → ℝ) → ℝ, Measurable (Function.uncurry φ) → (∀ a, ConvexOn ℝ univ (φ a)) →
        (∀ a, Continuous (φ a)) → Integrable (fun ω => φ (N ω, b ω) (R ω)) P →
        Integrable (fun ω => φ (seen A ω) (r (seen A ω))) (base s ρ) →
        ∫ ω, φ (seen A ω) (r (seen A ω)) ∂(base s ρ) ≤ ∫ ω, φ (N ω, b ω) (R ω) ∂P) ∧
      ∀ v : s → ℝ, ∫ ω, (v ⬝ᵥ R ω) ^ 2 ∂P = ∫ ω, (v ⬝ᵥ r (seen A ω)) ^ 2 ∂(base s ρ) +
        ∫ ω, (v ⬝ᵥ (R ω - r (N ω, b ω))) ^ 2 ∂P := by
  obtain ⟨r, mr, r2, rC, rφ, rv⟩ := average h.seen_law.measurable h.mR h.sq
  rw [h.law] at r2 rC rφ rv
  have mp := MNL.seen_law ρ A
  have back : ∀ {f : (s → ℝ) × B → ℝ}, Measurable f → ∫ ω, f (seen A ω) ∂(base s ρ) = ∫ a, f a ∂((gauss A).prod ρ) :=
    fun {f} mf => by rw [← mp.map_eq, integral_map mp.measurable.aemeasurable mf.aestronglyMeasurable]
  have q2 : ∀ v : s → ℝ, ∫ ω, (v ⬝ᵥ R ω) ^ 2 ∂P = ∫ ω, (v ⬝ᵥ r (seen A ω)) ^ 2 ∂(base s ρ) +
        ∫ ω, (v ⬝ᵥ (R ω - r (N ω, b ω))) ^ 2 ∂P := fun v => by
    rw [rv v, back (f := fun a => (v ⬝ᵥ r a) ^ 2) (((dot_cont_right v).measurable.comp mr).pow_const 2)]
  refine ⟨r, ⟨mr, h.psd, (mulVec_cont _).measurable.comp measurable_fst, measurable_snd, mr.comp mp.measurable, mp.map_eq,
    r2.comp_measurePreserving mp, fun v => ?_⟩, fun C mC cC kC hC => ?_, fun φ mφ cφ kφ h1 h2 => ?_, q2⟩
  · refine le_trans ?_ (h.budget v)
    rw [q2 v]
    have : 0 ≤ ∫ ω, (v ⬝ᵥ (R ω - r (N ω, b ω))) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
    linarith
  · exact mp.quasiMeasurePreserving.ae (rC C mC cC kC hC)
  · have mr' : Measurable fun a => φ a (r a) := mφ.comp (measurable_id.prodMk mr)
    rw [back mr']
    exact rφ φ mφ cφ kφ h1 ((mp.integrable_comp mr'.aestronglyMeasurable).1 h2)

end MNL
