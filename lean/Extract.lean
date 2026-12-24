import Moment
import Couple
import Access.Shade
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! **Limits of approximate fits.** Rows that are nearly normal noise, marks and a displacement within
the budget have a subsequence whose joint law tends to that of a population fit. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

/-- The marks and the label of one row. -/
abbrev Row (η κ : Type) := (η → ℝ) × κ

variable {s η κ : Type} [Fintype s] [DecidableEq s] [Fintype η] [Fintype κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]

instance : PolishSpace κ := inferInstance
instance : PolishSpace (Row η κ) := inferInstance

/-- Noise coordinates, a row, and a displacement. -/
abbrev Tri (s η κ : Type) := ((s → ℝ) × Row η κ) × (s → ℝ)

/-- The score. -/
def full (A : Matrix s s ℝ) (L : Matrix η s ℝ) (x : Tri s η κ) : s → ℝ := root A *ᵥ x.1.1 + Lᵀ *ᵥ x.1.2.1 + x.2

theorem full_cont (A : Matrix s s ℝ) (L : Matrix η s ℝ) : Continuous (full (κ := κ) A L) :=
  (((mulVec_cont _).comp (continuous_fst.comp continuous_fst)).add
    ((mulVec_cont _).comp (continuous_fst.comp (continuous_snd.comp continuous_fst)))).add continuous_snd

/-- Approximate fits along a sequence of probability spaces. -/
structure Approach (ρ : Measure (Row η κ)) [IsProbabilityMeasure ρ] (δ : ℝ) (A : Matrix s s ℝ) (L : Matrix η s ℝ) {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (x : ∀ n, Ω n → Tri s η κ) (Y : ∀ n, Ω n → s → ℝ) : Prop where
  psd : A.PosSemidef
  mx : ∀ n, Measurable (x n)
  mY : ∀ n, Measurable (Y n)
  law : Tendsto (fun n => lawOf (P n) (measurable_fst.comp (mx n))) atTop (𝓝 (⟨base s ρ, inferInstance⟩ : ProbabilityMeasure ((s → ℝ) × Row η κ)))
  z2 : ∀ n, MemLp (fun ω => (x n ω).1.1) 2 (P n)
  t2 : ∀ n, MemLp (fun ω => (x n ω).1.2.1) 2 (P n)
  d2 : ∀ n, MemLp (fun ω => (x n ω).2) 2 (P n)
  y2 : ∀ n, MemLp (Y n) 2 (P n)
  marks : MemLp (fun b : Row η κ => b.1) 2 ρ
  zlim : ∀ i, Tendsto (fun n => ∫ ω, (x n ω).1.1 i ^ 2 ∂(P n)) atTop (𝓝 (∫ z, z i ^ 2 ∂(gv s)))
  tlim : ∀ j, Tendsto (fun n => ∫ ω, (x n ω).1.2.1 j ^ 2 ∂(P n)) atTop (𝓝 (∫ b, b.1 j ^ 2 ∂ρ))
  budget : ∀ v : s → ℝ, ∃ β : ℕ → ℝ, (∀ n, ∫ ω, (v ⬝ᵥ (x n ω).2) ^ 2 ∂(P n) ≤ β n) ∧ Tendsto β atTop (𝓝 (δ * (v ⬝ᵥ A *ᵥ v)))
  near : ∀ i, Tendsto (fun n => ∫ ω, (Y n ω i - full A L (x n ω) i) ^ 2 ∂(P n)) atTop (𝓝 0)

variable {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {A : Matrix s s ℝ} {L : Matrix η s ℝ}
  {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {x : ∀ n, Ω n → Tri s η κ} {Y : ∀ n, Ω n → s → ℝ}

theorem compact_level (c : ℝ) : IsCompact {x : Tri s η κ | len x.1.1 + len x.1.2.1 + len x.2 ≤ c} := by
  have box : ∀ {ι : Type} [Fintype ι], IsCompact (Set.pi univ fun _ : ι => Icc (-√c) √c) := fun {ι} _ =>
    isCompact_univ_pi fun _ => isCompact_Icc
  have k : IsCompact (((Set.pi univ fun _ : s => Icc (-√c) √c) ×ˢ ((Set.pi univ fun _ : η => Icc (-√c) √c) ×ˢ (univ : Set κ))) ×ˢ
      (Set.pi univ fun _ : s => Icc (-√c) √c)) := (box.prod (box.prod isCompact_univ)).prod box
  have cl : ∀ {ι : Type} [Fintype ι], Continuous fun v : ι → ℝ => len v := fun {ι} _ => by unfold len dotProduct; fun_prop
  refine k.of_isClosed_subset (isClosed_le (((cl.comp (continuous_fst.comp continuous_fst)).add
    (cl.comp (continuous_fst.comp (continuous_snd.comp continuous_fst)))).add (cl.comp continuous_snd)) continuous_const) ?_
  have b : ∀ {ι : Type} [Fintype ι] (v : ι → ℝ), len v ≤ c → v ∈ Set.pi univ fun _ : ι => Icc (-√c) √c := fun v hv i _ => by
    refine abs_le.1 (Real.abs_le_sqrt (le_trans ?_ hv))
    rw [sq]
    exact Finset.single_le_sum (f := fun i => v i * v i) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  rintro ⟨⟨z, t, l⟩, r⟩ h
  have h : len z + len t + len r ≤ c := h
  have := len_nonneg z; have := len_nonneg t; have := len_nonneg r
  exact ⟨⟨b z (by linarith), b t (by linarith), mem_univ _⟩, b r (by linarith)⟩

theorem len_int {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ι → ℝ} (h : MemLp f 2 μ) :
    Integrable (fun ω => len (f ω)) μ ∧ ∫ ω, len (f ω) ∂μ = ∑ i, ∫ ω, f ω i ^ 2 ∂μ := by
  have e : ∀ ω, len (f ω) = ∑ i, f ω i ^ 2 := fun ω => Finset.sum_congr rfl fun i _ => by ring
  have i : ∀ i, Integrable (fun ω => f ω i ^ 2) μ := fun i => (memLp_pi_iff.1 h i).integrable_sq
  simp only [e]
  exact ⟨integrable_finsetSum _ fun j _ => i j, integral_finsetSum _ fun j _ => i j⟩

/-- **Approximate fits have a limit.** -/
theorem Approach.limit (h : Approach ρ δ A L P x Y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ π : ProbabilityMeasure (Tri s η κ),
      Fits ρ δ A (π : Measure (Tri s η κ)) (fun x => root A *ᵥ x.1.1) (fun x => x.1.2) (fun x => x.2) ∧
      Tendsto (fun n => lawOf (P (φ n)) (((measurable_snd.comp measurable_fst).comp (h.mx (φ n))).prodMk (h.mY (φ n)))) atTop
        (𝓝 (lawOf (π : Measure (Tri s η κ)) ((measurable_snd.comp measurable_fst).prodMk (full_cont A L).measurable))) ∧
      ((∀ v : s → ℝ, δ * (v ⬝ᵥ A *ᵥ v) ≤ ∫ x, (v ⬝ᵥ x.2) ^ 2 ∂(π : Measure (Tri s η κ))) →
        ∀ i, Tendsto (fun n => ∫ ω, Y (φ n) ω i ^ 2 ∂(P (φ n))) atTop (𝓝 (∫ x, full A L x i ^ 2 ∂(π : Measure (Tri s η κ))))) := by
  let Q : ℕ → ProbabilityMeasure (Tri s η κ) := fun n => lawOf (P n) (h.mx n)
  have back : ∀ n {f : Tri s η κ → ℝ}, Measurable f → ∫ x, f x ∂(Q n : Measure (Tri s η κ)) = ∫ ω, f (x n ω) ∂(P n) := fun n f mf =>
    integral_map (h.mx n).aemeasurable mf.aestronglyMeasurable
  have two : ∀ n {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {f : Tri s η κ → E},
      Measurable f → MemLp (fun ω => f (x n ω)) 2 (P n) → MemLp f 2 (Q n : Measure (Tri s η κ)) := fun n E _ _ _ _ f mf hf =>
    (memLp_map_measure_iff mf.aestronglyMeasurable (h.mx n).aemeasurable).2 hf
  have cz : Continuous fun x : Tri s η κ => x.1.1 := continuous_fst.comp continuous_fst
  have ct : Continuous fun x : Tri s η κ => x.1.2.1 := continuous_fst.comp (continuous_snd.comp continuous_fst)
  have cr : Continuous fun x : Tri s η κ => x.2 := continuous_snd
  have cl : ∀ {ι : Type} [Fintype ι], Continuous fun v : ι → ℝ => len v := fun {ι} _ => by unfold len dotProduct; fun_prop
  have z2 := fun n => two n cz.measurable (h.z2 n)
  have t2 := fun n => two n ct.measurable (h.t2 n)
  have d2 := fun n => two n cr.measurable (h.d2 n)
  -- the moments are bounded
  have dv : ∀ v : s → ℝ, ∃ C : ℝ, ∀ n, ∫ x, (v ⬝ᵥ x.2) ^ 2 ∂(Q n : Measure (Tri s η κ)) ≤ C := fun v => by
    obtain ⟨β, h1, h2⟩ := h.budget v
    obtain ⟨C, hC⟩ := h2.bddAbove_range
    refine ⟨C, fun n => ?_⟩
    rw [back n (f := fun x => (v ⬝ᵥ x.2) ^ 2) (((dot_cont_right v).comp cr).pow 2).measurable]
    exact (h1 n).trans (hC ⟨n, rfl⟩)
  choose Cd hCd using fun i : s => dv (Pi.single i 1)
  choose Cz hCz using fun i : s => (h.zlim i).bddAbove_range
  choose Ct hCt using fun j : η => (h.tlim j).bddAbove_range
  have i0 : ∀ n, Integrable (fun x : Tri s η κ => len x.1.1 + len x.1.2.1 + len x.2) (Q n : Measure (Tri s η κ)) := fun n =>
    ((len_int (z2 n)).1.add (len_int (t2 n)).1).add (len_int (d2 n)).1
  have hb : ∀ n, ∫ x : Tri s η κ, (len x.1.1 + len x.1.2.1 + len x.2) ∂(Q n : Measure (Tri s η κ)) ≤ ∑ i, Cz i + ∑ j, Ct j + ∑ i, Cd i := fun n => by
    have j1 : Integrable (fun x : Tri s η κ => len x.1.1 + len x.1.2.1) (Q n : Measure (Tri s η κ)) := (len_int (z2 n)).1.add (len_int (t2 n)).1
    rw [integral_add j1 (len_int (d2 n)).1, integral_add (len_int (z2 n)).1 (len_int (t2 n)).1, (len_int (z2 n)).2, (len_int (t2 n)).2, (len_int (d2 n)).2]
    refine add_le_add (add_le_add (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum fun j _ => ?_)) (Finset.sum_le_sum fun i _ => ?_)
    · rw [back n (f := fun x => x.1.1 i ^ 2) (((continuous_apply i).comp cz).pow 2).measurable]
      exact hCz i ⟨n, rfl⟩
    · rw [back n (f := fun x => x.1.2.1 j ^ 2) (((continuous_apply j).comp ct).pow 2).measurable]
      exact hCt j ⟨n, rfl⟩
    · refine le_trans (le_of_eq ?_) (hCd i n)
      simp only [single_one_dotProduct]
  obtain ⟨π, φ, hφ, hπ⟩ := weak_limit (π := Q) (f := fun x : Tri s η κ => len x.1.1 + len x.1.2.1 + len x.2)
    (fun x => add_nonneg (add_nonneg (len_nonneg _) (len_nonneg _)) (len_nonneg _)) compact_level i0 hb
  have hφ' := hφ.tendsto_atTop
  -- the marginal law of the noise and the row
  have marg : (π : Measure (Tri s η κ)).map Prod.fst = base s ρ := by
    have a1 := (ProbabilityMeasure.continuous_map (continuous_fst (X := (s → ℝ) × Row η κ) (Y := s → ℝ))).continuousAt.tendsto.comp hπ
    have a2 := h.law.comp hφ'
    have e : ∀ n, ((fun ν : ProbabilityMeasure (Tri s η κ) => ν.map (continuous_fst (X := (s → ℝ) × Row η κ) (Y := s → ℝ)).measurable.aemeasurable) ∘ (Q ∘ φ)) n =
        ((fun n => lawOf (P n) (measurable_fst.comp (h.mx n))) ∘ φ) n := fun n => by
      apply Subtype.ext
      exact Measure.map_map measurable_fst (h.mx (φ n))
    have := tendsto_nhds_unique (a1.congr e) a2
    exact congrArg Subtype.val this
  have mp : MeasurePreserving (fun x : Tri s η κ => x.1) (π : Measure (Tri s η κ)) (base s ρ) := ⟨measurable_fst, marg⟩
  have dm : ∀ v : s → ℝ, Integrable (fun x : Tri s η κ => (v ⬝ᵥ x.2) ^ 2) (π : Measure (Tri s η κ)) ∧
      ∫ x, (v ⬝ᵥ x.2) ^ 2 ∂(π : Measure (Tri s η κ)) ≤ δ * (v ⬝ᵥ A *ᵥ v) := fun v => by
    obtain ⟨β, h1, h2⟩ := h.budget v
    refine moment_drop hπ (((dot_cont_right v).comp cr).pow 2) (fun _ => sq_nonneg _) (fun n => (dot_memLp (d2 (φ n)) v).integrable_sq)
      (c := β ∘ φ) (Eventually.of_forall fun n => ?_) (h2.comp hφ')
    refine le_trans (le_of_eq ?_) (h1 (φ n))
    exact back (φ n) (f := fun x => (v ⬝ᵥ x.2) ^ 2) (((dot_cont_right v).comp cr).pow 2).measurable
  have r2 : MemLp (fun x : Tri s η κ => x.2) 2 (π : Measure (Tri s η κ)) := by
    refine memLp_pi_iff.2 fun i => (memLp_two_iff_integrable_sq ((continuous_apply i).comp cr).measurable.aestronglyMeasurable).2 ?_
    have := (dm (Pi.single i 1)).1
    simp only [single_one_dotProduct] at this
    exact this
  have fits : Fits ρ δ A (π : Measure (Tri s η κ)) (fun x => root A *ᵥ x.1.1) (fun x => x.1.2) (fun x => x.2) :=
    ⟨h.psd, ((mulVec_cont _).comp cz).measurable, (continuous_snd.comp continuous_fst).measurable, cr.measurable,
      ((MNL.seen_law ρ A).comp mp).map_eq, r2, fun v => (dm v).2⟩
  -- the scores
  have f2 : ∀ n, MemLp (fun ω => full A L (x n ω)) 2 (P n) := fun n => by
    have mM : ∀ {ι : Type} [Fintype ι] (M : Matrix s ι ℝ) {R : Ω n → ι → ℝ}, MemLp R 2 (P n) → MemLp (fun ω => M *ᵥ R ω) 2 (P n) :=
      fun M R hR => memLp_pi_iff.2 fun i => dot_memLp hR (M i)
    exact ((mM _ (h.z2 n)).add (mM _ (h.t2 n))).add (h.d2 n)
  refine ⟨φ, hφ, π, fits, ?_, fun sat i => ?_⟩
  · have a1 : Tendsto (fun n => lawOf (P (φ n)) (((measurable_snd.comp measurable_fst).comp (h.mx (φ n))).prodMk
        ((full_cont A L).measurable.comp (h.mx (φ n))))) atTop
        (𝓝 (lawOf (π : Measure (Tri s η κ)) ((measurable_snd.comp measurable_fst).prodMk (full_cont A L).measurable))) := by
      have c : Continuous fun x : Tri s η κ => (x.1.2, full A L x) := (continuous_snd.comp continuous_fst).prodMk (full_cont A L)
      have := (ProbabilityMeasure.continuous_map c).continuousAt.tendsto.comp hπ
      refine this.congr fun n => ?_
      apply Subtype.ext
      exact Measure.map_map c.measurable (h.mx (φ n))
    refine slutsky (fun n => (measurable_snd.comp measurable_fst).comp (h.mx (φ n))) (fun n => (full_cont A L).measurable.comp (h.mx (φ n))) (fun n => h.mY (φ n)) a1 (fun n => ((h.y2 (φ n)).sub (f2 (φ n))).integrable one_le_two |>.norm) ?_
    have s0 : Tendsto (fun n => √(∑ i, ∫ ω, (Y n ω i - full A L (x n ω) i) ^ 2 ∂(P n))) atTop (𝓝 0) := by
      have := (tendsto_finsetSum Finset.univ fun i _ => h.near i).sqrt
      simpa using this
    refine squeeze_zero (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) (s0.comp hφ')
    have g2 : MemLp (fun ω => Y (φ n) ω - full A L (x (φ n) ω)) 2 (P (φ n)) := (h.y2 _).sub (f2 _)
    refine Real.le_sqrt_of_sq_le ?_
    refine (Access.Grove.sq_integral_le g2.norm).trans ?_
    have := (len_int g2).2
    simp only [Pi.sub_apply] at this
    rw [← this]
    refine integral_mono g2.norm.integrable_sq (len_int g2).1 fun ω => ?_
    have n0 : ‖Y (φ n) ω - full A L (x (φ n) ω)‖ ≤ √(len (Y (φ n) ω - full A L (x (φ n) ω))) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
      rw [Real.norm_eq_abs]
      refine Real.abs_le_sqrt ?_
      rw [sq]
      exact Finset.single_le_sum (f := fun i => (Y (φ n) ω - full A L (x (φ n) ω)) i * (Y (φ n) ω - full A L (x (φ n) ω)) i)
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
    exact (pow_le_pow_left₀ (norm_nonneg _) n0 2).trans (Real.sq_sqrt (len_nonneg _)).le
  · -- convergence of the second moments
    have gz : ∀ i, Good (Q ∘ φ) π fun x => x.1.1 i := fun i => by
      have c : Continuous fun x : Tri s η κ => x.1.1 i := (continuous_apply i).comp cz
      have m : MemLp (fun z : (s → ℝ) × Row η κ => z.1 i) 2 (base s ρ) :=
        (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving
          ((measurePreserving_eval (fun _ : s => gaussianReal 0 1) i).comp (measurePreserving_fst (μ := gv s) (ν := ρ)))
      refine ⟨c, fun n => memLp_pi_iff.1 (z2 (φ n)) i, m.comp_measurePreserving mp, ?_⟩
      have e : ∫ x : Tri s η κ, x.1.1 i ^ 2 ∂(π : Measure (Tri s η κ)) = ∫ z, z i ^ 2 ∂(gv s) := by
        rw [moved mp m]
        exact moved (f := fun z : s → ℝ => z i) (measurePreserving_fst (μ := gv s) (ν := ρ))
          ((memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving (measurePreserving_eval (fun _ : s => gaussianReal 0 1) i))
      rw [e]
      refine ((h.zlim i).comp hφ').congr fun n => ?_
      exact (back (φ n) (f := fun x => x.1.1 i ^ 2) (c.pow 2).measurable).symm
    have gt : ∀ j, Good (Q ∘ φ) π fun x => x.1.2.1 j := fun j => by
      have c : Continuous fun x : Tri s η κ => x.1.2.1 j := (continuous_apply j).comp ct
      have m0 : MemLp (fun b : Row η κ => b.1 j) 2 ρ := memLp_pi_iff.1 h.marks j
      have m : MemLp (fun z : (s → ℝ) × Row η κ => z.2.1 j) 2 (base s ρ) := m0.comp_measurePreserving (measurePreserving_snd (μ := gv s) (ν := ρ))
      refine ⟨c, fun n => memLp_pi_iff.1 (t2 (φ n)) j, m.comp_measurePreserving mp, ?_⟩
      have e : ∫ x : Tri s η κ, x.1.2.1 j ^ 2 ∂(π : Measure (Tri s η κ)) = ∫ b, b.1 j ^ 2 ∂ρ := by
        rw [moved mp m]
        exact moved (f := fun b : Row η κ => b.1 j) (measurePreserving_snd (μ := gv s) (ν := ρ)) m0
      rw [e]
      refine ((h.tlim j).comp hφ').congr fun n => ?_
      exact (back (φ n) (f := fun x => x.1.2.1 j ^ 2) (c.pow 2).measurable).symm
    have gr : ∀ i, Good (Q ∘ φ) π fun x => x.2 i := fun i => by
      have c : Continuous fun x : Tri s η κ => x.2 i := (continuous_apply i).comp cr
      refine ⟨c, fun n => memLp_pi_iff.1 (d2 (φ n)) i, memLp_pi_iff.1 r2 i, ?_⟩
      obtain ⟨β, h1, h2⟩ := h.budget (Pi.single i 1)
      have st := sat (Pi.single i 1)
      simp only [single_one_dotProduct] at st h1
      refine squeeze_moment hπ c (fun n => memLp_pi_iff.1 (d2 (φ n)) i) (fun n => ?_) (h2.comp hφ') (by simpa only [single_one_dotProduct] using st)
      refine le_trans (le_of_eq ?_) (h1 (φ n))
      exact back (φ n) (f := fun x => x.2 i ^ 2) (c.pow 2).measurable
    have gy : Good (Q ∘ φ) π fun x => full A L x i :=
      ((Good.sum hπ Finset.univ fun j => (gz j).smul (root A i j)).add hπ (Good.sum hπ Finset.univ fun j => (gt j).smul (Lᵀ i j))).add hπ (gr i)
    refine moment_near (f := fun n ω => full A L (x (φ n) ω) i) (fun n => memLp_pi_iff.1 (f2 (φ n)) i) (fun n => memLp_pi_iff.1 (h.y2 (φ n)) i) ?_
      ((h.near i).comp hφ')
    refine gy.lim.congr fun n => ?_
    exact back (φ n) (f := fun x => full A L x i ^ 2) (gy.cont.pow 2).measurable

end MNL
