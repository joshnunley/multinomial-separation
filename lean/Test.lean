import Price

/-! **The matrix test is equivalent to a displacement**, by separation of convex sets of second moments. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ}

/-- Upper bounds for the second moments of admissible displacements. -/
def moments (ρ : Measure (Row η κ)) (t : ℝ) (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) : Set (κ → κ → ℝ) :=
  {M | ∃ R : (κ → ℝ) × Row η κ → κ → ℝ, Measurable R ∧ MemLp R 2 (base κ ρ) ∧ (∀ ω, Keeps (even κ t) ω.2.2 (plain A L ω + R ω)) ∧
    ∀ v : κ → ℝ, ∫ ω, (v ⬝ᵥ R ω) ^ 2 ∂(base κ ρ) ≤ v ⬝ᵥ (Matrix.of M) *ᵥ v}

theorem quad_line (M M' : κ → κ → ℝ) (a b : ℝ) (v : κ → ℝ) :
    v ⬝ᵥ (Matrix.of (a • M + b • M')) *ᵥ v = a * (v ⬝ᵥ (Matrix.of M) *ᵥ v) + b * (v ⬝ᵥ (Matrix.of M') *ᵥ v) := by
  have e : (Matrix.of (a • M + b • M') : Matrix κ κ ℝ) = a • Matrix.of M + b • Matrix.of M' := rfl
  rw [e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

theorem moments_convex (t : ℝ) : Convex ℝ (moments ρ t A L) := by
  rintro M ⟨R, m1, m2, k, h⟩ M' ⟨R', m1', m2', k', h'⟩ a b a0 b0 hab
  refine ⟨fun ω => a • R ω + b • R' ω, (m1.const_smul a).add (m1'.const_smul b), (m2.const_smul a).add (m2'.const_smul b), fun ω => ?_, fun v => ?_⟩
  · have e : plain A L ω + (a • R ω + b • R' ω) = a • (plain A L ω + R ω) + b • (plain A L ω + R' ω) := by
      have : plain A L ω = a • plain A L ω + b • plain A L ω := by rw [← add_smul, hab, one_smul]
      conv_lhs => rw [this]
      rw [smul_add, smul_add]; abel
    rw [e]
    exact (k ω).middle (k' ω) a0 b0 hab
  · have i1 := (dot_memLp m2 v).integrable_sq
    have i2 := (dot_memLp m2' v).integrable_sq
    have pt : ∀ ω, (v ⬝ᵥ (a • R ω + b • R' ω)) ^ 2 ≤ a * (v ⬝ᵥ R ω) ^ 2 + b * (v ⬝ᵥ R' ω) ^ 2 := fun ω => by
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hb : b = 1 - a := by linarith
      subst hb
      nlinarith [mul_nonneg (mul_nonneg a0 b0) (sq_nonneg (v ⬝ᵥ R ω - v ⬝ᵥ R' ω))]
    have := integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg (v ⬝ᵥ (a • R ω + b • R' ω))) ((i1.const_mul a).add (i2.const_mul b)) (Eventually.of_forall pt)
    refine this.trans ?_
    have e : ∫ ω, (((fun ω => a * (v ⬝ᵥ R ω) ^ 2) + fun ω => b * (v ⬝ᵥ R' ω) ^ 2) ω) ∂(base κ ρ) = a * ∫ ω, (v ⬝ᵥ R ω) ^ 2 ∂(base κ ρ) + b * ∫ ω, (v ⬝ᵥ R' ω) ^ 2 ∂(base κ ρ) := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_add (i1.const_mul a) (i2.const_mul b)
    rw [e, quad_line]
    exact add_le_add (mul_le_mul_of_nonneg_left (h v) a0) (mul_le_mul_of_nonneg_left (h' v) b0)

/-- Linear functionals of matrices. -/
theorem entries_linear (f : (κ → κ → ℝ) →ₗ[ℝ] ℝ) (M : κ → κ → ℝ) : f M = ∑ i, ∑ j, f (Pi.single i (Pi.single j 1)) * M i j := by
  have e : M = ∑ i, ∑ j, M i j • (Pi.single i (Pi.single j (1 : ℝ)) : κ → κ → ℝ) := by
    ext a b
    rw [Finset.sum_apply, Finset.sum_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp
    · intro j _ hj; rw [Pi.single_eq_same, Pi.single_eq_of_ne hj.symm, mul_zero]
    · exact fun h => absurd (Finset.mem_univ b) h
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Pi.single_eq_of_ne hi.symm, Pi.zero_apply, mul_zero]
    · exact fun h => absurd (Finset.mem_univ a) h
  conv_lhs => rw [e]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- The limit of admissible displacements is admissible. -/
theorem moments_limit {t : ℝ} (hρ : MemLp (fun b : Row η κ => b.1) 2 ρ) (psd : A.PosSemidef) (h : (fun i j => δ * A i j) ∈ closure (moments ρ t A L)) : Passes ρ δ (even κ t) A L := by
  obtain ⟨M, m1, m2⟩ := mem_closure_iff_seq_limit.1 h
  choose R r1 r2 r3 r4 using m1
  have b2 := base_two (s := κ) hρ
  have ap : Approach ρ δ A L (fun _ : ℕ => base κ ρ) (fun n ω => (ω, R n ω)) (fun n ω => full A L (ω, R n ω)) := by
    refine ⟨psd, fun n => measurable_id.prodMk (r1 n), fun n => (full_cont A L).measurable.comp (measurable_id.prodMk (r1 n)), ?_, fun _ => b2.1, fun _ => b2.2, r2, fun n => ?_, hρ, fun i => ?_, fun j => ?_, fun v => ?_, fun i => ?_⟩
    · have e : ∀ n, lawOf (base κ ρ) (measurable_fst.comp (measurable_id.prodMk (r1 n))) = (⟨base κ ρ, inferInstance⟩ : ProbabilityMeasure ((κ → ℝ) × Row η κ)) := fun n => Subtype.ext Measure.map_id
      simp only [e]
      exact tendsto_const_nhds
    · exact (plain_two hρ A L).add (r2 n)
    · have mp : MeasurePreserving (Prod.fst : (κ → ℝ) × Row η κ → κ → ℝ) (base κ ρ) (gv κ) := measurePreserving_fst
      have := moved mp (memLp_pi_iff.1 gv_two i)
      simp only
      rw [this]
      exact tendsto_const_nhds
    · have mp : MeasurePreserving (Prod.snd : (κ → ℝ) × Row η κ → Row η κ) (base κ ρ) ρ := measurePreserving_snd
      have := moved mp (memLp_pi_iff.1 hρ j)
      simp only
      rw [this]
      exact tendsto_const_nhds
    · refine ⟨fun n => v ⬝ᵥ (Matrix.of (M n)) *ᵥ v, fun n => r4 n v, ?_⟩
      have c : Continuous fun M : κ → κ → ℝ => v ⬝ᵥ (Matrix.of M) *ᵥ v := by unfold dotProduct mulVec dotProduct; simp only [of_apply]; fun_prop
      have l := (c.tendsto _).comp m2
      have e : v ⬝ᵥ (Matrix.of fun i j => δ * A i j) *ᵥ v = δ * (v ⬝ᵥ A *ᵥ v) := by
        have : (Matrix.of fun i j => δ * A i j) = δ • A := rfl
        rw [this, smul_mulVec, dotProduct_smul, smul_eq_mul]
      rwa [e] at l
    · simp
  obtain ⟨φ, hφ, π, f, w, -⟩ := ap.limit
  refine f.passes ?_
  have mlim : Measurable fun x : Tri κ η κ => (x.1.2, full A L x) := (measurable_snd.comp measurable_fst).prodMk (full_cont A L).measurable
  have k := keeps_limit w (mn := fun _ => even κ t) (fun i j => tendsto_const_nhds) fun n => by
    refine (ae_map_iff (((measurable_snd.comp measurable_fst).comp (ap.mx (φ n))).prodMk (ap.mY (φ n))).aemeasurable (keeps_joint (even κ t)).measurableSet).2 ?_
    exact Eventually.of_forall fun ω => r3 (φ n) ω
  exact (ae_map_iff mlim.aemeasurable (keeps_joint (even κ t)).measurableSet).1 k

theorem mean_entries {R : (κ → ℝ) × Row η κ → κ → ℝ} (h : MemLp R 2 (base κ ρ)) (p : κ → κ → ℝ) :
    Integrable (fun ω => quad (Matrix.of p) (R ω)) (base κ ρ) ∧ ∑ i, ∑ j, p i j * ∫ ω, R ω i * R ω j ∂(base κ ρ) = ∫ ω, quad (Matrix.of p) (R ω) ∂(base κ ρ) := by
  have i1 : ∀ i j, Integrable (fun ω => p i j * (R ω i * R ω j)) (base κ ρ) := fun i j => ((memLp_pi_iff.1 h i).integrable_mul (memLp_pi_iff.1 h j)).const_mul _
  have e : ∀ ω, quad (Matrix.of p) (R ω) = ∑ i, ∑ j, p i j * (R ω i * R ω j) := fun ω => by
    unfold quad dotProduct mulVec dotProduct
    simp only [Finset.mul_sum, of_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i1 i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i1 i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => i1 i j]
  exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm

/-- The second moments of an admissible displacement. -/
theorem moments_mem {t : ℝ} {R : (κ → ℝ) × Row η κ → κ → ℝ} (h1 : Measurable R) (h2 : MemLp R 2 (base κ ρ)) (h3 : ∀ ω, Keeps (even κ t) ω.2.2 (plain A L ω + R ω)) :
    (fun i j => ∫ ω, R ω i * R ω j ∂(base κ ρ)) ∈ moments ρ t A L := by
  refine ⟨R, h1, h2, h3, fun v => le_of_eq ?_⟩
  have := (mean_entries h2 fun i j => v i * v j).2
  have e : ∀ ω, quad (Matrix.of fun i j => v i * v j) (R ω) = (v ⬝ᵥ R ω) ^ 2 := fun ω => by
    unfold quad dotProduct mulVec dotProduct
    simp only [of_apply]
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e] at this
  rw [← this]
  unfold dotProduct mulVec dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [of_apply]; ring

/-- Adding a matrix with nonnegative quadratic form. -/
theorem moments_up {t : ℝ} {M G : κ → κ → ℝ} (h : M ∈ moments ρ t A L) (hG : ∀ v : κ → ℝ, 0 ≤ v ⬝ᵥ (Matrix.of G) *ᵥ v) {s : ℝ} (s0 : 0 ≤ s) : M + s • G ∈ moments ρ t A L := by
  obtain ⟨R, h1, h2, h3, h4⟩ := h
  refine ⟨R, h1, h2, h3, fun v => (h4 v).trans ?_⟩
  have := quad_line M G 1 s v
  rw [one_smul, one_mul] at this
  rw [this]
  linarith [mul_nonneg s0 (hG v)]

theorem cent_fix {v : κ → ℝ} (h : ∑ i, v i = 0) : cent κ *ᵥ v = v := by
  ext i
  unfold cent
  rw [sub_mulVec, one_mulVec, Pi.sub_apply]
  have : ((Matrix.of fun _ _ : κ => (Fintype.card κ : ℝ)⁻¹) *ᵥ v) i = (Fintype.card κ : ℝ)⁻¹ * ∑ i, v i := by
    rw [Finset.mul_sum]; rfl
  rw [this, h, mul_zero, sub_zero]

theorem psd_cent [Nonempty κ] : (cent κ).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact cent_symm) fun v => by
    rw [star_trivial]; exact cent_nonneg v

/-- **The prices of a separating functional.** -/
theorem separate {t : ℝ} (hκ : 2 ≤ Fintype.card κ) (hρ : MemLp (fun b : Row η κ => b.1) 2 ρ) (h : (fun i j => δ * A i j) ∉ closure (moments ρ t A L)) :
    ∃ (P : Matrix κ κ ℝ) (u : ℝ), P.PosSemidef ∧ δ * (P * A).trace < u ∧
      ∀ R : (κ → ℝ) × Row η κ → κ → ℝ, Measurable R → MemLp R 2 (base κ ρ) → (∀ ω, Keeps (even κ t) ω.2.2 (plain A L ω + R ω)) → u < ∫ ω, quad P (R ω) ∂(base κ ρ) := by
  have ne : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_point_closed (moments_convex t).closure isClosed_closure h
  obtain ⟨p, hp⟩ : ∃ p : κ → κ → ℝ, p = fun i j => f (Pi.single i (Pi.single j 1)) := ⟨_, rfl⟩
  have fe : ∀ M : κ → κ → ℝ, f M = ∑ i, ∑ j, p i j * M i j := fun M => by rw [hp]; exact entries_linear (f : (κ → κ → ℝ) →ₗ[ℝ] ℝ) M
  -- some admissible displacement
  obtain ⟨-, R₀, a1, a2, a3, -, -⟩ := select (ρ := ρ) (P := cent κ) psd_cent cent_flat one_pos (fun v hv => by
    unfold quad
    rw [cent_fix hv, one_mul]; exact le_rfl) t (plain_meas A L) (plain_two hρ A L) one_pos
  have m0 := moments_mem a1 a2 a3
  have up : ∀ G : κ → κ → ℝ, (∀ v : κ → ℝ, 0 ≤ v ⬝ᵥ (Matrix.of G) *ᵥ v) → 0 ≤ f G := fun G hG => by
    by_contra hn
    rw [not_le] at hn
    obtain ⟨a, ha⟩ : ∃ a, a = f (fun i j => ∫ ω, R₀ ω i * R₀ ω j ∂(base κ ρ)) := ⟨_, rfl⟩
    have ua : u < a := ha ▸ hu _ (subset_closure m0)
    have := hu _ (subset_closure (moments_up m0 hG (s := (a - u) / -f G) (div_nonneg (by linarith) (by linarith))))
    rw [map_add, map_smul, ← ha, smul_eq_mul, div_neg, neg_mul, div_mul_cancel₀ _ hn.ne] at this
    linarith
  have sym : ∀ i j, p i j = p j i := fun i j => by
    have z : ∀ i j, 0 ≤ f (Pi.single i (Pi.single j 1) - Pi.single j (Pi.single i 1)) := fun i j => up _ fun v => le_of_eq (by
      have e : ∀ i j : κ, v ⬝ᵥ (Matrix.of (Pi.single i (Pi.single j (1 : ℝ)) : κ → κ → ℝ)) *ᵥ v = v i * v j := fun i j => by
        rw [show (Matrix.of (Pi.single i (Pi.single j (1 : ℝ)) : κ → κ → ℝ)) = Matrix.single i j (1 : ℝ) by
          ext a b
          by_cases ha : i = a
          · subst ha
            by_cases hb : j = b
            · subst hb; simp
            · simp [hb]
          · simp [ha]]
        rw [Matrix.single_mulVec, one_mul, dotProduct_comm]
        change Pi.single i (v j) ⬝ᵥ v = _
        rw [single_dotProduct, mul_comm]
      have := quad_line (Pi.single i (Pi.single j (1 : ℝ))) (Pi.single j (Pi.single i (1 : ℝ))) 1 (-1) v
      rw [one_smul, neg_one_smul, ← sub_eq_add_neg, e, e] at this
      rw [this]; ring)
    have z1 := z i j
    have z2 := z j i
    rw [map_sub] at z1 z2
    rw [hp]
    simp only
    linarith
  refine ⟨Matrix.of p, u, ?_, ?_, fun R r1 r2 r3 => ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext i j
      exact sym j i
    · rw [star_trivial]
      have := up (fun i j => v i * v j) fun w => by
        have : w ⬝ᵥ (Matrix.of fun i j => v i * v j) *ᵥ w = (w ⬝ᵥ v) ^ 2 := by
          unfold dotProduct mulVec dotProduct
          simp only [of_apply]
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [this]; exact sq_nonneg _
      rw [fe] at this
      refine this.trans (le_of_eq ?_)
      unfold dotProduct mulVec dotProduct
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [of_apply]; ring
  · rw [fe] at hf
    refine lt_of_eq_of_lt ?_ hf
    rw [Matrix.trace, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [of_apply, sym i j]; ring
  · have := hu _ (subset_closure (moments_mem r1 r2 r3))
    rwa [fe, (mean_entries r2 p).2] at this

theorem quad_smul (P : Matrix κ κ ℝ) (c : ℝ) (v : κ → ℝ) : quad (c • P) v = c * quad P v := by
  unfold quad
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem quad_add (P Q : Matrix κ κ ℝ) (v : κ → ℝ) : quad (P + Q) v = quad P v + quad Q v := by
  unfold quad
  rw [add_mulVec, dotProduct_add]

/-- **The matrix test is equivalent to a single displacement.** -/
theorem Affordable.passes {t : ℝ} (hκ : 2 ≤ Fintype.card κ) (hρ : MemLp (fun b : Row η κ => b.1) 2 ρ) (psd : A.PosSemidef) (fA : Flat A)
    (h : Affordable ρ δ t A L) : Passes ρ δ (even κ t) A L := by
  have ne : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  by_contra hn
  obtain ⟨P₀, u, p0, hu, hR⟩ := separate hκ hρ fun hc => hn (moments_limit hρ psd hc)
  obtain ⟨g, hg⟩ : ∃ g, g = u - δ * (P₀ * A).trace := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; linarith
  obtain ⟨a, ha⟩ : ∃ a, a = δ * A.trace := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = g / (4 * (|a| + 1)) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; positivity
  have εa : ε * a ≤ g / 4 := by
    have h1 : ε * a ≤ ε * (|a| + 1) := mul_le_mul_of_nonneg_left (by linarith [le_abs_self a]) ε0.le
    have h2 : ε * (|a| + 1) = g / 4 := by rw [hε]; field_simp
    linarith
  -- the centered price, slightly raised
  have cs : (cent κ)ᵀ = cent κ := cent_symm
  have cc : cent κ *ᵥ 1 = 0 := cent_flat
  have cA : cent κ * A = A := by
    have : (cent κ * A)ᵀ = Aᵀ := by
      rw [transpose_mul, cs, psd_symm psd]
      ext i j
      have fA : A *ᵥ 1 = 0 := fA
      have s : ∑ k, A i k = 0 := by simpa [mulVec, dotProduct] using congrFun fA i
      rw [mul_cent, s, zero_mul, sub_zero]
    exact transpose_injective this
  obtain ⟨P₂, hP₂⟩ : ∃ P₂, P₂ = (cent κ)ᵀ * P₀ * cent κ + ε • cent κ := ⟨_, rfl⟩
  have psd2 : P₂.PosSemidef := by
    rw [hP₂]
    have := p0.conjTranspose_mul_mul_same (cent κ)
    rw [conjTranspose_eq_transpose_of_trivial] at this
    exact this.add (psd_cent.smul ε0.le)
  have flat2 : Flat P₂ := by
    unfold Flat
    rw [hP₂, add_mulVec, ← mulVec_mulVec, cc, mulVec_zero, smul_mulVec, cc, smul_zero, add_zero]
  have low2 : ∀ v : κ → ℝ, ∑ i, v i = 0 → quad P₀ v + ε * len v = quad P₂ v := fun v hv => by
    rw [hP₂, quad_add, quad_smul]
    unfold quad
    rw [cent_fix hv, ← mulVec_mulVec, cent_fix hv, ← mulVec_mulVec, dotProduct_mulVec v (cent κ)ᵀ, vecMul_transpose, cent_fix hv]
    rfl
  have tr2 : δ * (P₂ * A).trace = δ * (P₀ * A).trace + ε * a := by
    have e1 : ((cent κ)ᵀ * P₀ * cent κ * A).trace = (P₀ * A).trace := by
      rw [cs, Matrix.mul_assoc, cA, Matrix.mul_assoc, Matrix.trace_mul_comm]
      have : A * cent κ = A := by
        have := congrArg transpose cA
        rwa [transpose_mul, cs, psd_symm psd] at this
      rw [Matrix.mul_assoc, this]
    rw [hP₂, Matrix.add_mul, Matrix.smul_mul, cA, trace_add, trace_smul, e1, ha, smul_eq_mul]; ring
  have t0 : 0 < P₂.trace := by
    refine lt_of_le_of_ne psd2.trace_nonneg fun h0 => ?_
    have z := psd2.trace_eq_zero_iff.1 h0.symm
    obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card κ by omega)
    have s : ∑ k, (Pi.single i 1 - Pi.single j 1 : κ → ℝ) k = 0 := by simp
    have l := low2 _ s
    have q0 := quad_nonneg' p0 (Pi.single i 1 - Pi.single j 1)
    have q1 : quad P₂ (Pi.single i 1 - Pi.single j 1) = 0 := by rw [z]; simp [quad]
    have l0 : len (Pi.single i 1 - Pi.single j 1 : κ → ℝ) = 0 := by
      have := len_nonneg (Pi.single i 1 - Pi.single j 1 : κ → ℝ)
      nlinarith
    have := congrFun (dotProduct_self_eq_zero.1 l0) i
    simp [hij] at this
  obtain ⟨c, hc⟩ : ∃ c, c = (P₂.trace)⁻¹ := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  have pc : (c • P₂).PosSemidef := psd2.smul c0.le
  have fc : Flat (c • P₂) := flat2.smul c
  have lc : ∀ v : κ → ℝ, ∑ i, v i = 0 → c * ε * len v ≤ quad (c • P₂) v := fun v hv => by
    rw [quad_smul, ← low2 v hv]
    have := mul_nonneg c0.le (quad_nonneg' p0 v)
    linarith
  have hP : Price (c • P₂) := by
    refine ⟨pc, fc, fun v hv v0 => lt_of_lt_of_le ?_ (lc v hv), ?_⟩
    · exact mul_pos (mul_pos c0 ε0) (lt_of_le_of_ne (len_nonneg v) fun h0 => v0 (dotProduct_self_eq_zero.1 h0.symm))
    · rw [trace_smul, smul_eq_mul, hc, inv_mul_cancel₀ t0.ne']
  obtain ⟨i1, R, r1, r2, r3, r4, r5⟩ := select pc fc (mul_pos c0 ε0) lc t (plain_meas A L) (plain_two hρ A L) (show 0 < c * (g / 4) by positivity)
  have a1 := h _ hP
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul] at a1
  have a2 := hR R r1 r2 r3
  have a3 : c * ∫ ω, quad P₀ (R ω) ∂(base κ ρ) ≤ ∫ ω, price (c • P₂) t ω.2.2 (plain A L ω) ∂(base κ ρ) + c * (g / 4) := by
    have j : ∫ ω, (price (c • P₂) t ω.2.2 (plain A L ω) + c * (g / 4)) ∂(base κ ρ) = ∫ ω, price (c • P₂) t ω.2.2 (plain A L ω) ∂(base κ ρ) + c * (g / 4) := by
      rw [integral_add i1 (integrable_const _)]; simp
    rw [← j, ← integral_const_mul]
    refine integral_mono ((quad_mean r2 p0).1.const_mul c) (i1.add (integrable_const _)) fun ω => le_trans ?_ (r5 ω)
    rw [quad_smul, ← low2 _ (r4 ω)]
    exact mul_le_mul_of_nonneg_left (by linarith [mul_nonneg ε0.le (len_nonneg (R ω))]) c0.le
  have a4 : δ * (c * (P₂ * A).trace) = c * (δ * (P₀ * A).trace + ε * a) := by rw [← tr2]; ring
  rw [a4] at a1
  have a5 : c * u < c * (δ * (P₀ * A).trace + ε * a + g / 4) := by
    have := mul_lt_mul_of_pos_left a2 c0
    linarith
  have := lt_of_mul_lt_mul_left a5 c0.le
  linarith

/-- **The least cost of the matrix test**, infinite if no parameters pass it. -/
def testValue (ρ : Measure (Row η κ)) (o : Option η) (δ t : ℝ) : ℝ≥0∞ :=
  ⨅ (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) (_ : A.PosSemidef ∧ Flat A ∧ Flat L ∧ Affordable ρ δ t A L), ENNReal.ofReal (cost o A L)

theorem testValue_eq (hκ : 2 ≤ Fintype.card κ) (hρ : MemLp (fun b : Row η κ => b.1) 2 ρ) (t : ℝ) : testValue ρ o δ t = worth ρ o δ (even κ t) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun A => le_iInf fun L => le_iInf fun h => ?_
    exact iInf_le_of_le A (iInf_le_of_le L (iInf_le _ ⟨h.2.2.psd, h.1, h.2.1, h.2.2.affordable⟩))
  · refine le_iInf fun A => le_iInf fun L => le_iInf fun h => ?_
    exact worth_le h.2.1 h.2.2.1 (h.2.2.2.passes hκ hρ h.1 h.2.1)

end MNL
