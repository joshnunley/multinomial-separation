import Variation

/-! **The equations of the optimal fit.** The gradient of the loss is a positive definite linear function of the
displacement, and the displacement has the moments of a regression with free coefficients. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

section moments
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {s t : Type} [Fintype s] [Fintype t] {F F' : Ω → s → ℝ} {H H' : Ω → t → ℝ}

theorem prod_int {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) : Integrable (fun ω => f ω * g ω) P := hf.integrable_mul hg

/-- The matrix of mixed second moments. -/
def mom (P : Measure Ω) (F : Ω → s → ℝ) (H : Ω → t → ℝ) : Matrix s t ℝ := Matrix.of fun i j => ∫ ω, F ω i * H ω j ∂P

theorem mom_form (hF : MemLp F 2 P) (hH : MemLp H 2 P) (u : s → ℝ) (v : t → ℝ) : u ⬝ᵥ mom P F H *ᵥ v = ∫ ω, (u ⬝ᵥ F ω) * (v ⬝ᵥ H ω) ∂P := by
  have i : ∀ i j, Integrable (fun ω => F ω i * H ω j) P := fun i j => (memLp_pi_iff.1 hF i).integrable_mul (memLp_pi_iff.1 hH j)
  have e : ∀ ω, (u ⬝ᵥ F ω) * (v ⬝ᵥ H ω) = ∑ i, ∑ j, u i * v j * (F ω i * H ω j) := fun ω => by
    unfold dotProduct
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (i a b).const_mul _]
  unfold mulVec dotProduct
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => (i a b).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul]
  change u a * ((∫ ω, F ω a * H ω b ∂P) * v b) = _
  ring

theorem mom_trans : (mom P F H)ᵀ = mom P H F := by
  ext i j
  exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)

theorem mom_ext {M : Matrix s t ℝ} (hF : MemLp F 2 P) (hH : MemLp H 2 P) (h : ∀ u v, ∫ ω, (u ⬝ᵥ F ω) * (v ⬝ᵥ H ω) ∂P = u ⬝ᵥ M *ᵥ v) : mom P F H = M := by
  classical
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  rw [← mom_form hF hH] at this
  simpa using this

theorem mom_left {k : Type} [Fintype k] (hF : MemLp F 2 P) (hH : MemLp H 2 P) (B : Matrix k s ℝ) : mom P (fun ω => B *ᵥ F ω) H = B * mom P F H := by
  classical
  refine mom_ext (memLp_mulVec _ hF) hH fun u v => ?_
  simp only [dotProduct_mulVec u B]
  rw [← mom_form hF hH, ← dotProduct_mulVec, mulVec_mulVec]

theorem mom_right {k : Type} [Fintype k] (hF : MemLp F 2 P) (hH : MemLp H 2 P) (B : Matrix k t ℝ) : mom P F (fun ω => B *ᵥ H ω) = mom P F H * Bᵀ := by
  classical
  rw [← mom_trans, mom_left hH hF, transpose_mul, mom_trans]

theorem mom_add (hF : MemLp F 2 P) (hH : MemLp H 2 P) (hH' : MemLp H' 2 P) : mom P F (fun ω => H ω + H' ω) = mom P F H + mom P F H' := by
  refine mom_ext hF (hH.add hH') fun u v => ?_
  have i1 : Integrable (fun ω => (u ⬝ᵥ F ω) * (v ⬝ᵥ H ω)) P := (dot_memLp hF u).integrable_mul (dot_memLp hH v)
  have i2 : Integrable (fun ω => (u ⬝ᵥ F ω) * (v ⬝ᵥ H' ω)) P := (dot_memLp hF u).integrable_mul (dot_memLp hH' v)
  rw [add_mulVec, dotProduct_add, mom_form hF hH, mom_form hF hH', ← integral_add i1 i2]
  exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [dotProduct_add]; ring)

theorem mom_congr (h : ∀ᵐ ω ∂P, F ω = F' ω) : mom P F H = mom P F' H := by
  ext i j
  exact integral_congr_ae (h.mono fun ω hω => by simp only [hω])

/-- The mean of a scalar product is the trace of the moments. -/
theorem mom_trace {F' : Ω → s → ℝ} (hF : MemLp F 2 P) (hF' : MemLp F' 2 P) : ∫ ω, F ω ⬝ᵥ F' ω ∂P = (mom P F F').trace := by
  unfold dotProduct Matrix.trace
  exact integral_finsetSum _ fun i _ => (memLp_pi_iff.1 hF i).integrable_mul (memLp_pi_iff.1 hF' i)

theorem mom_zero (hF : MemLp F 2 P) {w : s → ℝ} (h : mom P F F *ᵥ w = 0) : ∀ᵐ ω ∂P, w ⬝ᵥ F ω = 0 := by
  refine sq_zero (dot_memLp hF w) (le_of_eq ?_)
  have := mom_form hF hF w w
  rw [h, dotProduct_zero] at this
  rw [this]
  exact integral_congr_ae (Eventually.of_forall fun ω => sq _)

end moments

/-- A symmetric system is solvable when the right side is orthogonal to the kernel. -/
theorem solve {s : Type} [Fintype s] {M : Matrix s s ℝ} (hM : Mᵀ = M) {a : s → ℝ} (h : ∀ w, M *ᵥ w = 0 → a ⬝ᵥ w = 0) : ∃ c, M *ᵥ c = a := by
  classical
  by_contra hc
  have ha : a ∉ LinearMap.range M.mulVecLin := fun ⟨c, hc'⟩ => hc ⟨c, hc'⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_le_ker_of_notMem ha
  obtain ⟨w, hw⟩ : ∃ w : s → ℝ, w = fun i => f (Pi.single i 1) := ⟨_, rfl⟩
  have fe : ∀ x, f x = x ⬝ᵥ w := fun x => by
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum, hw]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Pi.single i (x i) : s → ℝ) = x i • Pi.single i 1 := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul]
  refine f1 ((fe a).trans (h w ?_))
  refine dotProduct_eq_zero _ fun c => ?_
  have k : f (M *ᵥ c) = 0 := f2 ⟨c, rfl⟩
  rw [fe, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hM] at k
  exact k

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ} {r : (κ → ℝ) × Row η κ → κ → ℝ}

theorem cent_still {y : κ → ℝ} (h : (1 : κ → ℝ) ⬝ᵥ y = 0) : cent κ *ᵥ y = y := cent_fix (by simpa [dotProduct] using h)

theorem cent_out [Nonempty κ] (y : κ → ℝ) : (1 : κ → ℝ) ⬝ᵥ cent κ *ᵥ y = 0 := by
  rw [dotProduct_mulVec, ← mulVec_transpose, cent_symm, show cent κ *ᵥ 1 = 0 from cent_flat, zero_dotProduct]

theorem cent_dot (u y : κ → ℝ) : (cent κ *ᵥ u) ⬝ᵥ y = u ⬝ᵥ cent κ *ᵥ y := by rw [dotProduct_mulVec, ← mulVec_transpose, cent_symm]

/-- A matrix is positive definite on the vectors with sum zero. -/
def Firm (A : Matrix κ κ ℝ) : Prop := ∀ v : κ → ℝ, (1 : κ → ℝ) ⬝ᵥ v = 0 → v ≠ 0 → 0 < v ⬝ᵥ A *ᵥ v

theorem Firm.kernel (h : Firm A) {v : κ → ℝ} (h1 : (1 : κ → ℝ) ⬝ᵥ v = 0) (h2 : A *ᵥ v = 0) : v = 0 := by
  by_contra hv
  have := h v h1 hv
  rw [h2, dotProduct_zero] at this
  exact lt_irrefl _ this

/-- The gradient spans all contrasts. -/
theorem grad_spans (hρ : Model ρ o) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {b : Ω → Row η κ} (hb : MeasurePreserving b P ρ) (Y : Ω → κ → ℝ) {v : κ → ℝ}
    (h1 : (1 : κ → ℝ) ⬝ᵥ v = 0) (h : ∀ᵐ ω ∂P, v ⬝ᵥ grad (b ω).2 (Y ω) = 0) : v = 0 := by
  have ne : Nonempty κ := ⟨(ρ.nonempty_of_neZero.some).2⟩
  obtain ⟨l, hl⟩ := Finite.exists_max v
  have pos := hρ.label_pos l
  have pre : 0 < P {ω | (b ω).2 = l} := by
    have ms : MeasurableSet {b : Row η κ | b.2 = l} := measurable_snd (measurableSet_singleton l)
    have := hb.measure_preimage ms.nullMeasurableSet
    change 0 < P (b ⁻¹' {b | b.2 = l})
    rw [this]
    exact pos_iff_ne_zero.2 fun h0 => pos.ne' (by rw [measureReal_def, h0, ENNReal.toReal_zero])
  obtain ⟨ω, h2, h3⟩ : ∃ ω, (b ω).2 = l ∧ v ⬝ᵥ grad (b ω).2 (Y ω) = 0 := by
    by_contra hc
    push Not at hc
    exact pre.ne' (measure_mono_null (fun ω hω => hc ω hω) h)
  rw [dotProduct_comm, grad_dot, h2] at h3
  have e : ∑ i, soft (Y ω) i * (v l - v i) = 0 := by
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, soft_sum _ l, one_mul]
    linarith
  have z := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (soft_pos _ i).le (sub_nonneg.2 (hl i))).1 e
  have c : ∀ i, v i = v l := fun i => by
    rcases mul_eq_zero.1 (z i (Finset.mem_univ i)) with h0 | h0
    · exact absurd h0 (soft_pos _ i).ne'
    · linarith
  have s : ∑ i, v i = 0 := by simpa [dotProduct] using h1
  rw [Finset.sum_congr rfl fun i _ => c i, Finset.sum_const, nsmul_eq_mul] at s
  have z2 : v l = 0 := (mul_eq_zero.1 s).resolve_left (Nat.cast_ne_zero.2 (Finset.card_pos.2 Finset.univ_nonempty).ne')
  funext i
  rw [c i, z2]; rfl

theorem grad_out (l : κ) (y : κ → ℝ) : (1 : κ → ℝ) ⬝ᵥ grad l y = 0 := by simpa [dotProduct] using grad_sum l y

/-- The gradient at the optimal fit. -/
def tilt (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) (r : (κ → ℝ) × Row η κ → κ → ℝ) (ω : (κ → ℝ) × Row η κ) : κ → ℝ := grad ω.2.2 (out A L r ω)

theorem Fit.tilt_two (h : Fit ρ δ A r) (L : Matrix η κ ℝ) : MemLp (tilt A L r) 2 (base κ ρ) :=
  grad_two (b := fun ω : (κ → ℝ) × Row η κ => ω.2) measurable_snd (h.2.score_meas L)

theorem Fit.tilt_meas (h : Fit ρ δ A r) (L : Matrix η κ ℝ) : Measurable (tilt A L r) :=
  grad_meas (b := fun ω : (κ → ℝ) × Row η κ => ω.2) measurable_snd (h.2.score_meas L)

/-- **The gradient is a linear function of the displacement.** -/
theorem Likely.linear (hρ : MemLp (fun b : Row η κ => b.1) 2 ρ) (δ0 : 0 < δ) (h : Likely ρ δ A L r) : ∃ B : Matrix κ κ ℝ, ∀ᵐ ω ∂(base κ ρ), tilt A L r ω = B *ᵥ r (seen A ω) := by
  have G2 := h.fit.tilt_two L
  have mG := h.fit.tilt_meas L
  have R2 : MemLp (fun ω => r (seen A ω)) 2 (base κ ρ) := h.fit.2.sq
  have mR : Measurable fun ω => r (seen A ω) := h.fit.2.mR
  have one : ∀ j, ∃ c : κ → ℝ, ∀ᵐ ω ∂(base κ ρ), tilt A L r ω j = c ⬝ᵥ r (seen A ω) := fun j => by
    obtain ⟨c, hc⟩ := solve (M := mom (base κ ρ) (fun ω => r (seen A ω)) fun ω => r (seen A ω)) mom_trans (a := fun i => mom (base κ ρ) (fun ω => r (seen A ω)) (tilt A L r) i j) fun w hw => by
      have z := mom_zero R2 hw
      have e := mom_form R2 G2 w (Pi.single j 1)
      rw [mulVec_single_one, dotProduct_comm] at e
      refine e.trans (integral_eq_zero_of_ae (z.mono fun ω hω => ?_))
      change (w ⬝ᵥ r (seen A ω)) * _ = 0
      rw [hω, zero_mul]
    obtain ⟨f, hf⟩ : ∃ f : (κ → ℝ) × Row η κ → ℝ, f = fun ω => tilt A L r ω j - c ⬝ᵥ r (seen A ω) := ⟨_, rfl⟩
    have g2 : MemLp (fun ω => tilt A L r ω j) 2 (base κ ρ) := memLp_pi_iff.1 G2 j
    have f2 : MemLp f 2 (base κ ρ) := by rw [hf]; exact g2.sub (dot_memLp R2 c)
    have mf : Measurable f := by rw [hf]; exact ((measurable_pi_apply j).comp mG).sub ((dot_cont_right c).measurable.comp mR)
    have orth : ∀ w : κ → ℝ, ∫ ω, (w ⬝ᵥ r (seen A ω)) * f ω ∂(base κ ρ) = 0 := fun w => by
      have i1 := prod_int (dot_memLp R2 w) g2
      have i2 := prod_int (dot_memLp R2 w) (dot_memLp R2 c)
      have e1 := mom_form R2 G2 w (Pi.single j 1)
      have e2 := mom_form R2 R2 w c
      rw [hc] at e2
      rw [mulVec_single_one] at e1
      simp only [single_one_dotProduct] at e1
      rw [hf]
      simp only [mul_sub]
      rw [integral_sub i1 i2, ← e1, ← e2]
      exact sub_self _
    have sides : ∀ a : ℝ, 0 ≤ a * ∫ ω, tilt A L r ω j * f ω ∂(base κ ρ) := fun a => by
      have mZ : Measurable fun ω => (a * f ω) • (Pi.single j 1 : κ → ℝ) := (mf.const_mul a).smul_const _
      have Z2 : MemLp (fun ω => (a * f ω) • (Pi.single j 1 : κ → ℝ)) 2 (base κ ρ) := memLp_pi_iff.2 fun i => (f2.const_mul a).mul_const _
      have := h.vary hρ δ0 mZ Z2 fun v => le_of_eq (by
        have e : ∀ ω, (v ⬝ᵥ r (seen A ω)) * (v ⬝ᵥ ((a * f ω) • (Pi.single j 1 : κ → ℝ))) = a * v j * ((v ⬝ᵥ r (seen A ω)) * f ω) := fun ω => by
          rw [dotProduct_smul, dotProduct_single_one, smul_eq_mul]; ring
        simp only [e]
        rw [integral_const_mul, orth, mul_zero])
      have e : ∀ ω : (κ → ℝ) × Row η κ, grad ω.2.2 (out A L r ω) ⬝ᵥ ((a * f ω) • (Pi.single j 1 : κ → ℝ)) = a * (tilt A L r ω j * f ω) := fun ω => by
        rw [dotProduct_smul, dotProduct_single_one, smul_eq_mul]; unfold tilt; ring
      simp only [e] at this
      rwa [integral_const_mul] at this
    have z : ∫ ω, tilt A L r ω j * f ω ∂(base κ ρ) = 0 := by have a1 := sides 1; have a2 := sides (-1); linarith
    refine ⟨c, (sq_zero f2 (le_of_eq ?_)).mono fun ω hω => ?_⟩
    · have e : ∀ ω, f ω ^ 2 = tilt A L r ω j * f ω - (c ⬝ᵥ r (seen A ω)) * f ω := fun ω => by
        have : f ω = tilt A L r ω j - c ⬝ᵥ r (seen A ω) := by rw [hf]
        rw [sq, ← sub_mul, ← this]
      simp only [e]
      rw [integral_sub (prod_int g2 f2) (prod_int (dot_memLp R2 c) f2), z, orth, sub_zero]
    · rw [hf] at hω
      exact sub_eq_zero.1 hω
  choose c hc using one
  exact ⟨Matrix.of c, (ae_all_iff.2 hc).mono fun ω hω => funext fun j => hω j⟩

/-- **The displacement spans all contrasts.** -/
theorem Likely.displaced (hρ : Model ρ o) (δ0 : 0 < δ) (h : Likely ρ δ A L r) {v : κ → ℝ} (h1 : (1 : κ → ℝ) ⬝ᵥ v = 0) (h2 : ∀ᵐ ω ∂(base κ ρ), v ⬝ᵥ r (seen A ω) = 0) : v = 0 := by
  have ne : Nonempty κ := ⟨(ρ.nonempty_of_neZero.some).2⟩
  obtain ⟨B, hB⟩ := h.linear hρ.two δ0
  have hb : MeasurePreserving (fun ω : (κ → ℝ) × Row η κ => ω.2) (base κ ρ) ρ := measurePreserving_snd
  have sp : ∀ w : κ → ℝ, (1 : κ → ℝ) ⬝ᵥ w = 0 → (∀ᵐ ω ∂(base κ ρ), w ⬝ᵥ tilt A L r ω = 0) → w = 0 := fun w a1 a2 => grad_spans hρ hb _ a1 a2
  -- the map with an added mean
  obtain ⟨M, hM⟩ : ∃ M : Matrix κ κ ℝ, M = cent κ * Bᵀ * cent κ + (1 - cent κ) := ⟨_, rfl⟩
  have c1 : cent κ * (1 - cent κ) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, cent_sq, sub_self]
  have low : ∀ w : κ → ℝ, (∀ᵐ ω ∂(base κ ρ), (cent κ *ᵥ (Bᵀ *ᵥ (cent κ *ᵥ w))) ⬝ᵥ r (seen A ω) = 0) → cent κ *ᵥ w = 0 := fun w hw => by
    refine sp _ (cent_out _) ?_
    filter_upwards [hw, hB, h.fit.2.flatR h.flatA] with ω a1 a2 a3
    rw [a2, dotProduct_mulVec, ← mulVec_transpose]
    rwa [cent_dot, cent_still a3] at a1
  have cM : ∀ w : κ → ℝ, cent κ *ᵥ (M *ᵥ w) = cent κ *ᵥ (Bᵀ *ᵥ (cent κ *ᵥ w)) := fun w => by
    rw [hM, add_mulVec, mulVec_add, mulVec_mulVec _ (cent κ) (1 - cent κ), c1, zero_mulVec, add_zero]
    simp only [mulVec_mulVec, ← Matrix.mul_assoc, cent_sq]
  have inj : ∀ w : κ → ℝ, M *ᵥ w = 0 → w = 0 := fun w hw => by
    have k := cM w
    rw [hw, mulVec_zero] at k
    have z := low w (Eventually.of_forall fun ω => by rw [← k, zero_dotProduct])
    have : M *ᵥ w = cent κ *ᵥ (Bᵀ *ᵥ (cent κ *ᵥ w)) + (w - cent κ *ᵥ w) := by
      rw [hM, add_mulVec, sub_mulVec, one_mulVec]; simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [hw, ← k, z, sub_zero, zero_add] at this
    exact this.symm
  have hs : Function.Surjective M.mulVecLin := LinearMap.surjective_of_injective ((injective_iff_map_eq_zero _).2 inj)
  obtain ⟨w, hw⟩ := hs v
  have hw : M *ᵥ w = v := hw
  have k := cM w
  rw [hw, cent_still h1] at k
  have z := low w (h2.mono fun ω hω => by rw [← k]; exact hω)
  rw [k, z, mulVec_zero, mulVec_zero]

/-- **The noise is positive definite on contrasts.** -/
theorem Likely.firm (hρ : Model ρ o) (δ0 : 0 < δ) (h : Likely ρ δ A L r) : Firm A := fun v h1 h2 => by
  by_contra hc
  have b := h.fit.2.budget v
  have := mul_nonpos_of_nonneg_of_nonpos δ0.le (not_lt.1 hc)
  exact h2 (h.displaced hρ δ0 h1 (sq_zero (dot_memLp h.fit.2.sq v) (b.trans this)))

end MNL
