import Necessity
import Convex
import Repair

/-! **From a population fit to the data.** A population fit gives coefficients whose scores have
nearly the population value of every convex row loss. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {s : Type} [Fintype s] [DecidableEq s]

theorem rt_eq_root {d : Type} [Fintype d] (Q : Matrix d s ℝ) : rt Q = root (Qᵀ * Q) := rfl

/-- **The construction.** With twice as many columns as scores there are coefficients with a given
Gram matrix and a prescribed image under the second block. -/
theorem build {d : Type} [Fintype d] [DecidableEq d] (hd : 2 * Fintype.card s ≤ Fintype.card d) {A K : Matrix s s ℝ}
    (hK : (A - Kᵀ * K).PosSemidef) (H : Matrix d s ℝ) : ∃ Q : Matrix d s ℝ, Qᵀ * Q = A ∧ Hᵀ * Q = rt H * K := by
  let H' : Matrix d (s ⊕ s) ℝ := fromCols H 0
  have c : Fintype.card (s ⊕ s) ≤ Fintype.card d := by rw [Fintype.card_sum]; omega
  let R' : Matrix (s ⊕ s) (s ⊕ s) ℝ := fromBlocks (rt H) 0 0 0
  have e : R'ᵀ * R' = H'ᵀ * H' := by
    simp only [R', H', fromBlocks_transpose, fromBlocks_multiply, transpose_fromCols, fromRows_mul_fromCols]
    simp [rt_gram]
  obtain ⟨V, hV, hVe⟩ := polar_of_gram c H' R' e
  have hV : Vᵀ * V = 1 := hV
  let F : Matrix (s ⊕ s) s ℝ := fromRows K (root (A - Kᵀ * K))
  refine ⟨V * F, ?_, ?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul]
    simp only [F, transpose_fromRows, fromCols_mul_fromRows]
    rw [root_symm, root_sq hK]
    abel
  · have h1 : H'ᵀ * (V * F) = R'ᵀ * F := by
      rw [hVe, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul]
    have h2 : H'ᵀ * (V * F) = fromRows (Hᵀ * (V * F)) (0 : Matrix s s ℝ) := by
      simp only [H', transpose_fromCols, fromRows_mul]
      simp
    have h3 : R'ᵀ * F = fromRows (rt H * K) (0 : Matrix s s ℝ) := by
      simp only [R', F, fromBlocks_transpose, fromBlocks_mul_fromRows, rt_symm]
      simp
    rw [h2, h3] at h1
    exact (fromRows_inj h1).1

/-- The auxiliary scores of the construction. -/
theorem build_aux {m d : Type} [Fintype m] [Fintype d] [DecidableEq d] (hm : Fintype.card s ≤ Fintype.card m)
    (hd : 2 * Fintype.card s ≤ Fintype.card d) {A K : Matrix s s ℝ} (hK : (A - Kᵀ * K).PosSemidef) (q : Matrix m s ℝ × Matrix d s ℝ)
    (E : Matrix m s ℝ) : ∃ Q : Matrix d s ℝ, Qᵀ * Q = A ∧ ∃ U ∈ frames m s,
      sqn (aux Q U q - (q.1 * root A + E)) = sqn (rt q.2 * K - rt E) := by
  obtain ⟨Q, h1, h2⟩ := build hd hK q.2
  obtain ⟨U, hU, hE⟩ := polar hm E
  have hU' : -U ∈ frames m s := by
    change (-U)ᵀ * (-U) = 1
    rw [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    exact hU
  refine ⟨Q, h1, -U, hU', ?_⟩
  have : aux Q (-U) q - (q.1 * root A + E) = U * (rt q.2 * K - rt E) := by
    unfold aux
    rw [rt_eq_root, h1, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc, h2, Matrix.mul_sub, ← hE]
    abel
  rw [this, frame_sqn hU]

variable {η κ : Type} [Fintype η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {A : Matrix s s ℝ} {r : (s → ℝ) × Row η κ → s → ℝ}

/-- The displacements of a sample. -/
def shifts (A : Matrix s s ℝ) (r : (s → ℝ) × Row η κ → s → ℝ) {n : ℕ} (w : Fin n → (s → ℝ) × Row η κ) : Matrix (Fin n) s ℝ :=
  Matrix.of fun i => r (seen A (w i))

/-- The moment matrix of the displacement. -/
def moment (ρ : Measure (Row η κ)) (A : Matrix s s ℝ) (r : (s → ℝ) × Row η κ → s → ℝ) : Matrix s s ℝ :=
  Matrix.of fun j k => ∫ ω, r (seen A ω) j * r (seen A ω) k ∂(base s ρ)

theorem moment_quad (h : MemLp (fun ω => r (seen A ω)) 2 (base s ρ)) (v : s → ℝ) :
    v ⬝ᵥ moment ρ A r *ᵥ v = ∫ ω, (v ⬝ᵥ r (seen A ω)) ^ 2 ∂(base s ρ) := by
  have i1 : ∀ j k, Integrable (fun ω => v j * (v k * (r (seen A ω) j * r (seen A ω) k))) (base s ρ) := fun j k =>
    (((memLp_pi_iff.1 h j).integrable_mul (memLp_pi_iff.1 h k)).const_mul _).const_mul _
  have e : ∀ ω, (v ⬝ᵥ r (seen A ω)) ^ 2 = ∑ j, ∑ k, v j * (v k * (r (seen A ω) j * r (seen A ω) k)) := fun ω => by
    rw [sq, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => i1 j k]
  unfold dotProduct mulVec dotProduct
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => i1 j k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_const_mul]
  change v j * ((∫ ω, r (seen A ω) j * r (seen A ω) k ∂(base s ρ)) * v k) = _
  ring

theorem moment_symm : (moment ρ A r)ᵀ = moment ρ A r := by
  ext j k
  unfold moment
  rw [transpose_apply, of_apply, of_apply]
  exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)

theorem psd_of_quad {M : Matrix s s ℝ} (h1 : Mᵀ = M) (h2 : ∀ v : s → ℝ, 0 ≤ v ⬝ᵥ M *ᵥ v) : M.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact h1) fun v => by
    simpa using h2 v

theorem moment_psd (h : MemLp (fun ω => r (seen A ω)) 2 (base s ρ)) : (moment ρ A r).PosSemidef :=
  psd_of_quad moment_symm fun v => by rw [moment_quad h]; exact integral_nonneg fun _ => sq_nonneg _

/-- The entries of the empirical moment minus the population moment. -/
def drift (ρ : Measure (Row η κ)) (A : Matrix s s ℝ) (r : (s → ℝ) × Row η κ → s → ℝ) {n : ℕ} (w : Fin n → (s → ℝ) × Row η κ) (j k : s) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, r (seen A (w i)) j * r (seen A (w i)) k - ∫ ω, r (seen A ω) j * r (seen A ω) k ∂(base s ρ)

/-- Samples for which the construction may fail. -/
def lost (ρ : Measure (Row η κ)) (A : Matrix s s ℝ) (r : (s → ℝ) × Row η κ → s → ℝ) (n d : ℕ) (e : ℝ) :
    Set (Rows η κ n × (Matrix (Fin n) s ℝ × Matrix (Fin d) s ℝ)) :=
  (⋃ j : s, ⋃ k : s, {x | e ≤ |drift ρ A r (fun i => (x.2.1 i, x.1 i)) j k|}) ∪ ⋃ j : s, ⋃ k : s, {x | e ≤ |spare x.2.2 j k|}

theorem drift_meas (mr : Measurable r) {n : ℕ} (j k : s) : Measurable fun w : Fin n → (s → ℝ) × Row η κ => drift ρ A r w j k := by
  have m : Measurable (seen (s := s) (B := Row η κ) A) := (seen_law ρ A).measurable
  have m1 : ∀ i : Fin n, Measurable fun w : Fin n → (s → ℝ) × Row η κ => r (seen A (w i)) := fun i => mr.comp (m.comp (measurable_pi_apply i))
  unfold drift
  exact ((Finset.measurable_sum _ fun i _ => ((measurable_pi_apply j).comp (m1 i)).mul ((measurable_pi_apply k).comp (m1 i))).const_mul _).sub_const _

theorem lost_meas (mr : Measurable r) {n d : ℕ} (e : ℝ) : MeasurableSet (lost ρ A r n d e) := by
  refine (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun k => ?_).union (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun k => ?_)
  · exact measurableSet_le measurable_const ((drift_meas mr j k).comp (join_law (ρ := ρ) n d).measurable).abs
  · exact measurableSet_le measurable_const ((slack_cont j k).measurable.comp (measurable_snd.comp measurable_snd)).abs

theorem lost_small (h : Fit ρ δ A r) {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto D atTop atTop)
    {e : ℝ} (e0 : 0 < e) : Tendsto (fun j => (side s ρ (N j) (D j)).real (lost ρ A r (N j) (D j) e)) atTop (𝓝 0) := by
  have m : Measurable (seen (s := s) (B := Row η κ) A) := (seen_law ρ A).measurable
  have a1 : ∀ j k : s, Tendsto (fun i => (Measure.pi fun _ : Fin (N i) => base s ρ).real {w | e ≤ |drift ρ A r w j k|}) atTop (𝓝 0) := fun j k => by
    have i1 : Integrable (fun ω => r (seen A ω) j * r (seen A ω) k) (base s ρ) := (memLp_pi_iff.1 h.2.sq j).integrable_mul (memLp_pi_iff.1 h.2.sq k)
    have := (average_prob (base s ρ) (f := fun ω => r (seen A ω) j * r (seen A ω) k)
      (((measurable_pi_apply j).comp (h.1.comp m)).mul ((measurable_pi_apply k).comp (h.1.comp m))) i1 e0).comp hN
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
  have a2 : ∀ j k : s, Tendsto (fun i => (gmat (Fin (D i)) s).real {H | e ≤ |spare H j k|}) atTop (𝓝 0) := fun j k => by
    have m : Integrable (fun z : s → ℝ => z j * z k) (gv s) := (memLp_pi_iff.1 gv_two j).integrable_mul (memLp_pi_iff.1 gv_two k)
    have := (average_prob (gv s) (f := fun z => z j * z k) (by fun_prop) m e0).comp hD
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
    rw [second_moment] at this
    exact this
  have lim := (tendsto_finsetSum Finset.univ fun j _ => tendsto_finsetSum Finset.univ fun k _ => a1 j k).add
    (tendsto_finsetSum Finset.univ fun j _ => tendsto_finsetSum Finset.univ fun k _ => a2 j k)
  simp only [Finset.sum_const_zero, add_zero] at lim
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun i => ?_) lim
  unfold lost
  refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
  · refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun k _ => ?_)
    exact ((join_law (s := s) (ρ := ρ) (N i) (D i)).measureReal_preimage
      (measurableSet_le measurable_const (drift_meas h.1 j k).abs).nullMeasurableSet).le
  · refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun k _ => ?_)
    have mp : MeasurePreserving (fun x : Rows η κ (N i) × (Matrix (Fin (N i)) s ℝ × Matrix (Fin (D i)) s ℝ) => x.2.2) (side s ρ (N i) (D i))
        (gmat (Fin (D i)) s) :=
      (measurePreserving_snd (μ := gmat (Fin (N i)) s) (ν := gmat (Fin (D i)) s)).comp
        (measurePreserving_snd (μ := Measure.pi fun _ : Fin (N i) => ρ) (ν := two (Fin (N i)) (Fin (D i)) s))
    exact (mp.measureReal_preimage (measurableSet_le measurable_const (slack_cont j k).measurable.abs).nullMeasurableSet).le

/-- The error of the construction is small once the moments are close. -/
theorem close_enough (δ0 : 0 < δ) (h : Fit ρ δ A r) {a : ℝ} (a0 : 0 < a) : ∃ e > 0, ∀ (n d : ℕ), 0 < n → 0 < d → |(d : ℝ) / n - δ| < e →
    ∀ x : Rows η κ n × (Matrix (Fin n) s ℝ × Matrix (Fin d) s ℝ), x ∉ lost ρ A r n d e →
      sqn (rt x.2.2 * ((√δ)⁻¹ • root (moment ρ A r)) - rt (shifts A r fun i => (x.2.1 i, x.1 i))) < a * n := by
  obtain ⟨M, hM⟩ : ∃ M, M = moment ρ A r := ⟨_, rfl⟩
  have pM : M.PosSemidef := hM ▸ moment_psd h.2.sq
  let Φ : ℝ × Matrix s s ℝ × Matrix s s ℝ → ℝ := fun z => sqn (root (z.1 • z.2.1) * ((√δ)⁻¹ • root M) - root z.2.2)
  let S : Set (ℝ × Matrix s s ℝ × Matrix s s ℝ) := {z | (z.1 • z.2.1).PosSemidef ∧ z.2.2.PosSemidef}
  have cΦ : ContinuousOn Φ S := by
    refine continuous_sqn.comp_continuousOn (ContinuousOn.sub (ContinuousOn.mul ?_ continuousOn_const) ?_)
    · exact root_cont.comp (by fun_prop) fun z hz => hz.1
    · exact root_cont.comp (by fun_prop) fun z hz => hz.2
  have p1 : (δ • (1 : Matrix s s ℝ)).PosSemidef := Matrix.PosSemidef.one.smul δ0.le
  have r1 : root (δ • (1 : Matrix s s ℝ)) = √δ • (1 : Matrix s s ℝ) := by
    refine (CFC.sqrt_unique (a := δ • (1 : Matrix s s ℝ)) ?_ (nonneg_iff_posSemidef.2 (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg δ))))
    rw [smul_mul_smul_comm, Real.mul_self_sqrt δ0.le, Matrix.one_mul]
  have v0 : Φ (δ, 1, M) = 0 := by
    simp only [Φ, r1]
    rw [smul_mul_smul_comm, mul_inv_cancel₀ (Real.sqrt_pos.2 δ0).ne', one_smul, Matrix.one_mul, sub_self, sqn_zero]
  have near := (cΦ (δ, 1, M) ⟨p1, pM⟩).eventually (Iio_mem_nhds (show Φ (δ, 1, M) < a by rw [v0]; exact a0))
  rw [eventually_iff, mem_nhdsWithin_iff_exists_mem_nhds_inter] at near
  obtain ⟨u, hu, hsub⟩ := near
  obtain ⟨u1, hu1, u2, hu2, h12⟩ := mem_nhds_prod_iff.1 hu
  obtain ⟨u3, hu3, u4, hu4, h34⟩ := mem_nhds_prod_iff.1 hu2
  have box : ∀ (B : Matrix s s ℝ) (v : Set (Matrix s s ℝ)), v ∈ 𝓝 B → ∃ e > 0, ∀ B' : Matrix s s ℝ, (∀ j k, |B' j k - B j k| < e) → B' ∈ v := fun B v hv => by
    obtain ⟨e, e0, he⟩ := Metric.mem_nhds_iff.1 (show (v : Set (s → s → ℝ)) ∈ 𝓝 (fun j k => B j k) from hv)
    refine ⟨e, e0, fun B' h => ?_⟩
    have hb : (fun j k => B' j k : s → s → ℝ) ∈ Metric.ball (fun j k => B j k : s → s → ℝ) e := by
      rw [Metric.mem_ball, dist_pi_lt_iff e0]
      intro j
      rw [dist_pi_lt_iff e0]
      exact fun k => h j k
    exact he hb
  obtain ⟨e1, e10, he1⟩ := Metric.mem_nhds_iff.1 hu1
  obtain ⟨e3, e30, he3⟩ := box _ _ hu3
  obtain ⟨e4, e40, he4⟩ := box _ _ hu4
  refine ⟨min e1 (min e3 e4), by positivity, fun n d hn hd hr x hx => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold lost at hx
  simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_le] at hx
  obtain ⟨hx1, hx2⟩ := hx
  let H := x.2.2
  let E := shifts A r fun i => (x.2.1 i, x.1 i)
  have g1 : ((d : ℝ) / n, (d : ℝ)⁻¹ • (Hᵀ * H), (n : ℝ)⁻¹ • (Eᵀ * E)) ∈ u ∩ S := by
    refine ⟨h12 ⟨he1 ?_, h34 ⟨he3 _ fun j k => ?_, he4 _ fun j k => ?_⟩⟩, ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq]
      exact hr.trans_le (min_le_left _ _)
    · refine lt_of_eq_of_lt ?_ ((hx2 j k).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      rfl
    · refine lt_of_eq_of_lt ?_ ((hx1 j k).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      rw [hM]
      rfl
    · rw [smul_smul]
      exact (gram_psd H).smul (by positivity)
    · exact (gram_psd E).smul (by positivity)
  have g2 : Φ ((d : ℝ) / n, (d : ℝ)⁻¹ • (Hᵀ * H), (n : ℝ)⁻¹ • (Eᵀ * E)) < a := hsub g1
  have sc : ∀ {k : ℕ} (B : Matrix (Fin k) s ℝ), root ((n : ℝ)⁻¹ • (Bᵀ * B)) = (√n)⁻¹ • rt B := fun B => by
    refine CFC.sqrt_unique (a := (n : ℝ)⁻¹ • (Bᵀ * B)) ?_ (nonneg_iff_posSemidef.2 ((rt_psd B).smul (inv_nonneg.2 (Real.sqrt_nonneg _))))
    rw [smul_mul_smul_comm, rt_sq, ← mul_inv, Real.mul_self_sqrt n0.le]
  have g3 : ((d : ℝ) / n) • ((d : ℝ)⁻¹ • (Hᵀ * H)) = (n : ℝ)⁻¹ • (Hᵀ * H) := by
    rw [smul_smul]; congr 1; field_simp
  simp only [Φ] at g2
  rw [g3, sc, sc, Matrix.smul_mul, ← smul_sub, sqn_smul, inv_pow, Real.sq_sqrt n0.le, inv_mul_lt_iff₀ n0] at g2
  rw [← hM, mul_comm a]
  exact g2

/-- The compact convex set of coefficients with a Gram matrix at most `A`. -/
def cap (A : Matrix s s ℝ) (d : ℕ) : Set (Matrix (Fin d) s ℝ) := {Q | ∀ v : s → ℝ, len (Q *ᵥ v) ≤ v ⬝ᵥ A *ᵥ v}

theorem cap_mem {d : ℕ} {Q : Matrix (Fin d) s ℝ} (h : Qᵀ * Q = A) : Q ∈ cap A d := fun v => by
  rw [← h, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  exact le_rfl

theorem cap_size {d : ℕ} {Q : Matrix (Fin d) s ℝ} (h : Q ∈ cap A d) : sqn Q ≤ A.trace := by
  unfold sqn
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  have := h (Pi.single j 1)
  rw [single_one_dotProduct, mulVec_single_one] at this
  simpa [len, dotProduct, sq] using this

theorem cap_convex (d : ℕ) : Convex ℝ (cap A d) := fun Q hQ Q' hQ' a b a0 b0 hab v => by
  have h1 := hQ v
  have h2 := hQ' v
  rw [← nm_sq] at h1 h2 ⊢
  obtain ⟨c, hc⟩ : ∃ c, c = v ⬝ᵥ A *ᵥ v := ⟨_, rfl⟩
  rw [← hc] at h1 h2 ⊢
  have c0 : 0 ≤ c := (sq_nonneg _).trans h1
  have h1 := Real.le_sqrt_of_sq_le h1
  have h2 := Real.le_sqrt_of_sq_le h2
  rw [← Real.sq_sqrt c0]
  refine pow_le_pow_left₀ (nm_nonneg _) ?_ 2
  rw [add_mulVec, smul_mulVec, smul_mulVec]
  refine (nm_add _ _).trans ?_
  rw [nm_smul, nm_smul, abs_of_nonneg a0, abs_of_nonneg b0]
  calc _ ≤ a * √c + b * √c := by gcongr
    _ = _ := by rw [← add_mul, hab, one_mul]

theorem cap_compact (d : ℕ) : IsCompact (cap A d) := by
  refine compact_sqn ?_ fun Q hQ => cap_size hQ
  have : cap A d = ⋂ v : s → ℝ, {Q | len (Q *ᵥ v) ≤ v ⬝ᵥ A *ᵥ v} := by ext Q; simp [cap]
  rw [this]
  refine isClosed_iInter fun v => isClosed_le ?_ continuous_const
  unfold len
  exact (continuous_id.matrix_mulVec continuous_const).dotProduct (continuous_id.matrix_mulVec continuous_const)

/-- A family of convex losses of all the scores of a sample. -/
structure Family (n : ℕ) (F : Rows η κ n → Matrix (Fin n) s ℝ → ℝ) (C : ℝ) : Prop where
  cont : Continuous fun z : Rows η κ n × Matrix (Fin n) s ℝ => F z.1 z.2
  conv : ∀ τ, ConvexOn ℝ univ (F τ)
  lip : ∀ τ B B', |F τ B - F τ B'| ≤ C / √n * √(sqn (B - B'))

/-- The population scores of a sample, without the marks. -/
def ideal (A : Matrix s s ℝ) (r : (s → ℝ) × Row η κ → s → ℝ) {n : ℕ} (w : Fin n → (s → ℝ) × Row η κ) : Matrix (Fin n) s ℝ :=
  Matrix.of fun i => root A *ᵥ (w i).1 + r (seen A (w i))

theorem ideal_eq {n : ℕ} (G : Matrix (Fin n) s ℝ) (τ : Rows η κ n) :
    ideal A r (fun i => (G i, τ i)) = G * root A + shifts A r fun i => (G i, τ i) := by
  ext i j
  have : (root A *ᵥ G i) j = (G * root A) i j := by
    rw [Matrix.mul_apply]
    unfold mulVec dotProduct
    refine Finset.sum_congr rfl fun k _ => ?_
    have : root A j k = root A k j := congrFun (congrFun (root_symm A) k) j
    change root A j k * _ = _ * root A k j
    rw [this, mul_comm]
  change (root A *ᵥ G i) j + _ = _
  rw [this]
  rfl

/-- **Sufficiency for convex losses.** -/
theorem sufficiency (δ0 : 0 < δ) (h : Fit ρ δ A r) {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ)) {C : ℝ} (C0 : 0 < C)
    {F : ∀ j, Rows η κ (N j) → Matrix (Fin (N j)) s ℝ → ℝ} (hF : ∀ j, Family (N j) (F j) C) {c : ℝ}
    (hc : ∀ ε > 0, Tendsto (fun j => (Measure.pi fun _ : Fin (N j) => base s ρ).real {w | c + ε ≤ F j (fun i => (w i).2) (ideal A r w)}) atTop (𝓝 0))
    {ε : ℝ} (ε0 : 0 < ε) :
    Tendsto (fun j => (data ρ (N j) (D j)).real {x | ∀ Q ∈ cap A (D j), c + ε < F j x.1 (x.2 * Q)}) atTop (𝓝 0) := by
  have hN' : Tendsto (fun j => (N j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hD2 : Tendsto D atTop atTop := by
    refine (tendsto_natCast_atTop_iff (R := ℝ)).1 ?_
    refine tendsto_atTop_mono' atTop ?_ (hN'.const_mul_atTop (show 0 < δ / 2 by positivity))
    filter_upwards [hD.eventually_const_lt (show δ / 2 < δ by linarith), hN.eventually_gt_atTop 0] with j h1 h2
    rw [lt_div_iff₀ (by exact_mod_cast h2)] at h1
    exact h1.le
  obtain ⟨C', hC'⟩ : ∃ C', C' = C + √A.trace := ⟨_, rfl⟩
  have C'0 : 0 < C' := by rw [hC']; positivity
  have trA : 0 ≤ A.trace := h.2.psd.trace_nonneg
  have CA : A.trace ≤ C' ^ 2 := by
    rw [hC']
    calc A.trace = √A.trace ^ 2 := (Real.sq_sqrt trA).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
  obtain ⟨Cd, hCd⟩ : ∃ Cd, Cd = δ + 1 + 2 / δ := ⟨_, rfl⟩
  have Cd0 : 0 < Cd := by rw [hCd]; positivity
  have K1 : ((√δ)⁻¹ • root (moment ρ A r))ᵀ * ((√δ)⁻¹ • root (moment ρ A r)) = δ⁻¹ • moment ρ A r := by
    rw [transpose_smul, root_symm, smul_mul_smul_comm, root_sq (moment_psd h.2.sq), ← mul_inv, Real.mul_self_sqrt δ0.le]
  have defi : (A - ((√δ)⁻¹ • root (moment ρ A r))ᵀ * ((√δ)⁻¹ • root (moment ρ A r))).PosSemidef := by
    rw [K1]
    refine psd_of_quad ?_ fun v => ?_
    · rw [transpose_sub, transpose_smul, moment_symm, psd_symm h.2.psd]
    · rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, moment_quad h.2.sq, smul_eq_mul, sub_nonneg, inv_mul_le_iff₀ δ0]
      exact h.2.budget v
  refine Metric.tendsto_nhds.2 fun b b0 => ?_
  -- constants
  obtain ⟨a, ha⟩ : ∃ a, a = (ε / (4 * C)) ^ 2 := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; positivity
  obtain ⟨e, e0, he⟩ := close_enough δ0 h a0
  obtain ⟨n₀, hn₀⟩ := convex_rotate s C'0 Cd0 (show 0 < b / 4 * (ε / 4) by positivity)
  have s1 := (lost_small h hN hD2 e0).eventually_lt_const (show 0 < b / 4 by positivity)
  have s2 := (hc (ε / 4) (by positivity)).eventually_lt_const (show 0 < b / 4 by positivity)
  have s3 := Metric.tendsto_nhds.1 hD (min e (min 1 (δ / 2))) (by positivity)
  filter_upwards [s1, s2, s3, hN.eventually_ge_atTop (max n₀ (max 1 (Fintype.card s))), hD2.eventually_ge_atTop (max 1 (2 * Fintype.card s))] with j t1 t2 t3 t4 t5
  have q1 : n₀ ≤ N j := (le_max_left _ _).trans t4
  have q2 : 0 < N j := lt_of_lt_of_le one_pos ((le_max_left _ _).trans ((le_max_right _ _).trans t4))
  have q3 : Fintype.card s ≤ N j := (le_max_right _ _).trans ((le_max_right _ _).trans t4)
  have q4 : 0 < D j := lt_of_lt_of_le one_pos ((le_max_left _ _).trans t5)
  have q5 : 2 * Fintype.card s ≤ D j := (le_max_right _ _).trans t5
  have n0 : (0 : ℝ) < N j := by exact_mod_cast q2
  have sn : 0 < √(N j : ℝ) := Real.sqrt_pos.2 n0
  rw [Real.dist_eq] at t3
  have t3a := t3.trans_le (min_le_left _ _)
  have t3b := abs_lt.1 (t3.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have t3c := abs_lt.1 (t3.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have up : (D j : ℝ) ≤ Cd * N j := by
    rw [← div_le_iff₀ n0, hCd]
    have : 0 < 2 / δ := by positivity
    linarith
  have lo : (N j : ℝ) ≤ Cd * D j := by
    have h1 : δ / 2 * N j ≤ D j := by
      rw [← le_div_iff₀ n0]; linarith
    have h2 : (N j : ℝ) = 2 / δ * (δ / 2 * N j) := by field_simp
    rw [h2]
    refine mul_le_mul ?_ h1 (by positivity) Cd0.le
    rw [hCd]; linarith
  -- the bad set of the auxiliary problem
  let G : Set (Rows η κ (N j) × (Matrix (Fin (N j)) s ℝ × Matrix (Fin (D j)) s ℝ)) :=
    lost ρ A r (N j) (D j) e ∪ (fun x => fun i => (x.2.1 i, x.1 i)) ⁻¹' {w | c + ε / 4 ≤ F j (fun i => (w i).2) (ideal A r w)}
  have mI : Measurable fun w : Fin (N j) → (s → ℝ) × Row η κ => ideal A r w := by
    refine measurable_pi_iff.2 fun i => ?_
    exact ((mulVec_cont _).measurable.comp (measurable_fst.comp (measurable_pi_apply i))).add
      (h.1.comp ((seen_law ρ A).measurable.comp (measurable_pi_apply i)))
  have mW : MeasurableSet {w : Fin (N j) → (s → ℝ) × Row η κ | c + ε / 4 ≤ F j (fun i => (w i).2) (ideal A r w)} := by
    refine measurableSet_le measurable_const ((hF j).cont.measurable.comp ((measurable_pi_iff.2 fun i => ?_).prodMk mI))
    exact measurable_snd.comp (measurable_pi_apply i)
  have mG : MeasurableSet G := (lost_meas h.1 e).union ((join_law (ρ := ρ) _ _).measurable mW)
  have sG : (side s ρ (N j) (D j)).real G ≤ b / 4 + b / 4 := by
    refine (measureReal_union_le _ _).trans (add_le_add t1.le ?_)
    rw [(join_law (ρ := ρ) (N j) (D j)).measureReal_preimage mW.nullMeasurableSet]
    exact t2.le
  let B : Set (Rows η κ (N j) × Matrix (Fin (N j)) (Fin (D j)) ℝ) := {x | ∀ Q ∈ cap A (D j), c + ε < F j x.1 (x.2 * Q)}
  have mB : MeasurableSet B := by
    have cs := isCompact_iff_compactSpace.1 (cap_compact (A := A) (D j))
    have e1 : Bᶜ = Prod.fst '' {z : (Rows η κ (N j) × Matrix (Fin (N j)) (Fin (D j)) ℝ) × cap A (D j) | F j z.1.1 (z.1.2 * z.2.1) ≤ c + ε} := by
      ext x
      simp only [B, mem_compl_iff, mem_ofPred_eq, not_forall, not_lt, mem_image, Prod.exists]
      constructor
      · rintro ⟨Q, hQ, hle⟩
        exact ⟨x.1, x.2, ⟨Q, hQ⟩, hle, rfl⟩
      · rintro ⟨x1, x2, ⟨Q, hQ⟩, hle, rfl⟩
        exact ⟨Q, hQ, hle⟩
    refine MeasurableSet.of_compl ?_
    rw [e1]
    refine (isClosedMap_fst_of_compactSpace _ (isClosed_le ?_ continuous_const)).measurableSet
    exact (hF j).cont.comp (((continuous_fst.comp continuous_fst)).prodMk
      ((continuous_snd.comp continuous_fst).matrix_mul (continuous_subtype_val.comp continuous_snd)))
  -- each sample of rows
  have each : ∀ τ : Rows η κ (N j), (gmat (Fin (N j)) (Fin (D j))).real {X | (τ, X) ∈ B} ≤
      (two (Fin (N j)) (Fin (D j)) s).real {q | (τ, q) ∈ G} + b / 4 := fun τ => by
    have ne : (cap A (D j)).Nonempty := by
      obtain ⟨Q, hQ, -⟩ := build (s := s) (d := Fin (D j)) (by simpa using q5) defi 0
      exact ⟨Q, cap_mem hQ⟩
    have := ne.to_subtype
    have := isCompact_iff_compactSpace.1 (cap_compact (A := A) (D j))
    have : Nonempty (frames (Fin (N j)) s) := (frames_nonempty (by simpa using q3)).to_subtype
    have loss : Loss (cap A (D j)) (fun p => p.1) (fun _ => F j τ) C' :=
      { contQ := continuous_subtype_val
        size := fun p => (cap_size p.2).trans CA
        cont := (hF j).cont.comp (continuous_const.prodMk continuous_snd)
        lip := fun _ Y Y' => by
          rw [Fintype.card_fin]
          refine ((hF j).lip τ Y Y').trans ?_
          have : C ≤ C' := by rw [hC']; linarith [Real.sqrt_nonneg A.trace]
          gcongr }
    have key := hn₀ (Fin (N j)) (Fin (D j)) (by simpa using q1) (by simpa using up) (by simpa using lo) (Matrix (Fin (D j)) s ℝ) (cap A (D j))
      (cap_convex _) (cap_compact _) ne LinearMap.id (fun _ => F j τ) loss (by
        refine ⟨(cap_convex _).prod convex_univ, fun x _ y _ a b a0 b0 hab => ?_⟩
        exact ((hF j).conv τ).2 (mem_univ x.2) (mem_univ y.2) a0 b0 hab)
    let Ψ : Matrix (Fin (N j)) s ℝ × Matrix (Fin (D j)) s ℝ → ℝ := fun q => ⨅ z : cap A (D j) × frames (Fin (N j)) s, F j τ (aux z.1.1 z.2.1 q)
    let Φ : Matrix (Fin (N j)) (Fin (D j)) ℝ → ℝ := fun X => ⨅ p : cap A (D j), F j τ (X * p.1)
    have iΨ : Integrable Ψ (two (Fin (N j)) (Fin (D j)) s) := (loss.aux_conc C'0 (by simpa using q2) (by simpa using q3)).mem.integrable (by norm_num)
    have iΦ : Integrable Φ (gmat (Fin (N j)) (Fin (D j))) := (loss.prim_conc C'0 (by simpa using q2)).mem.integrable (by norm_num)
    have iΨ' : Integrable (fun x : Matrix (Fin (N j)) (Fin (D j)) ℝ × (Matrix (Fin (N j)) s ℝ × Matrix (Fin (D j)) s ℝ) => Ψ x.2) (both (Fin (N j)) (Fin (D j)) s) :=
      iΨ.comp_snd (gmat (Fin (N j)) (Fin (D j)))
    have iΦ' : Integrable (fun x : Matrix (Fin (N j)) (Fin (D j)) ℝ × (Matrix (Fin (N j)) s ℝ × Matrix (Fin (D j)) s ℝ) => Φ x.1) (both (Fin (N j)) (Fin (D j)) s) :=
      iΦ.comp_fst (two (Fin (N j)) (Fin (D j)) s)
    have key' : ∫ x, |Ψ x.2 - Φ x.1| ∂(both (Fin (N j)) (Fin (D j)) s) ≤ b / 4 * (ε / 4) := key
    have mk := markov (μ := both (Fin (N j)) (Fin (D j)) s) (f := fun x => |Ψ x.2 - Φ x.1|) (fun _ => abs_nonneg _) (iΨ'.sub iΦ').abs (show 0 < ε / 4 by positivity)
    have mk' := mk.trans (div_le_div_of_nonneg_right key' (show 0 ≤ ε / 4 by positivity))
    rw [mul_div_assoc, div_self (show ε / 4 ≠ 0 by positivity), mul_one] at mk'
    have f1 : (gmat (Fin (N j)) (Fin (D j))).real {X | (τ, X) ∈ B} = (both (Fin (N j)) (Fin (D j)) s).real (Prod.fst ⁻¹' {X | (τ, X) ∈ B}) :=
      ((measurePreserving_fst (μ := gmat (Fin (N j)) (Fin (D j))) (ν := two (Fin (N j)) (Fin (D j)) s)).measureReal_preimage
        (measurable_prodMk_left mB).nullMeasurableSet).symm
    have f2 : (two (Fin (N j)) (Fin (D j)) s).real {q | (τ, q) ∈ G} = (both (Fin (N j)) (Fin (D j)) s).real (Prod.snd ⁻¹' {q | (τ, q) ∈ G}) :=
      ((measurePreserving_snd (μ := gmat (Fin (N j)) (Fin (D j))) (ν := two (Fin (N j)) (Fin (D j)) s)).measureReal_preimage
        (measurable_prodMk_left mG).nullMeasurableSet).symm
    rw [f1, f2]
    refine (measureReal_mono (μ := both (Fin (N j)) (Fin (D j)) s) (fun x hx => ?_)).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl mk'))
    by_cases hg : (τ, x.2) ∈ G
    · exact Or.inl hg
    refine Or.inr ?_
    have g1 : (τ, x.2) ∉ lost ρ A r (N j) (D j) e := fun hh => hg (Or.inl hh)
    have g2 : F j τ (ideal A r fun i => (x.2.1 i, τ i)) < c + ε / 4 := not_le.1 fun hh => hg (Or.inr hh)
    have g3 := he (N j) (D j) q2 q4 t3a _ g1
    obtain ⟨Q, hQ, U, hU, hs⟩ := build_aux (m := Fin (N j)) (d := Fin (D j)) (by simpa using q3) (by simpa using q5) defi x.2 (shifts A r fun i => (x.2.1 i, τ i))
    rw [← ideal_eq] at hs
    have g4 := (hF j).lip τ (aux Q U x.2) (ideal A r fun i => (x.2.1 i, τ i))
    rw [hs] at g4
    have g5 : C / √(N j) * √(sqn (rt x.2.2 * ((√δ)⁻¹ • root (moment ρ A r)) - rt (shifts A r fun i => (x.2.1 i, τ i)))) ≤ ε / 4 := by
      have : √(sqn (rt x.2.2 * ((√δ)⁻¹ • root (moment ρ A r)) - rt (shifts A r fun i => (x.2.1 i, τ i)))) ≤ ε / (4 * C) * √(N j) := by
        rw [← Real.sqrt_sq (show 0 ≤ ε / (4 * C) by positivity), ← Real.sqrt_mul (sq_nonneg _)]
        exact Real.sqrt_le_sqrt (ha ▸ g3.le)
      calc _ ≤ C / √(N j) * (ε / (4 * C) * √(N j)) := by gcongr
        _ = _ := by field_simp
    have g6 := (abs_le.1 (g4.trans g5)).2
    have g7 : Ψ x.2 ≤ F j τ (aux Q U x.2) :=
      ciInf_le (loss.aux_slice x.2 |> fun hh => (isCompact_range hh).bddBelow) ((⟨Q, cap_mem hQ⟩, ⟨U, hU⟩) : cap A (D j) × frames (Fin (N j)) s)
    have g8 : c + ε ≤ Φ x.1 := le_ciInf fun p => (hx p.1 p.2).le
    change ε / 4 ≤ |Ψ x.2 - Φ x.1|
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have all : (data ρ (N j) (D j)).real B ≤ (side s ρ (N j) (D j)).real G + b / 4 := by
    have r1 : ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] {W : Set (Rows η κ (N j) × Y)}, MeasurableSet W →
        Integrable (fun τ => ν.real {y | (τ, y) ∈ W}) (Measure.pi fun _ : Fin (N j) => ρ) ∧
          ((Measure.pi fun _ : Fin (N j) => ρ).prod ν).real W = ∫ τ, ν.real {y | (τ, y) ∈ W} ∂(Measure.pi fun _ : Fin (N j) => ρ) := by
      intro Y _ ν _ W mW
      have m1 : Measurable fun x => ν.real {y | (x, y) ∈ W} := (measurable_measure_prodMk_left (ν := ν) mW).ennreal_toReal
      refine ⟨(integrable_const (1 : ℝ)).mono' m1.aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one), ?_⟩
      rw [measureReal_def, Measure.prod_apply mW, ← integral_toReal (measurable_measure_prodMk_left mW).aemeasurable
        (Eventually.of_forall fun x => measure_lt_top _ _)]
      rfl
    obtain ⟨i1, e1⟩ := r1 (gmat (Fin (N j)) (Fin (D j))) mB
    obtain ⟨i2, e2⟩ := r1 (two (Fin (N j)) (Fin (D j)) s) mG
    unfold data side
    rw [e1, e2]
    refine (integral_mono i1 (i2.add (integrable_const (b / 4))) each).trans (le_of_eq ?_)
    change ∫ τ, ((two (Fin (N j)) (Fin (D j)) s).real {y | (τ, y) ∈ G} + b / 4) ∂_ = _
    rw [integral_add i2 (integrable_const _), integral_const, probReal_univ, one_smul]
  linarith

end MNL
