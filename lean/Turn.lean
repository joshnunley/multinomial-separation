import Exchange

/-! **Permuting the classes in a problem with symmetric classes.** -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {o : Option η} {B : Matrix κ η ℝ} {δ : ℝ} {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ}

/-- The action of a permutation of the classes on a row. -/
def permute (B : Matrix κ η ℝ) (σ : Equiv.Perm κ) (b : Row η κ) : Row η κ := (whirl B σ *ᵥ b.1, σ.symm b.2)

theorem permute_meas (B : Matrix κ η ℝ) (σ : Equiv.Perm κ) : Measurable (permute B σ) :=
  ((mulVec_cont _).measurable.comp measurable_fst).prodMk ((measurable_of_finite _).comp measurable_snd)

theorem Exchangeable.mark (h : Exchangeable ρ o B) (σ : Equiv.Perm κ) (b : Row η κ) : B *ᵥ (permute B σ b).1 = (B *ᵥ b.1) ∘ σ := by
  change B *ᵥ (whirl B σ *ᵥ b.1) = _
  rw [mulVec_mulVec, frame_whirl h.span, ← mulVec_mulVec, reads_comp]

/-- The free part of a row. -/
def still (o : Option η) (i : η) : ℝ := if o = some i then 1 else 0

/-- A row is a function of `T` and the label. -/
theorem Exchangeable.back (h : Exchangeable ρ o B) : ∀ᵐ b ∂ρ, b.1 - Bᵀ *ᵥ (B *ᵥ b.1) = still o := by
  have a : ∀ᵐ b ∂ρ, ∀ i, o = some i → b.1 i = 1 := ae_all_iff.2 fun i => by
    by_cases hi : o = some i
    · exact (h.free i hi).mono fun _ hb _ => hb
    · exact Eventually.of_forall fun _ hc => absurd hc hi
  filter_upwards [a] with b hb
  ext i
  rw [mulVec_mulVec, h.frame, Pi.sub_apply, mulVec_diagonal]
  unfold still
  by_cases hi : o = some i
  · simp [hi, hb i hi]
  · simp [hi]

/-- **The law of the row is invariant.** -/
theorem Exchangeable.turn_mp (h : Exchangeable ρ o B) (σ : Equiv.Perm κ) : MeasurePreserving (permute B σ) ρ ρ := by
  refine ⟨permute_meas B σ, ?_⟩
  let Φ : (κ → ℝ) × κ → Row η κ := fun p => (Bᵀ *ᵥ p.1 + still o, p.2)
  have mΦ : Measurable Φ := (((mulVec_cont _).measurable.comp measurable_fst).add_const _).prodMk measurable_snd
  have mT : Measurable fun b : Row η κ => B *ᵥ b.1 := (mulVec_cont _).measurable.comp measurable_fst
  have m1 : Measurable fun b : Row η κ => ((B *ᵥ b.1) ∘ σ, σ.symm b.2) :=
    (measurable_pi_iff.2 fun i => (measurable_pi_apply (σ i)).comp mT).prodMk ((measurable_of_finite _).comp measurable_snd)
  have m2 : Measurable fun b : Row η κ => (B *ᵥ b.1, b.2) := mT.prodMk measurable_snd
  have e1 : ρ.map (permute B σ) = (ρ.map fun b => ((B *ᵥ b.1) ∘ σ, σ.symm b.2)).map Φ := by
    rw [Measure.map_map mΦ m1]
    refine Measure.map_congr (h.back.mono fun b hb => ?_)
    refine Prod.ext ?_ rfl
    change whirl B σ *ᵥ b.1 = Bᵀ *ᵥ ((B *ᵥ b.1) ∘ σ) + still o
    unfold whirl
    rw [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, reads_comp, hb]
  have e2 : ρ = (ρ.map fun b => (B *ᵥ b.1, b.2)).map Φ := by
    rw [Measure.map_map mΦ m2]
    conv_lhs => rw [← Measure.map_id (μ := ρ)]
    refine Measure.map_congr (h.back.mono fun b hb => ?_)
    refine Prod.ext ?_ rfl
    change b.1 = Bᵀ *ᵥ (B *ᵥ b.1) + still o
    rw [← hb, add_sub_cancel]
  rw [e1, h.perm σ, ← e2]

theorem Exchangeable.sum (h : Exchangeable ρ o B) (x : η → ℝ) : ∑ i, (B *ᵥ x) i = 0 := by
  have := frame_flat h.span
  have e : (1 : κ → ℝ) ⬝ᵥ B *ᵥ x = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Bᵀ *ᵥ 1 = 0 from this, zero_dotProduct]
  simpa [dotProduct] using e

theorem swap_diff (u y : κ → ℝ) {a b : κ} (hab : a ≠ b) : u ⬝ᵥ y - u ⬝ᵥ (y ∘ Equiv.swap a b) = (u a - u b) * (y a - y b) := by
  have e : y - y ∘ Equiv.swap a b = (y a - y b) • (Pi.single a 1 - Pi.single b 1 : κ → ℝ) := by
    ext i
    simp only [Pi.sub_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h1 : i = a
    · subst h1; rw [Equiv.swap_apply_left, Pi.single_eq_same, Pi.single_eq_of_ne hab]; ring
    by_cases h2 : i = b
    · subst h2; rw [Equiv.swap_apply_right, Pi.single_eq_same, Pi.single_eq_of_ne h1]; ring
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]; ring
  rw [← dotProduct_sub, e, dotProduct_smul, dotProduct_sub, dotProduct_single_one, dotProduct_single_one, smul_eq_mul, mul_comm]

/-- A vector whose orbit is orthogonal to a nonzero vector with sum zero vanishes. -/
theorem orbit_zero {u y : κ → ℝ} (hu : ∑ i, u i = 0) (u0 : u ≠ 0) (hy : ∑ i, y i = 0) {c : ℝ} (h : ∀ σ : Equiv.Perm κ, u ⬝ᵥ (y ∘ σ) = c) : y = 0 := by
  obtain ⟨a, b, hab⟩ : ∃ a b, u a ≠ u b := by
    by_contra hc
    push Not at hc
    refine u0 (funext fun i => ?_)
    rw [Finset.sum_congr rfl fun j _ => hc j i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hu
    have : Nonempty κ := ⟨i⟩
    exact (mul_eq_zero.1 hu).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have ab : a ≠ b := fun hc => hab (by rw [hc])
  have same : ∀ i j, y i = y j := fun i j => by
    by_cases hij : i = j
    · rw [hij]
    obtain ⟨σ, h1, h2⟩ := pair_move ab hij
    have e := swap_diff u (y ∘ σ) ab
    rw [h σ, show (y ∘ σ) ∘ Equiv.swap a b = y ∘ ((Equiv.swap a b).trans σ) from rfl, h, sub_self] at e
    have := (mul_eq_zero.1 e.symm).resolve_left (sub_ne_zero.2 hab)
    simp only [Function.comp_apply, h1, h2] at this
    exact sub_eq_zero.1 this
  funext i
  rw [Finset.sum_congr rfl fun j _ => same j i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hy
  have : Nonempty κ := ⟨i⟩
  exact (mul_eq_zero.1 hy).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

theorem Exchangeable.mark_two (h : Exchangeable ρ o B) : MemLp (fun b : Row η κ => B *ᵥ b.1) 2 ρ := memLp_mulVec B h.two

/-- The mean of `T` is zero. -/
theorem Exchangeable.mean_zero (h : Exchangeable ρ o B) (i : κ) : ∫ b, (B *ᵥ b.1) i ∂ρ = 0 := by
  have int : ∀ i, Integrable (fun b : Row η κ => (B *ᵥ b.1) i) ρ := fun i => (memLp_pi_iff.1 h.mark_two i).integrable one_le_two
  have same : ∀ j, ∫ b, (B *ᵥ b.1) j ∂ρ = ∫ b, (B *ᵥ b.1) i ∂ρ := fun j => by
    have mp := h.turn_mp (Equiv.swap i j)
    have e := expect mp (f := fun b : Row η κ => (B *ᵥ b.1) i) (int i).aestronglyMeasurable
    rw [← e]
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    simp only [h.mark, Function.comp_apply, Equiv.swap_apply_left]
  have s : ∑ j, ∫ b, (B *ᵥ b.1) j ∂ρ = 0 := by
    rw [← integral_finsetSum _ fun j _ => int j]
    simp only [h.sum, integral_zero]
  rw [Finset.sum_congr rfl fun j _ => same j, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at s
  have : Nonempty κ := ⟨i⟩
  exact (mul_eq_zero.1 s).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- A linear function of the row, in terms of `T`. -/
theorem Exchangeable.linear (h : Exchangeable ρ o B) (v : η → ℝ) : ∀ᵐ b ∂ρ, v ⬝ᵥ b.1 = (B *ᵥ v) ⬝ᵥ (B *ᵥ b.1) + v ⬝ᵥ still o := by
  filter_upwards [h.back] with b hb
  rw [← hb, dotProduct_sub, dotProduct_mulVec v, vecMul_transpose, add_sub_cancel]

/-- No nonzero linear function of the row is constant zero. -/
theorem Exchangeable.free_of (h : Exchangeable ρ o B) {v : η → ℝ} (hv : ∀ᵐ b ∂ρ, v ⬝ᵥ b.1 = 0) : v = 0 := by
  have a1 : ∀ᵐ b ∂ρ, (B *ᵥ v) ⬝ᵥ (B *ᵥ b.1) = -(v ⬝ᵥ still o) := by
    filter_upwards [h.linear v, hv] with b b1 b2
    rw [b2] at b1; linarith
  have Bv : B *ᵥ v = 0 := by
    by_contra hc
    have a2 : ∀ᵐ b ∂ρ, ∀ σ : Equiv.Perm κ, (B *ᵥ v) ⬝ᵥ ((B *ᵥ b.1) ∘ σ) = -(v ⬝ᵥ still o) := ae_all_iff.2 fun σ => by
      filter_upwards [(h.turn_mp σ).quasiMeasurePreserving.ae a1] with b hb
      rwa [h.mark] at hb
    refine h.moves (fun hB => hc (by rw [hB, zero_mulVec])) (a2.mono fun b hb => ?_)
    exact orbit_zero (h.sum v) hc (h.sum b.1) hb
  have c0 : v ⬝ᵥ still o = 0 := by
    obtain ⟨b, hb⟩ := a1.exists
    rw [Bv, zero_dotProduct] at hb; linarith
  have e : (Bᵀ * B) *ᵥ v = 0 := by rw [← mulVec_mulVec, Bv, mulVec_zero]
  rw [h.frame] at e
  funext i
  have ei := congrFun e i
  rw [mulVec_diagonal] at ei
  by_cases hi : o = some i
  · have : v ⬝ᵥ still o = v i := by
      unfold dotProduct still
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [hi, if_neg (fun hc => hj (Option.some.inj hc).symm), mul_zero]) (fun hc => absurd (Finset.mem_univ i) hc), if_pos hi, mul_one]
    rw [← this]; exact c0
  · rw [if_neg hi, one_mul] at ei; exact ei

/-- **The setting of Corollary 10 is a special case of the general setting.** -/
theorem Exchangeable.model (h : Exchangeable ρ o B) : Model ρ o where
  two := h.two
  overlap := h.overlap
  free := h.free
  gram := fun v hv => by
    have i1 : Integrable (fun b : Row η κ => (v ⬝ᵥ b.1) ^ 2) ρ := (dot_memLp h.two v).integrable_sq
    refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) fun h0 => hv (h.free_of ?_)
    have := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) i1).1 h0.symm
    exact this.mono fun b hb => pow_eq_zero_iff two_ne_zero |>.1 hb
  sign := by
    rcases o with _ | i
    · refine Or.inr fun c hc hs => hc (h.free_of ?_)
      have z : still (none : Option η) = 0 := by funext i; simp [still]
      have l1 := h.linear c
      rw [z, dotProduct_zero] at l1
      have i1 : Integrable (fun b : Row η κ => c ⬝ᵥ b.1) ρ := (dot_memLp h.two c).integrable one_le_two
      have m : ∫ b, c ⬝ᵥ b.1 ∂ρ = 0 := by
        rw [integral_congr_ae (l1.mono fun b hb => by rw [hb, add_zero])]
        unfold dotProduct
        have int : ∀ i, Integrable (fun b : Row η κ => (B *ᵥ c) i * (B *ᵥ b.1) i) ρ := fun i => ((memLp_pi_iff.1 h.mark_two i).integrable one_le_two).const_mul _
        rw [integral_finsetSum _ fun i _ => int i]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [integral_const_mul, h.mean_zero, mul_zero]
      exact (integral_eq_zero_iff_of_nonneg_ae hs i1).1 m
    · refine Or.inl ⟨Pi.single i 1, (h.free i rfl).mono fun b hb => ?_⟩
      rw [single_one_dotProduct, hb]

/-- **The classes cannot be told apart without noise.** -/
theorem Exchangeable.no_still (h : Exchangeable ρ o B) (hB : B ≠ 0) {c : ℝ} (c0 : c ≠ 0) : ¬∀ᵐ b ∂ρ, Keeps (even κ 0) b.2 (c • (B *ᵥ b.1)) := fun hk => by
  have a : ∀ l : κ, ∀ᵐ b ∂ρ, Keeps (even κ 0) l (c • (B *ᵥ b.1)) := fun l => by
    have mS : MeasurableSet {x : η → ℝ | ¬Keeps (even κ 0) l (c • (B *ᵥ x))} :=
      ((keeps_closed (even κ 0) l).preimage (f := fun x : η → ℝ => c • (B *ᵥ x)) ((mulVec_cont B).const_smul c)).measurableSet.compl
    have := h.overlap l _ mS (measure_mono_null (fun b hb => fun hc => ?_) (ae_iff.1 hk))
    · exact this
    · obtain ⟨b1, b2⟩ := hb
      rw [← b2] at b1; exact b1 hc
  refine h.moves hB ((ae_all_iff.2 a).mono fun b hb => ?_)
  have ge : ∀ l j, 0 ≤ c * (B *ᵥ b.1) l - c * (B *ᵥ b.1) j := fun l j => by
    by_cases hj : j = l
    · rw [hj, sub_self]
    · exact hb l j hj
  have same : ∀ l j, (B *ᵥ b.1) l = (B *ᵥ b.1) j := fun l j => mul_left_cancel₀ c0 (by linarith [ge l j, ge j l])
  funext i
  have s := h.sum b.1
  rw [Finset.sum_congr rfl fun j _ => same j i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at s
  have : Nonempty κ := ⟨i⟩
  exact (mul_eq_zero.1 s).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- **Permuting a witness.** -/
theorem Meets.turn (hs : Exchangeable ρ o B) (σ : Equiv.Perm κ) {K K' : κ → Set (κ → ℝ)} (cl : ∀ l, IsClosed (K' l)) (cv : ∀ l, Convex ℝ (K' l))
    (hK : ∀ l y, y ∈ K l → y ∘ σ ∈ K' (σ.symm l)) (h : Meets ρ δ K A L) :
    Meets ρ δ K' (reads σ * A * (reads σ)ᵀ) (whirl B σ * L * (reads σ)ᵀ) := by
  obtain ⟨r, h1, h2⟩ := h
  have f := (h1.2.push (reads σ)).relabel (permute_meas B σ)
  rw [(hs.turn_mp σ).map_eq] at f
  refine f.meets cl cv (h2.mono fun ω hω => ?_)
  have e : reads σ *ᵥ (root A *ᵥ ω.1) + (whirl B σ * L * (reads σ)ᵀ)ᵀ *ᵥ (permute B σ ω.2).1 + reads σ *ᵥ r (seen A ω) = out A L r ω ∘ σ := by
    change _ + _ *ᵥ (whirl B σ *ᵥ ω.2.1) + _ = _
    rw [mulVec_mulVec _ _ (whirl B σ), transpose_mul, transpose_transpose, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc Lᵀ, whirl_gram hs.span, Matrix.mul_one,
      ← mulVec_mulVec, ← mulVec_add, ← mulVec_add, reads_comp]
    rfl
  rw [e]
  exact hK _ _ hω

theorem flat_reads {ι : Type} (σ : Equiv.Perm κ) {M : Matrix ι κ ℝ} (h : Flat M) : Flat (M * (reads σ)ᵀ) := by
  unfold Flat at h ⊢
  funext i
  have e : (M * (reads σ)ᵀ) *ᵥ 1 = fun i => ∑ j, M i (σ j) := by
    funext i; simp only [mulVec, dotProduct, mul_reads, Pi.one_apply, mul_one]
  rw [e]
  have := congrFun h i
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one] at this
  rw [← this]
  exact Equiv.sum_comp σ fun j => M i j

theorem flat_mul {ι τ : Type} [Fintype τ] (N : Matrix ι τ ℝ) {M : Matrix τ κ ℝ} (h : Flat M) : Flat (N * M) := by
  unfold Flat at h ⊢
  rw [← mulVec_mulVec, h, mulVec_zero]

/-- Permuting a witness with equal margins. -/
theorem Passes.turn (hs : Exchangeable ρ o B) (σ : Equiv.Perm κ) {t : ℝ} (h : Passes ρ δ (even κ t) A L) :
    Passes ρ δ (even κ t) (reads σ * A * (reads σ)ᵀ) (whirl B σ * L * (reads σ)ᵀ) :=
  Meets.turn (K := wedge (even κ t)) (K' := wedge (even κ t)) hs σ (wedge_closed _) (wedge_convex _) (fun l y hy j hj => by
    change t ≤ y (σ (σ.symm l)) - y (σ j)
    rw [Equiv.apply_symm_apply]
    exact hy _ fun hc => hj (by rw [← hc, Equiv.symm_apply_apply])) h

theorem Exchangeable.cost (hs : Exchangeable ρ o B) (σ : Equiv.Perm κ) (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) :
    cost o (reads σ * A * (reads σ)ᵀ) (whirl B σ * L * (reads σ)ᵀ) = MNL.cost o A L := by
  unfold MNL.cost
  rw [pen_whirl hs.frame hs.span]
  congr 1
  unfold Matrix.trace
  simp only [diag_apply, reads_entry]
  exact Equiv.sum_comp σ fun i => A i i

/-- **The optimal parameters are scalar.** The noise is a multiple of the standard normal vector with sum zero,
the signal is a multiple of `T`, and the intercept vanishes. -/
theorem Exchangeable.scalar (hs : Exchangeable ρ o B) (δ0 : 0 < δ) (hκ : 2 ≤ Fintype.card κ) (fA : Flat A) (fL : Flat L) (h : Passes ρ δ (even κ 1) A L)
    (opt : ∀ A' L', Flat A' → Flat L' → Passes ρ δ (even κ 1) A' L' → MNL.cost o A L ≤ MNL.cost o A' L') : ∃ a c : ℝ, (B = 0 → c = 0) ∧ A = a • cent κ ∧ L = c • Bᵀ := by
  have inv : ∀ σ : Equiv.Perm κ, reads σ * A * (reads σ)ᵀ = A ∧ whirl B σ * L * (reads σ)ᵀ = L := fun σ => by
    refine unique_pair hs.model δ0 hκ (v := MNL.cost o A L) opt (h.turn hs σ) h (flat_reads σ (flat_mul _ fL)) fL (hs.cost σ A L).le le_rfl
  obtain ⟨a, ha⟩ := scalar_of (M := A) (fun σ i j => by rw [← reads_entry σ A, (inv σ).1]) fA
  have iBL : ∀ (σ : Equiv.Perm κ) i j, (B * L) (σ i) (σ j) = (B * L) i j := fun σ i j => by
    have e : reads σ * (B * L) * (reads σ)ᵀ = B * L := by
      calc reads σ * (B * L) * (reads σ)ᵀ = B * whirl B σ * L * (reads σ)ᵀ := by rw [frame_whirl hs.span]; simp only [Matrix.mul_assoc]
        _ = B * (whirl B σ * L * (reads σ)ᵀ) := by simp only [Matrix.mul_assoc]
        _ = B * L := by rw [(inv σ).2]
    rw [← reads_entry σ (B * L), e]
  obtain ⟨c, hc⟩ := scalar_of iBL (flat_mul B fL)
  have Bc : Bᵀ * cent κ = Bᵀ := by
    have := congrArg transpose (frame_cent hs.span)
    rwa [transpose_mul, cent_symm] at this
  have t3 : Bᵀ * B * Bᵀ = Bᵀ := by
    have := congrArg transpose (frame_three hs.span)
    rwa [transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc] at this
  -- the free row
  have fr : (1 - Bᵀ * B) * L = 0 := by
    have key : ∀ σ : Equiv.Perm κ, (1 - Bᵀ * B) * L * (reads σ)ᵀ = (1 - Bᵀ * B) * L := fun σ => by
      have e1 : (1 - Bᵀ * B) * whirl B σ = 1 - Bᵀ * B := by
        have t : (1 - Bᵀ * B) * Bᵀ = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, t3, sub_self]
        unfold whirl
        rw [Matrix.mul_add, ← Matrix.mul_assoc, t, Matrix.zero_mul, zero_add, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, t, Matrix.zero_mul, sub_zero]
      calc (1 - Bᵀ * B) * L * (reads σ)ᵀ = (1 - Bᵀ * B) * whirl B σ * L * (reads σ)ᵀ := by rw [e1]
        _ = (1 - Bᵀ * B) * (whirl B σ * L * (reads σ)ᵀ) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [(inv σ).2]
    have fl := flat_mul (1 - Bᵀ * B) fL
    obtain ⟨F, hF⟩ : ∃ F : Matrix η κ ℝ, F = (1 - Bᵀ * B) * L := ⟨_, rfl⟩
    rw [← hF] at fl key ⊢
    ext i j
    have same : ∀ j', F i j' = F i j := fun j' => by
      have := congrFun (congrFun (key (Equiv.swap j j')) i) j
      rw [mul_reads, Equiv.swap_apply_left] at this
      exact this
    have s := fl.sum i
    rw [Finset.sum_congr rfl fun j' _ => same j', Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at s
    have : Nonempty κ := ⟨j⟩
    exact (mul_eq_zero.1 s).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have L1 : L = c • Bᵀ := by
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, Matrix.mul_assoc, hc, Matrix.mul_smul, Bc] at fr
    exact fr
  by_cases hB : B = 0
  · exact ⟨a, 0, fun _ => rfl, ha, by rw [L1, hB, transpose_zero, smul_zero, smul_zero]⟩
  · exact ⟨a, c, fun hc => absurd hc hB, ha, L1⟩

end MNL
