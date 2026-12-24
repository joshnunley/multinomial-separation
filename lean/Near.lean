import Equate

/-! **The distance to the scores that keep a margin**, in the space of scores with sum zero. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder RealInnerProductSpace

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {κ : Type} [Fintype κ] [DecidableEq κ] [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]

/-- The set `K_l(t)`: scores with sum zero in which the label `l` exceeds every rival by `t`. -/
def cone (t : ℝ) (l : κ) : Set (κ → ℝ) := {y | ∑ i, y i = 0 ∧ ∀ j, j ≠ l → t ≤ y l - y j}

/-- The squared Euclidean distance from `s` to `K_l(t)`. -/
def near (t : ℝ) (l : κ) (s : κ → ℝ) : ℝ := sInf ((fun y => len (y - s)) '' cone t l)

/-- The point `t (e_l - 1/k)` of `K_l(t)`. -/
def tip' (t : ℝ) (l : κ) : κ → ℝ := cent κ *ᵥ Pi.single l t

theorem sum_cent (y : κ → ℝ) : ∑ i, (cent κ *ᵥ y) i = 0 := by
  rcases isEmpty_or_nonempty κ with h | h
  · simp
  · have := cent_out (κ := κ) y
    simpa [dotProduct] using this

theorem cone_cent {t : ℝ} {l : κ} {y : κ → ℝ} (h : ∀ j, j ≠ l → t ≤ y l - y j) : cent κ *ᵥ y ∈ cone t l :=
  ⟨sum_cent y, fun j hj => by rw [cent_gap]; exact h j hj⟩

theorem tip_mem (t : ℝ) (l : κ) : tip' t l ∈ cone t l := cone_cent fun j hj => by simp [Pi.single_eq_of_ne hj]

theorem cone_closed (t : ℝ) (l : κ) : IsClosed (cone t l) := by
  have : cone t l = {y | ∑ i, y i = 0} ∩ {y | Keeps (even κ t) l y} := rfl
  rw [this]
  exact (isClosed_eq (by fun_prop) continuous_const).inter (keeps_closed _ l)

theorem cone_convex (t : ℝ) (l : κ) : Convex ℝ (cone t l) := fun x hx y hy a b a0 b0 hab => by
  refine ⟨?_, keeps_convex (even κ t) l hx.2 hy.2 a0 b0 hab⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.1, hy.1, mul_zero, mul_zero, add_zero]

/-- The nearest point exists. -/
theorem foot_exists (t : ℝ) (l : κ) (s : κ → ℝ) : ∃ p ∈ cone t l, ∀ y ∈ cone t l, (s - p) ⬝ᵥ (y - p) ≤ 0 := by
  let C : Set (EuclideanSpace ℝ κ) := WithLp.ofLp ⁻¹' cone t l
  have cC : IsClosed C := (cone_closed t l).preimage (PiLp.continuous_ofLp 2 _)
  have vC : Convex ℝ C := (cone_convex t l).linear_preimage (WithLp.linearEquiv 2 ℝ (κ → ℝ)).toLinearMap
  have nC : C.Nonempty := ⟨WithLp.toLp 2 (tip' t l), tip_mem t l⟩
  obtain ⟨p, hp, h⟩ := exists_norm_eq_iInf_of_complete_convex nC cC.isComplete vC (WithLp.toLp 2 s)
  have k := (norm_eq_iInf_iff_real_inner_le_zero vC hp).1 h
  refine ⟨WithLp.ofLp p, hp, fun y hy => ?_⟩
  have := k (WithLp.toLp 2 y) hy
  rw [EuclideanSpace.inner_eq_star_dotProduct] at this
  simp only [star_trivial] at this
  rw [dotProduct_comm]
  exact this

/-- The Euclidean projection `Π_{K_l(t)}(s)`. -/
def foot (t : ℝ) (l : κ) (s : κ → ℝ) : κ → ℝ := (foot_exists t l s).choose

variable {t : ℝ} {l : κ} {s : κ → ℝ}

theorem foot_mem (t : ℝ) (l : κ) (s : κ → ℝ) : foot t l s ∈ cone t l := (foot_exists t l s).choose_spec.1
theorem foot_angle (s : κ → ℝ) {y : κ → ℝ} (hy : y ∈ cone t l) : (s - foot t l s) ⬝ᵥ (y - foot t l s) ≤ 0 := (foot_exists t l s).choose_spec.2 y hy

theorem len_sub_split (a b c : κ → ℝ) : len (a - c) = len (b - c) + len (a - b) - 2 * ((c - b) ⬝ᵥ (a - b)) := by
  unfold len
  simp only [sub_dotProduct, dotProduct_sub]
  rw [dotProduct_comm b a, dotProduct_comm c a, dotProduct_comm c b]
  ring

/-- Pythagoras' inequality for the nearest point. -/
theorem foot_far (s : κ → ℝ) {y : κ → ℝ} (hy : y ∈ cone t l) : len (foot t l s - s) + len (y - foot t l s) ≤ len (y - s) := by
  have h := foot_angle s hy
  rw [len_sub_split y (foot t l s) s]
  linarith

theorem foot_le (s : κ → ℝ) {y : κ → ℝ} (hy : y ∈ cone t l) : len (foot t l s - s) ≤ len (y - s) := by
  have := foot_far s hy
  have := len_nonneg (y - foot t l s)
  linarith

/-- The nearest point is unique. -/
theorem foot_unique {p : κ → ℝ} (hp : p ∈ cone t l) (h : ∀ y ∈ cone t l, len (p - s) ≤ len (y - s)) : p = foot t l s := by
  have a1 := foot_far s hp
  have a2 := h _ (foot_mem t l s)
  exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 (le_antisymm (by change len _ ≤ 0; linarith) (len_nonneg _)))

theorem near_eq (t : ℝ) (l : κ) (s : κ → ℝ) : near t l s = len (foot t l s - s) :=
  IsLeast.csInf_eq ⟨⟨_, foot_mem t l s, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact foot_le s hy⟩

theorem near_le (s : κ → ℝ) {y : κ → ℝ} (hy : y ∈ cone t l) : near t l s ≤ len (y - s) := by
  rw [near_eq]; exact foot_le s hy

theorem near_nonneg (t : ℝ) (l : κ) (s : κ → ℝ) : 0 ≤ near t l s := by rw [near_eq]; exact len_nonneg _

theorem len_cent_le [Nonempty κ] (v : κ → ℝ) : len (cent κ *ᵥ v) ≤ len v := by
  have e : len (cent κ *ᵥ v) = v ⬝ᵥ cent κ *ᵥ v := by
    unfold len
    rw [cent_dot, mulVec_mulVec, cent_sq]
  have k : len v = len (cent κ *ᵥ v) + len (v - cent κ *ᵥ v) := by
    have : (cent κ *ᵥ v) ⬝ᵥ (v - cent κ *ᵥ v) = 0 := by rw [dotProduct_sub, dotProduct_comm]; exact sub_eq_zero.2 e.symm
    have := len_sub_split v (cent κ *ᵥ v) 0
    rw [sub_zero, sub_zero, zero_sub, neg_dotProduct] at this
    linarith
  have := len_nonneg (v - cent κ *ᵥ v)
  linarith

/-- The sum of the scores does not matter. -/
theorem near_keeps (hs : ∑ i, s i = 0) {y : κ → ℝ} (h : Keeps (even κ t) l y) : near t l s ≤ len (y - s) := by
  have ne : Nonempty κ := ⟨l⟩
  refine (near_le s (cone_cent h)).trans ?_
  have e : cent κ *ᵥ y - s = cent κ *ᵥ (y - s) := by rw [mulVec_sub, cent_fix hs]
  rw [e]
  exact len_cent_le _

theorem near_zero (h : near t l s = 0) : s ∈ cone t l := by
  rw [near_eq] at h
  have := sub_eq_zero.1 (dotProduct_self_eq_zero.1 h)
  rw [← this]
  exact foot_mem t l s

theorem cone_mono {t t' : ℝ} (h : t ≤ t') : cone t' l ⊆ cone t l := fun _ hy => ⟨hy.1, fun j hj => h.trans (hy.2 j hj)⟩

theorem near_mono {t t' : ℝ} (h : t ≤ t') (l : κ) (s : κ → ℝ) : near t l s ≤ near t' l s := by
  rw [near_eq t']; exact near_le s (cone_mono h (foot_mem t' l s))

/-- The distance grows strictly with the margin, unless the point keeps the larger margin. -/
theorem near_strict {t t' : ℝ} (h : t < t') (hs : ∑ i, s i = 0) (hn : near t l s = near t' l s) : near t' l s = 0 := by
  obtain ⟨p, hp⟩ : ∃ p, p = foot t' l s := ⟨_, rfl⟩
  have pm : p ∈ cone t' l := hp ▸ foot_mem t' l s
  obtain ⟨M, M0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ j, |(p l - p j) - (s l - s j)| ≤ M :=
    ⟨1 + ∑ j, |(p l - p j) - (s l - s j)|, by positivity, fun j => by
      have := Finset.single_le_sum (f := fun j => |(p l - p j) - (s l - s j)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      linarith⟩
  obtain ⟨u, u0, u1, hu⟩ : ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ u * M ≤ t' - t := by
    refine ⟨min 1 ((t' - t) / M), lt_min one_pos (div_pos (sub_pos.2 h) M0), min_le_left _ _, ?_⟩
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) M0.le).trans (div_mul_cancel₀ _ M0.ne').le
  have ym : p + u • (s - p) ∈ cone t l := by
    refine ⟨?_, fun j hj => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hs, pm.1]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have a1 := pm.2 j hj
      have a2 := mul_le_mul_of_nonneg_left ((abs_le.1 (hM j)).2) u0.le
      nlinarith
  have a1 := near_le s ym
  have e : p + u • (s - p) - s = (1 - u) • (p - s) := by module
  have e2 : len ((1 - u) • (p - s)) = (1 - u) ^ 2 * near t' l s := by
    rw [near_eq, ← hp]; unfold len; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [e, e2, hn] at a1
  have n0 := near_nonneg t' l s
  nlinarith [mul_nonneg u0.le n0, mul_nonneg (sub_nonneg.2 u1) (mul_nonneg u0.le n0)]

/-- Raising the margin by `u` costs little. -/
theorem near_raise (t : ℝ) (l : κ) (s : κ → ℝ) {u : ℝ} (u0 : 0 ≤ u) : near (t + u) l s ≤ (1 + u) * near t l s + (u + u ^ 2) := by
  have ne : Nonempty κ := ⟨l⟩
  obtain ⟨p, hp⟩ : ∃ p, p = foot t l s := ⟨_, rfl⟩
  have pm : p ∈ cone t l := hp ▸ foot_mem t l s
  have ym : p + tip' u l ∈ cone (t + u) l := by
    refine ⟨?_, fun j hj => ?_⟩
    · simp only [Pi.add_apply]
      rw [Finset.sum_add_distrib, pm.1, (tip_mem u l).1, add_zero]
    · have a1 := pm.2 j hj
      have a2 := (tip_mem u l).2 j hj
      simp only [Pi.add_apply]; linarith
  refine (near_le s ym).trans ?_
  have b : len (tip' u l) ≤ u ^ 2 := by
    refine (len_cent_le _).trans (le_of_eq ?_)
    unfold len; rw [single_dotProduct, Pi.single_eq_same]; ring
  have e : p + tip' u l - s = (p - s) + tip' u l := by abel
  rw [e, near_eq, ← hp]
  obtain ⟨x, hx⟩ : ∃ x, x = p - s := ⟨_, rfl⟩
  rw [← hx]
  have ex : len (x + tip' u l) = len x + 2 * (x ⬝ᵥ tip' u l) + len (tip' u l) := by
    unfold len; rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (tip' u l) x]; ring
  rw [ex]
  rcases u0.eq_or_lt with h0 | h0
  · subst h0
    have : tip' (0 : ℝ) l = 0 := by unfold tip'; rw [Pi.single_zero, mulVec_zero]
    rw [this]; simp [len]
  · have c : 0 ≤ len (u • x - tip' u l) := len_nonneg _
    have ec : len (u • x - tip' u l) = u ^ 2 * len x - 2 * u * (x ⬝ᵥ tip' u l) + len (tip' u l) := by
      unfold len; simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]; rw [dotProduct_comm (tip' u l) x]; ring
    rw [ec] at c
    have : 2 * (x ⬝ᵥ tip' u l) ≤ u * len x + u := by
      by_contra hc
      push Not at hc
      nlinarith
    linarith

/-- The nearest point depends continuously on the point. -/
theorem foot_lip (t : ℝ) (l : κ) (s s' : κ → ℝ) : len (foot t l s - foot t l s') ≤ len (s - s') := by
  have h1 := foot_angle s (foot_mem t l s')
  have h2 := foot_angle s' (foot_mem t l s)
  obtain ⟨p, hp⟩ : ∃ p, p = foot t l s := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p, p = foot t l s' := ⟨_, rfl⟩
  rw [← hp, ← hp'] at h1 h2 ⊢
  have k : len (s - s') = len (p - p') + len ((s - p) - (s' - p')) + 2 * ((p - p') ⬝ᵥ ((s - p) - (s' - p'))) := by
    unfold len
    have : s - s' = (p - p') + ((s - p) - (s' - p')) := by abel
    rw [this, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm ((s - p) - (s' - p')) (p - p')]; ring
  have k2 : (p - p') ⬝ᵥ ((s - p) - (s' - p')) = -((s - p) ⬝ᵥ (p' - p)) - (s' - p') ⬝ᵥ (p - p') := by
    rw [dotProduct_sub, dotProduct_comm _ (s - p), dotProduct_comm _ (s' - p')]
    have : p - p' = -(p' - p) := by abel
    rw [this, dotProduct_neg]
  have := len_nonneg ((s - p) - (s' - p'))
  rw [k, k2]
  linarith

theorem foot_cont (t : ℝ) (l : κ) : Continuous (foot t l) := by
  refine continuous_pi fun i => Metric.continuous_iff.2 fun s ε ε0 => ?_
  have c : Continuous fun s' : κ → ℝ => len (s' - s) := by unfold len dotProduct; fun_prop
  have h : ∀ᶠ s' in 𝓝 s, len (s' - s) < ε ^ 2 := by
    have := (c.tendsto s).eventually_lt_const (show len (s - s) < ε ^ 2 by rw [sub_self, len, zero_dotProduct]; positivity)
    exact this
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨δ, δ0, fun s' hs' => ?_⟩
  rw [Real.dist_eq]
  refine abs_lt_of_sq_lt_sq (lt_of_le_of_lt ?_ (hδ hs')) ε0.le
  refine le_trans ?_ (foot_lip t l s' s)
  unfold len dotProduct
  have := Finset.single_le_sum (f := fun i => (foot t l s' - foot t l s) i * (foot t l s' - foot t l s) i) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  refine le_trans (le_of_eq ?_) this
  simp only [Pi.sub_apply]; ring

/-- Permuting the classes permutes the nearest point. -/
theorem foot_perm (σ : Equiv.Perm κ) (t : ℝ) (l : κ) (s : κ → ℝ) : foot t (σ.symm l) (s ∘ σ) = foot t l s ∘ σ := by
  have mem : ∀ {y : κ → ℝ}, y ∈ cone t l → y ∘ σ ∈ cone t (σ.symm l) := fun {y} hy =>
    ⟨(Equiv.sum_comp σ y).trans hy.1, fun j hj => by
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
      exact hy.2 _ fun hc => hj (by rw [← hc, Equiv.symm_apply_apply])⟩
  have mem' : ∀ {y : κ → ℝ}, y ∈ cone t (σ.symm l) → y ∘ σ.symm ∈ cone t l := fun {y} hy =>
    ⟨(Equiv.sum_comp σ.symm y).trans hy.1, fun j hj => by
      simp only [Function.comp_apply]
      exact hy.2 _ fun hc => hj (σ.symm.injective hc)⟩
  have lp : ∀ y : κ → ℝ, len (y ∘ σ) = len y := fun y => Equiv.sum_comp σ fun i => y i * y i
  refine (foot_unique (mem (foot_mem t l s)) fun y hy => ?_).symm
  have h := foot_le s (mem' hy)
  have e1 : foot t l s ∘ σ - s ∘ σ = (foot t l s - s) ∘ σ := rfl
  have e2 : y - s ∘ σ = (y ∘ σ.symm - s) ∘ σ := by funext i; simp
  rw [e1, e2, lp, lp]
  exact h

end MNL
