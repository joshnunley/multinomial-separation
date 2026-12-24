import Estimates

/-! **Theorem 1.** Splits of the classes and maximum likelihood. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {n d : ℕ}

/-- **A weak separator** gives the true label a largest score on every row. -/
def Weakly (x : Sample η κ n d) (Q : Matrix (Fin d) κ ℝ) (L : Matrix η κ ℝ) : Prop := ∀ r j, scores x Q L r j ≤ scores x Q L r (x.1 r).2

/-- The conclusions of Theorem 1 for one sample and the partition `π`. -/
structure Split (π : Setoid κ) (x : Sample η κ n d) : Prop where
  /-- In every weak separator the coefficient columns are identical within each group. -/
  ties : ∀ Q L, Weakly x Q L → ∀ i j, π i j → (∀ a, Q a i = Q a j) ∧ ∀ a, L a i = L a j
  /-- One centered weak separator beats all other groups strictly on every row. -/
  beats : ∃ Q L, Flat Q ∧ Flat L ∧ Weakly x Q L ∧ ∀ r j, ¬π j (x.1 r).2 → scores x Q L r j < scores x Q L r (x.1 r).2
  /-- Each group has a unique finite maximum likelihood estimate in centered coordinates on its own rows. -/
  estimates : ∀ g : Block π, ∃! c, Estimate (into π g) x c
  /-- The infimum of the total loss is the sum of the group minima, where a group with one label costs zero. -/
  infimum : ∀ c : (g : Block π) → Matrix (Fin d) (Mem π g) ℝ × Matrix η (Mem π g) ℝ, (∀ g, Estimate (into π g) x (c g)) →
    IsGLB (range fun q : Matrix (Fin d) κ ℝ × Matrix η κ ℝ => fullLoss x q.1 q.2) (∑ g, groupLoss (into π g) x (c g).1 (c g).2) ∧
      ∀ g, Subsingleton (Mem π g) → groupLoss (into π g) x (c g).1 (c g).2 = 0
  /-- The infimum is attained exactly when there is one group. -/
  attained : (∃ Q L, ∀ Q' L', fullLoss x Q L ≤ fullLoss x Q' L') ↔ ∀ i j, π i j

/-- A strict separator of the merged labels gives a centered separator that is strict between the groups. -/
theorem Separable.lift [Nonempty κ] {π : Setoid κ} {x : Sample η κ n d} (h : Separable (regroup π x)) :
    ∃ Q L, Flat Q ∧ Flat L ∧ (∀ r j, π j (x.1 r).2 → scores x Q L r j = scores x Q L r (x.1 r).2) ∧ ∀ r j, ¬π j (x.1 r).2 → scores x Q L r j < scores x Q L r (x.1 r).2 := by
  obtain ⟨Q, L, s⟩ := h
  have e : ∀ r j, scores x (Q.submatrix id (cls π) * cent κ) (L.submatrix id (cls π) * cent κ) r j - scores x (Q.submatrix id (cls π) * cent κ) (L.submatrix id (cls π) * cent κ) r (x.1 r).2 =
      scores (regroup π x) Q L r (cls π j) - scores (regroup π x) Q L r (cls π (x.1 r).2) := fun r j => by
    change predictor x _ _ r j - predictor x _ _ r _ = _
    rw [predictor_cent, mul_cent, mul_cent, sub_sub_sub_cancel_right]
    rfl
  refine ⟨Q.submatrix id (cls π) * cent κ, L.submatrix id (cls π) * cent κ, flat_cent _, flat_cent _, fun r j hj => ?_, fun r j hj => ?_⟩
  · have := e r j
    rw [cls_eq.2 hj, sub_self] at this
    exact sub_eq_zero.1 this
  · have := e r j
    have k : scores (regroup π x) Q L r (cls π j) < scores (regroup π x) Q L r (cls π (x.1 r).2) := s r (cls π j) fun hc => hj (cls_eq.1 hc)
    linarith

/-- Rigid groups and a strict separator between them give all conclusions. -/
theorem split_of {π : Setoid κ} (hn : 0 < n) {x : Sample η κ n d} (h : ∀ g, Rigid (into π g) x) (s : Separable (regroup π x)) : Split π x := by
  have nκ : Nonempty κ := ⟨(x.1 ⟨0, hn⟩).2⟩
  obtain ⟨Q, L, f1, f2, t, b⟩ := s.lift
  have est : ∀ g : Block π, ∃! c, Estimate (into π g) x c := fun g => (h g).unique_estimate Subtype.val_injective
  refine ⟨fun Q L w i j hij => ?_, ⟨Q, L, f1, f2, fun r j => ?_, b⟩, est, fun c hc => ⟨(full_infimum hn hc t b).1, fun g hg => groupLoss_single hg x _ _⟩, ?_⟩
  · exact (h (cls π j)).ties w ⟨i, cls_eq.2 hij⟩ ⟨j, rfl⟩
  · by_cases hj : π j (x.1 r).2
    · exact (t r j hj).le
    · exact (b r j hj).le
  · choose c hc using fun g => (est g).exists
    obtain ⟨g1, g2⟩ := full_infimum hn hc t b
    rw [← g2]
    constructor
    · rintro ⟨Q', L', m⟩
      have le : IsLeast (range fun q : Matrix (Fin d) κ ℝ × Matrix η κ ℝ => fullLoss x q.1 q.2) (fullLoss x Q' L') := ⟨⟨(Q', L'), rfl⟩, by rintro _ ⟨q, rfl⟩; exact m _ _⟩
      exact ⟨Q', L', le.isGLB.unique g1⟩
    · rintro ⟨Q', L', m⟩
      exact ⟨Q', L', fun Q'' L'' => by rw [m]; exact g1.1 ⟨(Q'', L''), rfl⟩⟩

theorem splitThr_top : splitThr ρ (⊤ : Setoid κ) = 0 := le_antisymm (splitThr_le (fun _ _ => splits_top) le_rfl) splitThr_nonneg

/-- **Theorem 1 (splits and maximum likelihood).** The first three parts are the identities between the thresholds.
Then come strict separation for each partition, with coefficients of any size, and the simultaneous conclusions
for the partition given by the pair thresholds. -/
theorem class_partition (hρ : Model ρ o) (hκ : 2 ≤ Fintype.card κ) :
    (0 < weakThr ρ ∧ IsLeast {t | ∃ i j : κ, i ≠ j ∧ t = pairThr ρ i j} (weakThr ρ)) ∧
    (∀ i j : κ, i ≠ j → IsLeast {t | ∃ π : Setoid κ, ¬π i j ∧ t = splitThr ρ π} (pairThr ρ i j)) ∧
    (IsGreatest {t | ∃ i j : κ, i ≠ j ∧ t = pairThr ρ i j} (allThr ρ) ∧ allThr ρ ≤ 1 / 2) ∧
    ∀ δ : ℝ, 0 < δ → ∀ N D : ℕ → ℕ, Tendsto N atTop atTop → Tendsto (fun m => (D m : ℝ) / N m) atTop (𝓝 δ) →
      (∀ π : Setoid κ, (splitThr ρ π < δ → Tendsto (fun m => (data ρ (N m) (D m)).real {x | ¬Separable (regroup π x)}) atTop (𝓝 0)) ∧
        (δ < splitThr ρ π → Tendsto (fun m => (data ρ (N m) (D m)).real {x | Separable (regroup π x)}) atTop (𝓝 0))) ∧
      ((∀ i j : κ, i ≠ j → pairThr ρ i j ≠ δ) → ∃ π : Setoid κ, (∀ i j, π i j ↔ i = j ∨ δ < pairThr ρ i j) ∧
        Tendsto (fun m => (data ρ (N m) (D m)).real {x | ¬Split π x}) atTop (𝓝 0)) := by
  obtain ⟨a1, i₁, j₁, b1, c1⟩ := weakThr_min hρ hκ
  obtain ⟨a2, i₂, j₂, b2, c2⟩ := allThr_max hρ hκ
  refine ⟨⟨weakThr_pos hρ hκ, ⟨i₁, j₁, b1, c1.symm⟩, ?_⟩, fun i j hij => ?_, ⟨⟨⟨i₂, j₂, b2, c2.symm⟩, ?_⟩, allThr_half hρ hκ⟩, fun δ δ0 N D hN hD => ⟨fun π => ⟨fun h => separable_above hρ δ0 h hN hD, fun h => separable_below' hρ δ0 h hN hD⟩, fun off => ?_⟩⟩
  · rintro _ ⟨i, j, h, rfl⟩; exact a1 i j h
  · obtain ⟨π, p1, p2⟩ := pairThr_min hρ hij
    exact ⟨⟨π, p1, p2.symm⟩, by rintro _ ⟨π', h, rfl⟩; exact pairThr_le hρ h⟩
  · rintro _ ⟨i, j, h, rfl⟩; exact a2 i j h
  · refine ⟨finest ρ δ, fun i j => finest_iff hρ δ0 off, ?_⟩
    have t1 := separable_above hρ δ0 (finest_thr δ0) hN hD
    have t2 : ∀ g : Block (finest ρ δ), Tendsto (fun m => (data ρ (N m) (D m)).real {x | ¬Rigid (into (finest ρ δ) g) x}) atTop (𝓝 0) := fun g => by
      refine group_rigid hρ δ0 off (f := into (finest ρ δ) g) Subtype.val_injective (fun i j hi => ?_) hN hD
      rw [range_into] at hi ⊢
      rw [← hi, eq_comm, cls_eq]
    have t3 := t1.add (tendsto_finsetSum Finset.univ fun g _ => t2 g)
    rw [Finset.sum_const_zero, add_zero] at t3
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ((hN.eventually_gt_atTop 0).mono fun m hm => ?_) t3
    have sub : {x : Sample η κ (N m) (D m) | ¬Split (finest ρ δ) x} ⊆ {x | ¬Separable (regroup (finest ρ δ) x)} ∪ ⋃ g, {x | ¬Rigid (into (finest ρ δ) g) x} := fun x hx => ?_
    · exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_iUnion_fintype_le _)))
    by_contra hc
    simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_not] at hc
    exact hx (split_of hm hc.2 hc.1)

/-- A separator that is strict somewhere lowers every loss, so that no estimate exists. -/
theorem no_estimate (hn : 0 < n) {π : Setoid κ} (hπ : ∃ i j, ¬π i j) {x : Sample η κ n d} (s : Separable (regroup π x)) (Q : Matrix (Fin d) κ ℝ) (L : Matrix η κ ℝ) :
    ∃ Q' L', fullLoss x Q' L' < fullLoss x Q L := by
  have nκ : Nonempty κ := ⟨(x.1 ⟨0, hn⟩).2⟩
  obtain ⟨Q₁, L₁, -, -, t, b⟩ := s.lift
  have e : scores x (Q + Q₁) (L + L₁) = scores x Q L + scores x Q₁ L₁ := predictor_add x Q Q₁ L L₁
  have le : ∀ r j, scores x (Q + Q₁) (L + L₁) r j - scores x (Q + Q₁) (L + L₁) r (x.1 r).2 ≤ scores x Q L r j - scores x Q L r (x.1 r).2 := fun r j => by
    rw [e]
    simp only [Matrix.add_apply]
    by_cases hj : π j (x.1 r).2
    · have := t r j hj; linarith
    · have := b r j hj; linarith
  have lt : ∀ r, loss (scores x (Q + Q₁) (L + L₁) r) (x.1 r).2 < loss (scores x Q L r) (x.1 r).2 := fun r => by
    obtain ⟨j, hj⟩ : ∃ j, ¬π j (x.1 r).2 := by
      by_contra hc
      push Not at hc
      obtain ⟨i, j, hij⟩ := hπ
      exact hij (π.trans (hc i) (π.symm (hc j)))
    unfold loss MNL.normal
    refine Real.log_lt_log (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨(x.1 r).2, Finset.mem_univ _⟩) (Finset.sum_lt_sum (fun j _ => Real.exp_le_exp.2 (le r j)) ⟨j, Finset.mem_univ _, Real.exp_lt_exp.2 ?_⟩)
    rw [e]
    simp only [Matrix.add_apply]
    have := b r j hj; linarith
  exact ⟨_, _, Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun r _ => lt r⟩

/-- **The full estimate exists below `δ₀`** with high probability, and it is unique in centered coordinates. -/
theorem estimate_below (hρ : Model ρ o) (δ0 : 0 < δ) (h : δ < weakThr ρ) {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto (fun m => (D m : ℝ) / N m) atTop (𝓝 δ)) :
    Tendsto (fun m => (data ρ (N m) (D m)).real {x | ¬∃! c : Matrix (Fin (D m)) κ ℝ × Matrix η κ ℝ, (Flat c.1 ∧ Flat c.2) ∧ ∀ Q L, fullLoss x c.1 c.2 ≤ fullLoss x Q L}) atTop (𝓝 0) := by
  have nκ : Nonempty κ := ⟨(ρ.nonempty_of_neZero.some).2⟩
  have hw : within (η := η) (id : κ → κ) = univ := by ext b; simp [within]
  have hm : mass ρ (id : κ → κ) = 1 := by
    unfold mass
    rw [hw, probReal_univ]
  have hp : part ρ (id : κ → κ) = ρ := by
    have : (fun b : Row η κ => rename (Function.invFun (id : κ → κ)) b) = id := by
      funext b
      exact Prod.ext rfl (Function.leftInverse_invFun Function.injective_id b.2)
    unfold part
    rw [hw, cond_univ]
    exact (congrArg (fun f => ρ.map f) this).trans Measure.map_id
  have t := no_weak hρ δ0 (f := (id : κ → κ)) Function.injective_id (fun A L w => by
    rw [hm, hp, div_one] at w
    exact absurd (csInf_le weak_bdd ⟨δ0, A, L, w⟩) (not_le.2 h)) hN hD
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun m => measureReal_mono ?_) t
  intro x hx hr
  refine hx ?_
  have := hr.unique_estimate Function.injective_id
  have e : ∀ Q L, groupLoss (id : κ → κ) x Q L = fullLoss x Q L := fun Q L => by
    unfold groupLoss fullLoss
    refine (Finset.sum_congr (Finset.filter_true_of_mem fun r _ => ⟨_, rfl⟩) fun r _ => ?_)
    rw [show Function.invFun (id : κ → κ) (x.1 r).2 = (x.1 r).2 from Function.leftInverse_invFun Function.injective_id _]
    rfl
  unfold Estimate at this
  simp only [e] at this
  exact this

/-- **No estimate exists above `δ₀`** with high probability, also at a later threshold. -/
theorem estimate_above (hρ : Model ρ o) (hκ : 2 ≤ Fintype.card κ) (h : weakThr ρ < δ) {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto (fun m => (D m : ℝ) / N m) atTop (𝓝 δ)) :
    Tendsto (fun m => (data ρ (N m) (D m)).real {x | ∃ Q L, ∀ Q' L', fullLoss x Q L ≤ fullLoss x Q' L'}) atTop (𝓝 0) := by
  have δ0 := (weakThr_pos hρ hκ).trans h
  obtain ⟨-, i, j, hij, e⟩ := weakThr_min hρ hκ
  obtain ⟨π, p1, p2⟩ := pairThr_min hρ hij
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ((hN.eventually_gt_atTop 0).mono fun m hm => measureReal_mono ?_) (separable_above hρ δ0 (π := π) (by rw [p2, e]; exact h) hN hD)
  rintro x ⟨Q, L, w⟩ s
  obtain ⟨Q', L', lt⟩ := no_estimate hm ⟨i, j, p1⟩ s Q L
  exact absurd (w Q' L') (not_le.2 lt)

end MNL
