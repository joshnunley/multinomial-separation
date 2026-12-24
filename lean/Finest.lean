import Rigid

/-! **Strict separation of merged labels on the sample**: it holds above the threshold of the partition and fails
below it, with coefficients of any size. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ G : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {n d : ℕ}

/-- Some coefficients, of any size, give the true label the strictly largest score on every row. -/
def Separable (x : Sample η κ n d) : Prop := ∃ (Q : Matrix (Fin d) κ ℝ) (L : Matrix η κ ℝ), ∀ r j, j ≠ (x.1 r).2 → scores x Q L r j < scores x Q L r (x.1 r).2

/-- The sample with the labels merged by the partition `π`. All rows are kept. -/
def regroup (π : Setoid κ) (x : Sample η κ n d) : Sample η (Block π) n d := (fun r => rename (cls π) (x.1 r), x.2)

theorem regroup_mp (π : Setoid κ) (n d : ℕ) : MeasurePreserving (regroup π) (data ρ n d) (data (merge (cls π) ρ) n d) :=
  (measurePreserving_pi (fun _ : Fin n => ρ) (fun _ : Fin n => merge (cls π) ρ) fun _ => merge_mp _).prod (MeasurePreserving.id _)

theorem regroup_le (π : Setoid κ) (n d : ℕ) (S : Set (Sample η (Block π) n d)) : (data ρ n d).real {x | regroup π x ∈ S} ≤ (data (merge (cls π) ρ) n d).real S :=
  ENNReal.toReal_mono (measure_ne_top _ _) ((regroup_mp π n d).measure_preimage_le S)

/-- **Strict separation above the threshold.** -/
theorem separable_above (hρ : Model ρ o) (δ0 : 0 < δ) {π : Setoid κ} (h : splitThr ρ π < δ) {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ)) : Tendsto (fun j => (data ρ (N j) (D j)).real {x | ¬Separable (regroup π x)}) atTop (𝓝 0) := by
  have hm := hρ.merge (cls_onto (π := π))
  have fin : worth (merge (cls π) ρ) o δ (even (Block π) 1) < ⊤ := worth_finite.2 (splits_iff.1 ((splits_above δ0).2 h))
  have t := upper_cost hm δ0 hN hD fin (lt_add_one _)
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_) t
  refine (measureReal_mono fun x hx => ?_).trans (regroup_le π (N j) (D j) _)
  rintro ⟨Q, L, h1, -⟩
  refine hx ⟨Q, L, fun r j hj => ?_⟩
  have : (1 : ℝ) ≤ scores (regroup π x) Q L r _ - scores (regroup π x) Q L r j := h1.keep r j hj
  linarith

variable [Fintype G] [DecidableEq G] [Nonempty G] [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **The groups of the finest partition are rigid** with high probability. -/
theorem group_rigid (hρ : Model ρ o) (δ0 : 0 < δ) (off : ∀ i j : κ, i ≠ j → pairThr ρ i j ≠ δ) {f : G → κ} (hf : Function.Injective f)
    (grp : ∀ i j, i ∈ range f → (finest ρ δ i j ↔ j ∈ range f)) {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ)) :
    Tendsto (fun j => (data ρ (N j) (D j)).real {x | ¬Rigid f x}) atTop (𝓝 0) := by
  by_cases hG : 2 ≤ Fintype.card G
  · have pr := part_prob (hρ.mass_pos f)
    refine no_weak hρ δ0 hf (fun A L w => ?_) hN hD
    exact absurd (csInf_le weak_bdd ⟨div_pos δ0 (hρ.mass_pos f), A, L, w⟩) (not_le.2 (group_below hρ δ0 off hf grp hG))
  · have one : ∀ i j : G, i = j := fun i j => Fintype.card_le_one_iff.1 (by omega) i j
    have z : ∀ {ι : Type} (M : Matrix ι G ℝ), Flat M → M = 0 := fun M hM => by
      ext a j
      have := hM.sum a
      rwa [Finset.sum_eq_single j (fun b _ hb => absurd (one b j) hb) fun hc => absurd (Finset.mem_univ j) hc] at this
    have : ∀ j, {x : Sample η κ (N j) (D j) | ¬Rigid f x} = ∅ := fun j => eq_empty_iff_forall_notMem.2 fun x hx => hx fun Q L h1 h2 _ => ⟨z Q h1, z L h2⟩
    simp only [this, measureReal_empty]
    exact tendsto_const_nhds

/-- **A rigid group with two labels excludes strict separation**, since strict separation is open. -/
theorem Rigid.not_separable {f : G → κ} (hf : Function.Injective f) {x : Sample η κ n d} (h : Rigid f x) (hd : 0 < d) {i i' : G} (hi : i ≠ i') : ¬Separable x := by
  rintro ⟨Q, L, s⟩
  obtain ⟨E, hE⟩ : ∃ E : Matrix (Fin d) κ ℝ, E = Matrix.single ⟨0, hd⟩ (f i) 1 := ⟨_, rfl⟩
  have e : ∀ (t : ℝ) r j, scores x (Q + t • E) L r j = scores x Q L r j + t * scores x E 0 r j := fun t r j => by
    have a1 : scores x (Q + t • E) L = predictor x (Q + t • E) (L + t • (0 : Matrix η κ ℝ)) := by rw [smul_zero, add_zero]; rfl
    rw [a1, predictor_add, predictor_smul]; rfl
  have ev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ r j, j ≠ (x.1 r).2 → scores x (Q + t • E) L r j < scores x (Q + t • E) L r (x.1 r).2 := by
    refine eventually_all.2 fun r => eventually_all.2 fun j => ?_
    by_cases hj : j = (x.1 r).2
    · exact Eventually.of_forall fun t hc => absurd hj hc
    · simp only [e]
      have c1 : Continuous fun t : ℝ => scores x Q L r j + t * scores x E 0 r j := by fun_prop
      have c2 : Continuous fun t : ℝ => scores x Q L r (x.1 r).2 + t * scores x E 0 r (x.1 r).2 := by fun_prop
      have := (c1.tendsto 0).eventually_lt (c2.tendsto 0) (by simpa using s r j hj)
      exact this.mono fun t ht _ => ht
  obtain ⟨t, h1, h2⟩ := ((ev.filter_mono nhdsWithin_le_nhds : ∀ᶠ t in 𝓝[≠] (0 : ℝ), _).and self_mem_nhdsWithin).exists
  have weak : ∀ {Q'' : Matrix (Fin d) κ ℝ}, (∀ r j, j ≠ (x.1 r).2 → scores x Q'' L r j < scores x Q'' L r (x.1 r).2) → ∀ r j, scores x Q'' L r j ≤ scores x Q'' L r (x.1 r).2 := fun w r j => by
    by_cases hj : j = (x.1 r).2
    · rw [hj]
    · exact (w r j hj).le
  have t1 := (h.ties (weak s) i i').1 ⟨0, hd⟩
  have t2 := (h.ties (weak h1) i i').1 ⟨0, hd⟩
  have v1 : E ⟨0, hd⟩ (f i) = 1 := by rw [hE, Matrix.single_apply_same]
  have v2 : E ⟨0, hd⟩ (f i') = 0 := by rw [hE]; exact Matrix.single_apply_of_col_ne _ _ (fun hc => hi (hf hc)) _
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, v1, v2, t1, mul_one, mul_zero] at t2
  exact h2 (show t = 0 by linarith)

/-- Strict separation survives additional feature columns. -/
theorem separable_more (n a b : ℕ) : (data ρ n a).real {x | Separable x} ≤ (data ρ n (a + b)).real {x | Separable x} := by
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  have h1 : data ρ n a {x | Separable x} = ((data ρ n a).prod (gmat (Fin n) (Fin b))) ({x | Separable x} ×ˢ univ) := by
    rw [Measure.prod_prod, measure_univ, mul_one]
  rw [h1]
  refine (measure_mono ?_).trans ((data_split (ρ := ρ) n a b).measure_preimage_le {x | Separable x})
  rintro ⟨x, Z⟩ ⟨⟨Q, L, s⟩, -⟩
  refine ⟨above Q 0, L, ?_⟩
  have e : scores ((x.1, beside (x.2, Z)) : Sample η κ n (a + b)) (above Q 0) L = scores x Q L := by
    unfold scores
    rw [beside_mul, Matrix.mul_zero, add_zero]
  change ∀ r j, j ≠ (x.1 r).2 → scores ((x.1, beside (x.2, Z)) : Sample η κ n (a + b)) (above Q 0) L r j < scores ((x.1, beside (x.2, Z)) : Sample η κ n (a + b)) (above Q 0) L r (x.1 r).2
  rw [e]
  exact s

/-- The number of additional columns that raise the ratio by `u`. -/
theorem raise {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ)) {u : ℝ} (u0 : 0 ≤ u) :
    Tendsto (fun j => ((D j + ⌊u * N j⌋₊ : ℕ) : ℝ) / N j) atTop (𝓝 (δ + u)) := by
  have h1 : Tendsto (fun j => (⌊u * N j⌋₊ : ℝ) / N j) atTop (𝓝 u) := (tendsto_nat_floor_mul_div_atTop u0).comp (tendsto_natCast_atTop_atTop.comp hN)
  refine (hD.add h1).congr fun j => ?_
  push_cast
  rw [add_div]

/-- **No strict separation of all classes below the threshold**, with coefficients of any size. -/
theorem separable_below (hρ : Model ρ o) (δ0 : 0 < δ) (h : δ < allThr ρ) {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ)) : Tendsto (fun j => (data ρ (N j) (D j)).real {x | Separable x}) atTop (𝓝 0) := by
  have hκ : 2 ≤ Fintype.card κ := by
    by_contra hc
    have : (⊥ : Setoid κ) = ⊤ := Setoid.ext fun i j => ⟨fun _ => trivial, fun _ => Fintype.card_le_one_iff.1 (by omega) i j⟩
    have s : splitThr ρ (⊥ : Setoid κ) < δ := (splits_above δ0).1 (this ▸ splits_top)
    rw [splitThr_bot] at s
    exact lt_asymm s h
  -- a larger ratio that is no pair threshold
  obtain ⟨μ, ⟨m1, m2⟩, m3⟩ := ((Ioo_infinite h).sdiff (Set.finite_range fun p : κ × κ => pairThr ρ p.1 p.2)).nonempty
  have μ0 : 0 < μ := δ0.trans m1
  have off : ∀ i j : κ, i ≠ j → pairThr ρ i j ≠ μ := fun i j _ hc => m3 ⟨(i, j), hc⟩
  obtain ⟨-, i, j, hij, e⟩ := allThr_max hρ hκ
  have rel : finest ρ μ i j := (finest_iff hρ μ0 off).2 (Or.inr (by rw [e]; exact m2))
  let f : {k : κ // finest ρ μ i k} → κ := Subtype.val
  have : Nonempty {k : κ // finest ρ μ i k} := ⟨⟨i, (finest ρ μ).refl i⟩⟩
  have dec : DecidablePred fun k => finest ρ μ i k := Classical.decPred _
  have grp : ∀ a b, a ∈ range f → (finest ρ μ a b ↔ b ∈ range f) := by
    rintro _ b ⟨a, rfl⟩
    exact ⟨fun h => ⟨⟨b, (finest ρ μ).trans a.2 h⟩, rfl⟩, by rintro ⟨b, rfl⟩; exact (finest ρ μ).trans ((finest ρ μ).symm a.2) b.2⟩
  have hD' := raise hN hD (sub_nonneg.2 m1.le)
  rw [add_sub_cancel] at hD'
  have t := group_rigid hρ μ0 off (f := f) Subtype.val_injective grp hN hD'
  have pos : ∀ᶠ j in atTop, 0 < D j + ⌊(μ - δ) * N j⌋₊ := by
    filter_upwards [hD'.eventually_const_lt μ0] with j hj
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0, Nat.cast_zero, zero_div] at hj
    exact lt_irrefl _ hj
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) (pos.mono fun m hm => ?_) t
  refine (separable_more (N m) (D m) ⌊(μ - δ) * N m⌋₊).trans (measureReal_mono fun x hx hr => ?_)
  exact hr.not_separable Subtype.val_injective hm (i := ⟨i, (finest ρ μ).refl i⟩) (i' := ⟨j, rel⟩) (fun hc => hij (congrArg Subtype.val hc)) hx

/-- **No strict separation of a partition below its threshold.** -/
theorem separable_below' (hρ : Model ρ o) (δ0 : 0 < δ) {π : Setoid κ} (h : δ < splitThr ρ π) {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ)) : Tendsto (fun j => (data ρ (N j) (D j)).real {x | Separable (regroup π x)}) atTop (𝓝 0) :=
  squeeze_zero (fun _ => measureReal_nonneg) (fun j => regroup_le π (N j) (D j) {x | Separable x}) (separable_below (hρ.merge (cls_onto (π := π))) δ0 h hN hD)

end MNL
