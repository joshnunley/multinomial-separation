import Mixture

/-! **Beyond the first split.** Off the pair thresholds the least average loss converges to the average of the losses of
the groups, and the fitted probabilities of all labels converge to the mixture of the extended laws of the groups. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {π : Setoid κ}

/-- The best fit of one group. -/
structure Share (ρ : Measure (Row η κ)) (δ : ℝ) (π : Setoid κ) (g : Block π) (A : Matrix (Mem π g) (Mem π g) ℝ) (L : Matrix η (Mem π g) ℝ)
    (r : (Mem π g → ℝ) × Row η (Mem π g) → Mem π g → ℝ) : Prop where
  /-- A group with at least two labels solves the equations of Theorem 9 for its conditional law and its own ratio. -/
  solves : 2 ≤ Fintype.card (Mem π g) → ∃ J, Solves (part ρ (into π g)) (δ / mass ρ (into π g)) A L J r
  /-- A group with one label has zero coefficients and no loss. -/
  single : Fintype.card (Mem π g) = 1 → A = 0 ∧ L = 0 ∧ (∀ a, r a = 0) ∧ ∫ ω, loss (out A L r ω) ω.2.2 ∂(base (Mem π g) (part ρ (into π g))) = 0

theorem share_below (hρ : Model ρ o) (δ0 : 0 < δ) (off : ∀ i j : κ, i ≠ j → pairThr ρ i j ≠ δ) (g : Block (finest ρ δ)) (h : 2 ≤ Fintype.card (Mem (finest ρ δ) g)) :
    δ / mass ρ (into (finest ρ δ) g) < weakThr (part ρ (into (finest ρ δ) g)) := by
  refine group_below hρ δ0 off (f := into (finest ρ δ) g) Subtype.val_injective (fun i j hi => ?_) h
  rw [range_into] at hi ⊢
  rw [← hi, eq_comm, cls_eq]

/-- **Each group is a coercive problem with a unique best fit.** -/
theorem share_best (hρ : Model ρ o) (δ0 : 0 < δ) (off : ∀ i j : κ, i ≠ j → pairThr ρ i j ≠ δ) (g : Block (finest ρ δ)) :
    ∃ A L r, Share ρ δ (finest ρ δ) g A L r ∧ Measurable r ∧ Steep ρ δ (only (into (finest ρ δ) g) nll) ∧ Best ρ δ (only (into (finest ρ δ) g) nll) A L (stretch (into (finest ρ δ) g) r) ∧
      mean (only (into (finest ρ δ) g) nll) ρ A L (stretch (into (finest ρ δ) g) r) =
        mass ρ (into (finest ρ δ) g) * ∫ ω, loss (out A L r ω) ω.2.2 ∂(base (Mem (finest ρ δ) g) (part ρ (into (finest ρ δ) g))) := by
  have hf : Function.Injective (into (finest ρ δ) g) := Subtype.val_injective
  have hp := hρ.mass_pos (into (finest ρ δ) g)
  have pr := part_prob hp
  have hm := hρ.part hf
  have δ0' : 0 < δ / mass ρ (into (finest ρ δ) g) := div_pos δ0 hp
  have key : ∃ A L r, Share ρ δ (finest ρ δ) g A L r ∧ Steep (part ρ (into (finest ρ δ) g)) (δ / mass ρ (into (finest ρ δ) g)) nll ∧ Best (part ρ (into (finest ρ δ) g)) (δ / mass ρ (into (finest ρ δ) g)) nll A L r := by
    by_cases h : 2 ≤ Fintype.card (Mem (finest ρ δ) g)
    · have lt := share_below hρ δ0 off g h
      have δ1 : δ / mass ρ (into (finest ρ δ) g) < 1 := by have := weakThr_half hm h; linarith
      obtain ⟨A, L, r, l⟩ := likely_exists hm δ0' lt
      obtain ⟨J, s⟩ := l.solves hm δ0' δ1
      exact ⟨A, L, r, ⟨fun _ => ⟨J, s⟩, fun h1 => by omega⟩, nll_steep hm δ0' lt, l.best hm δ0' δ1⟩
    · have h1 : Fintype.card (Mem (finest ρ δ) g) = 1 := by
        have c0 : 0 < Fintype.card (Mem (finest ρ δ) g) := Fintype.card_pos
        omega
      have ss : Subsingleton (Mem (finest ρ δ) g) := Fintype.card_le_one_iff_subsingleton.1 h1.le
      obtain ⟨S, B, z⟩ := single_best (ρ := part ρ (into (finest ρ δ) g)) δ0'.le
      exact ⟨0, 0, fun _ => 0, ⟨fun h2 => by omega, fun _ => ⟨rfl, rfl, fun _ => rfl, z⟩⟩, S, B⟩
  obtain ⟨A, L, r, s, S, B⟩ := key
  exact ⟨A, L, r, s, B.fit.1, S.lift hρ, B.lift nll_toll hρ hf, stretch_mean nll_toll hρ hf B.fit⟩

/-- The mean of a function of the row and the limiting probabilities, which are the probabilities within the group of
the label, extended by zero. This is the integral against the mixture law. -/
def mixed (ρ : Measure (Row η κ)) (π : Setoid κ) (A : ∀ g : Block π, Matrix (Mem π g) (Mem π g) ℝ) (L : ∀ g : Block π, Matrix η (Mem π g) ℝ)
    (r : ∀ g : Block π, (Mem π g → ℝ) × Row η (Mem π g) → Mem π g → ℝ) (F : Row η κ × (κ → ℝ) → ℝ) : ℝ :=
  ∑ g, mass ρ (into π g) * ∫ ω, F ((ω.2.1, ω.2.2.1), plus π g (soft (out (A g) (L g) (r g) ω))) ∂(base (Mem π g) (part ρ (into π g)))

/-- On one row only the group of the label contributes. -/
theorem piece_sum (F : Row η κ × (κ → ℝ) → ℝ) (b : Row η κ) (y : ∀ g : Block π, Mem π g → ℝ) : ∑ g, piece F g (b, y g) = F (b, plus π (cls π b.2) (soft (y (cls π b.2)))) := by
  classical
  rw [Fintype.sum_eq_single (cls π b.2) fun g hg => ?_]
  · unfold piece; rw [if_pos rfl, one_mul]
  · unfold piece
    rw [if_neg fun h => hg h.symm, zero_mul]

/-- **Test functions of the full probabilities** differ from the within-group ones by the probability outside the groups. -/
theorem probs_close {n d : ℕ} {F : Row η κ × (κ → ℝ) → ℝ} {K : ℝ} (hK : ∀ b u v, |F (b, u) - F (b, v)| ≤ K * ∑ j, |u j - v j|) (x : Sample η κ n d) (Q : Matrix (Fin d) κ ℝ) (L : Matrix η κ ℝ) :
    |(n : ℝ)⁻¹ * ∑ i, F (x.1 i, soft (scores x Q L i)) - ∑ g : Block π, (n : ℝ)⁻¹ * ∑ i, piece F g (x.1 i, predictor x (cols π g Q * cent (Mem π g)) (cols π g L * cent (Mem π g)) i)| ≤
      2 * K * ((n : ℝ)⁻¹ * ∑ i, leak π (x.1 i).2 (scores x Q L i)) := by
  have e1 : ∀ i, ∑ g : Block π, piece F g (x.1 i, predictor x (cols π g Q * cent (Mem π g)) (cols π g L * cent (Mem π g)) i) =
      F (x.1 i, plus π (cls π (x.1 i).2) (soft fun j : Mem π (cls π (x.1 i).2) => scores x Q L i j.1)) := fun i => by
    rw [piece_sum F (x.1 i) fun g => predictor x (cols π g Q * cent (Mem π g)) (cols π g L * cent (Mem π g)) i]
    congr 3
    rw [predictor_cent]
    have : (predictor x (cols π (cls π (x.1 i).2) Q) (cols π (cls π (x.1 i).2) L) * cent (Mem π (cls π (x.1 i).2))) i = cent (Mem π (cls π (x.1 i).2)) *ᵥ predictor x (cols π (cls π (x.1 i).2) Q) (cols π (cls π (x.1 i).2) L) i := by
      rw [← vecMul_transpose, cent_symm]; rfl
    rw [this, soft_cent]
    rfl
  rw [← Finset.mul_sum, Finset.sum_comm, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)), mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)) (inv_nonneg.2 (Nat.cast_nonneg n))
  rw [e1]
  refine (hK _ _ _).trans (le_of_eq ?_)
  rw [leak_dist]; ring

/-- **The full likelihood off the pair thresholds.** Here `π` is the finest partition whose groups are separated. The
least average loss converges to the average loss of the groups, in which a group with one label costs nothing. Every fit
within `o_p(1)` of the infimum has the parameters and laws of the groups in centered coordinates, gives vanishing average
probability to labels outside the group of the row, and its probabilities have the mixture law. -/
theorem likelihood_groups (hρ : Model ρ o) (hκ : 2 ≤ Fintype.card κ) (δ0 : 0 < δ) (off : ∀ i j : κ, i ≠ j → pairThr ρ i j ≠ δ) (hπ : ∀ i j, π i j ↔ i = j ∨ δ < pairThr ρ i j)
    {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ)) :
    (∀ g : Block π, 2 ≤ Fintype.card (Mem π g) → δ / mass ρ (into π g) < weakThr (part ρ (into π g))) ∧
    ∃ (A : ∀ g : Block π, Matrix (Mem π g) (Mem π g) ℝ) (L : ∀ g : Block π, Matrix η (Mem π g) ℝ) (r : ∀ g : Block π, (Mem π g → ℝ) × Row η (Mem π g) → Mem π g → ℝ),
      (∀ g, Share ρ δ π g (A g) (L g) (r g)) ∧
      -- the least average loss
      (∀ ε, 0 < ε → Tendsto (fun j => (data ρ (N j) (D j)).real
        {x | ε < |minLoss x - ∑ g, mass ρ (into π g) * ∫ ω, loss (out (A g) (L g) (r g) ω) ω.2.2 ∂(base (Mem π g) (part ρ (into π g)))|}) atTop (𝓝 0)) ∧
      -- every fit within `o_p(1)` of the infimum
      ∀ e : ∀ j, Sample η κ (N j) (D j) → ℝ, (∀ θ, 0 < θ → Tendsto (fun j => (data ρ (N j) (D j)).real {x | θ < e j x}) atTop (𝓝 0)) →
        -- the parameters and laws of the groups
        (∀ g, ∀ ε, 0 < ε → Tendsto (fun j => (data ρ (N j) (D j)).real {x | ∃ Q L', avgLoss x Q L' ≤ minLoss x + e j x ∧
          (x.1, cols π g Q * cent (Mem π g), cols π g L' * cent (Mem π g), predictor x (cols π g Q * cent (Mem π g)) (cols π g L' * cent (Mem π g))) ∈
            strayed (A g) (L g) (predLaw ρ (A g) (L g) (stretch (into π g) (r g))) ε (N j) (D j)}) atTop (𝓝 0)) ∧
        -- the average probability outside the groups
        (∀ ε, 0 < ε → Tendsto (fun j => (data ρ (N j) (D j)).real {x | ∃ Q L', avgLoss x Q L' ≤ minLoss x + e j x ∧
          ε ≤ (N j : ℝ)⁻¹ * ∑ i, leak π (x.1 i).2 (scores x Q L' i)}) atTop (𝓝 0)) ∧
        -- the joint law of the rows and the fitted probabilities, tested on bounded functions
        ∀ F : Row η κ × (κ → ℝ) → ℝ, Continuous F → (∃ M, ∀ q, |F q| ≤ M) → (∃ K, ∀ b u v, |F (b, u) - F (b, v)| ≤ K * ∑ j, |u j - v j|) → ∀ ε, 0 < ε →
          Tendsto (fun j => (data ρ (N j) (D j)).real {x | ∃ Q L', avgLoss x Q L' ≤ minLoss x + e j x ∧
            ε ≤ |(N j : ℝ)⁻¹ * ∑ i, F (x.1 i, soft (scores x Q L' i)) - mixed ρ π A L r F|}) atTop (𝓝 0) := by
  have eπ : π = finest ρ δ := Setoid.ext fun i j => (hπ i j).trans (finest_iff hρ δ0 off).symm
  subst eπ
  have pd := fun j => data_prob (ρ := ρ) (N j) (D j)
  refine ⟨share_below hρ δ0 off, ?_⟩
  choose A L r sh mr S B val using share_best hρ δ0 off
  obtain ⟨π', p1, p2⟩ := ((class_partition hρ hκ).2.2.2 δ δ0 N D hN hD).2 off
  have eπ' : π' = finest ρ δ := Setoid.ext fun i j => (p1 i j).trans (finest_iff hρ δ0 off).symm
  subst eπ'
  have pos := hN.eventually_gt_atTop 0
  -- a fit within `e` of the infimum gives fits of the groups within `e` of their infima
  have pass : ∀ {n d : ℕ} (_ : 0 < n) {x : Sample η κ n d} (_ : Split (finest ρ δ) x) {Q : Matrix (Fin d) κ ℝ} {L' : Matrix η κ ℝ} {e : ℝ} (_ : avgLoss x Q L' ≤ minLoss x + e),
      (n : ℝ)⁻¹ * ∑ i, leak (finest ρ δ) (x.1 i).2 (scores x Q L' i) ≤ e ∧
      ∀ g, bill (only (into (finest ρ δ) g) nll) x.1 (predictor x (cols (finest ρ δ) g Q * cent _) (cols (finest ρ δ) g L' * cent _)) ≤ bottom (only (into (finest ρ δ) g) nll) x + e := by
    intro n d hn x sx Q L' e le
    obtain ⟨a, b⟩ := (sx.excess hn).2 Q L'
    refine ⟨a.trans (by linarith), fun g => ?_⟩
    rw [bill_cent (S g).gaps]
    exact (b g).trans (by linarith)
  refine ⟨A, L, r, sh, fun ε ε0 => ?_, fun e he => ⟨fun g ε ε0 => ?_, fun ε ε0 => ?_, fun F hF ⟨M, hM⟩ ⟨K, hK⟩ ε ε0 => ?_⟩⟩
  · -- the least loss
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Fintype.card (Block (finest ρ δ)) + 1 := ⟨_, rfl⟩
    have c0 : 0 < c := by rw [hc]; positivity
    have all := p2.add (tendsto_finsetSum Finset.univ fun g _ => (B g).bottom (S g) hρ δ0 hN hD (div_pos ε0 c0))
    rw [Finset.sum_const_zero, add_zero] at all
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) (pos.mono fun j hj => ?_) all
    refine (measureReal_mono fun x hx => ?_).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_iUnion_fintype_le _)))
    by_contra hcon
    simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_not, not_lt] at hcon
    have hx : ε < _ := hx
    refine absurd hx (not_lt.2 ?_)
    rw [(hcon.1.excess hj).1, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun g _ => ?_).trans (?_ : ∑ _g : Block (finest ρ δ), ε / c ≤ ε))
    · rw [← val]; exact hcon.2 g
    · rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ c0, Finset.card_univ, hc]
      nlinarith
  · -- the groups
    have all := p2.add ((B g).close (S g) hρ δ0 hN hD he ε0)
    rw [add_zero] at all
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) (pos.mono fun j hj => ?_) all
    refine (measureReal_mono fun x hx => ?_).trans (measureReal_union_le _ _)
    obtain ⟨Q, L', a1, a2⟩ := hx
    by_cases sx : Split (finest ρ δ) x
    · exact Or.inr ⟨_, _, flat_cent _, flat_cent _, (pass hj sx a1).2 g, a2⟩
    · exact Or.inl sx
  · -- the outside probability
    have all := p2.add (he (ε / 2) (half_pos ε0))
    rw [add_zero] at all
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) (pos.mono fun j hj => ?_) all
    refine (measureReal_mono fun x hx => ?_).trans (measureReal_union_le _ _)
    obtain ⟨Q, L', a1, a2⟩ := hx
    by_cases sx : Split (finest ρ δ) x
    · exact Or.inr (show ε / 2 < e j x by have := (pass hj sx a1).1; linarith)
    · exact Or.inl sx
  · -- the mixture
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * (Fintype.card (Block (finest ρ δ)) + 1) := ⟨_, rfl⟩
    have c0 : 0 < c := by rw [hc]; positivity
    have hK' : ∀ b u v, |F (b, u) - F (b, v)| ≤ (|K| + 1) * ∑ j, |u j - v j| := fun b u v =>
      (hK b u v).trans (mul_le_mul_of_nonneg_right ((le_abs_self K).trans (by linarith)) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    have K0 : 0 < |K| + 1 := by positivity
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = ε / (8 * (|K| + 1)) := ⟨_, rfl⟩
    have θ0 : 0 < θ := by rw [hθ]; positivity
    have all := (p2.add (he θ θ0)).add (tendsto_finsetSum Finset.univ fun g _ => (B g).tested (S g) hρ δ0 hN hD he (pieceB hF hM g) (div_pos ε0 c0))
    rw [Finset.sum_const_zero, add_zero, add_zero] at all
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) (pos.mono fun j hj => ?_) all
    refine (measureReal_mono fun x hx => ?_).trans ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) (measureReal_iUnion_fintype_le _)))
    by_contra hcon
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hcon
    obtain ⟨⟨b1, b2⟩, b3⟩ := hcon
    obtain ⟨Q, L', a1, a2⟩ := hx
    have sx : Split (finest ρ δ) x := not_not.1 b1
    have b2 : e j x ≤ θ := not_lt.1 b2
    obtain ⟨k1, k2⟩ := pass hj sx a1
    have m1 := probs_close (π := finest ρ δ) hK' x Q L'
    have m2 : ∀ g, |(N j : ℝ)⁻¹ * ∑ i, piece F g (x.1 i, predictor x (cols (finest ρ δ) g Q * cent _) (cols (finest ρ δ) g L' * cent _) i) -
        mass ρ (into (finest ρ δ) g) * ∫ ω, F ((ω.2.1, ω.2.2.1), plus (finest ρ δ) g (soft (out (A g) (L g) (r g) ω))) ∂(base (Mem (finest ρ δ) g) (part ρ (into (finest ρ δ) g)))| ≤ ε / c := fun g => by
      by_contra hc'
      refine b3 g ⟨_, _, flat_cent (cols (finest ρ δ) g Q), flat_cent (cols (finest ρ δ) g L'), k2 g, ?_⟩
      have := piece_mean (A := A g) (L := L g) hρ hF g (mr g)
      rw [← this] at hc'
      exact (not_le.1 hc').le
    have m3 : |∑ g, (N j : ℝ)⁻¹ * ∑ i, piece F g (x.1 i, predictor x (cols (finest ρ δ) g Q * cent _) (cols (finest ρ δ) g L' * cent _) i) - mixed ρ (finest ρ δ) A L r F| ≤ ε / 2 := by
      unfold mixed
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun g _ => m2 g).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ c0, Finset.card_univ, hc]
      nlinarith
    have m4 : 2 * (|K| + 1) * ((N j : ℝ)⁻¹ * ∑ i, leak (finest ρ δ) (x.1 i).2 (scores x Q L' i)) ≤ ε / 4 := by
      refine (mul_le_mul_of_nonneg_left (k1.trans b2) (by positivity)).trans (le_of_eq ?_)
      rw [hθ]; field_simp; ring
    have m5 := abs_sub_le ((N j : ℝ)⁻¹ * ∑ i, F (x.1 i, soft (scores x Q L' i))) (∑ g, (N j : ℝ)⁻¹ * ∑ i, piece F g (x.1 i, predictor x (cols (finest ρ δ) g Q * cent _) (cols (finest ρ δ) g L' * cent _) i)) (mixed ρ (finest ρ δ) A L r F)
    linarith [m1.trans m4]

end MNL
