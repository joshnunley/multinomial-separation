import Tight

/-! **Exact minimizers.** With all classes present a unit margin fit of least cost exists. Its paid
coefficients are unique, and it stays optimal when a row without tight comparisons is deleted. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ] {o : Option η} {n d : ℕ}

/-- An exact minimizer of the cost among unit margin fits. -/
def Exact (o : Option η) (x : Sample η κ n d) (Q : Matrix (Fin d) κ ℝ) (L : Matrix η κ ℝ) : Prop :=
  Holds (even κ 1) x Q L ∧ ∀ Q' L', Holds (even κ 1) x Q' L' → charge o Q L ≤ charge o Q' L'

theorem Exact.least {x : Sample η κ n d} {Q : Matrix (Fin d) κ ℝ} {L : Matrix η κ ℝ} (h : Exact o x Q L) : leastCost o x = ENNReal.ofReal (charge o Q L) := by
  refine le_antisymm (iInf_le_of_le Q (iInf_le_of_le L (iInf_le _ h.1))) ?_
  exact le_iInf fun Q' => le_iInf fun L' => le_iInf fun h' => ENNReal.ofReal_le_ofReal (h.2 Q' L' h')

theorem Flat.add {ι : Type} {M M' : Matrix ι κ ℝ} (h : Flat M) (h' : Flat M') : Flat (M + M') := by
  unfold Flat at *
  rw [add_mulVec, h, h', add_zero]

theorem scores_middle (x : Sample η κ n d) (Q Q' : Matrix (Fin d) κ ℝ) (L L' : Matrix η κ ℝ) (a b : ℝ) :
    scores x (a • Q + b • Q') (a • L + b • L') = a • scores x Q L + b • scores x Q' L' := by
  unfold scores
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, smul_add, smul_add]
  abel

theorem Keeps.middle {m : κ → κ → ℝ} {l : κ} {y y' : κ → ℝ} (h : Keeps m l y) (h' : Keeps m l y') {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (hab : a + b = 1) :
    Keeps m l (a • y + b • y') := wedge_convex m l h h' a0 b0 hab

theorem charge_middle (Q Q' : Matrix (Fin d) κ ℝ) (L L' : Matrix η κ ℝ) {a b : ℝ} (hab : a + b = 1) :
    charge o (a • Q + b • Q') (a • L + b • L') = a * charge o Q L + b * charge o Q' L' - a * b * (sqn (Q - Q') + sqn (paid o L - paid o L')) := by
  unfold charge pen
  have e : paid o (a • L + b • L') = a • paid o L + b • paid o L' := by
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
    simp only [paid, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [e, sqn_middle _ _ hab, sqn_middle _ _ hab]
  ring

theorem sqn_zero {ι τ : Type} [Fintype ι] [Fintype τ] {M : Matrix ι τ ℝ} (h : sqn M = 0) : M = 0 := by
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).1 h i (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h1 j (Finset.mem_univ j)
  exact (pow_eq_zero_iff two_ne_zero).1 h2

/-- **The paid coefficients of a minimizer are unique.** -/
theorem Exact.unique {x : Sample η κ n d} {Q Q' : Matrix (Fin d) κ ℝ} {L L' : Matrix η κ ℝ} (h : Exact o x Q L) (h' : Exact o x Q' L') :
    Q = Q' ∧ paid o L = paid o L' := by
  have hm : Holds (even κ 1) x ((1 / 2 : ℝ) • Q + (1 / 2 : ℝ) • Q') ((1 / 2 : ℝ) • L + (1 / 2 : ℝ) • L') :=
    ⟨(h.1.flatQ.smul _).add (h'.1.flatQ.smul _), (h.1.flatL.smul _).add (h'.1.flatL.smul _), fun i => by
      rw [scores_middle]
      exact (h.1.keep i).middle (h'.1.keep i) (by norm_num) (by norm_num) (by norm_num)⟩
  have c1 := h.2 _ _ hm
  have c2 := h'.2 _ _ h.1
  rw [charge_middle Q Q' L L' (by norm_num)] at c1
  have s1 := sqn_nonneg (Q - Q')
  have s2 := sqn_nonneg (paid o L - paid o L')
  have z1 : sqn (Q - Q') = 0 := by linarith
  have z2 : sqn (paid o L - paid o L') = 0 := by linarith
  exact ⟨sub_eq_zero.1 (sqn_zero z1), sub_eq_zero.1 (sqn_zero z2)⟩

/-- The sample without one row. -/
def erase (i : Fin (n + 1)) (x : Sample η κ (n + 1) d) : Sample η κ n d := (fun j => x.1 (i.succAbove j), fun j => x.2 (i.succAbove j))

theorem scores_row (x : Sample η κ n d) (Q : Matrix (Fin d) κ ℝ) (L : Matrix η κ ℝ) (i : Fin n) : scores x Q L i = Qᵀ *ᵥ x.2 i + Lᵀ *ᵥ (x.1 i).1 := by
  ext j
  simp only [scores, Matrix.add_apply, Matrix.mul_apply, Pi.add_apply, mulVec, dotProduct, transpose_apply, marks, of_apply]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem scores_erase (x : Sample η κ (n + 1) d) (Q : Matrix (Fin d) κ ℝ) (L : Matrix η κ ℝ) (i : Fin (n + 1)) (j : Fin n) :
    scores (erase i x) Q L j = scores x Q L (i.succAbove j) := by
  rw [scores_row, scores_row]
  rfl

/-- **Deleting a row without tight comparisons** keeps a minimizer. -/
theorem Exact.erase {x : Sample η κ (n + 1) d} {Q : Matrix (Fin d) κ ℝ} {L : Matrix η κ ℝ} (h : Exact o x Q L) {i : Fin (n + 1)}
    (hi : ¬Tight (x.1 i).2 (scores x Q L i)) : Exact o (erase i x) Q L := by
  refine ⟨⟨h.1.flatQ, h.1.flatL, fun j => ?_⟩, fun Q' L' h' => ?_⟩
  · rw [scores_erase]
    exact h.1.keep (i.succAbove j)
  · by_contra hc
    rw [not_le] at hc
    -- a short step keeps the margins of the deleted row
    have ev : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, j ≠ (x.1 i).2 → 1 < ((1 - t) • scores x Q L i + t • scores x Q' L' i) (x.1 i).2 - ((1 - t) • scores x Q L i + t • scores x Q' L' i) j := by
      refine eventually_all.2 fun j => ?_
      by_cases hj : j = (x.1 i).2
      · exact Eventually.of_forall fun _ h => absurd hj h
      · have c : Continuous fun t : ℝ => ((1 - t) • scores x Q L i + t • scores x Q' L' i) (x.1 i).2 - ((1 - t) • scores x Q L i + t • scores x Q' L' i) j := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          fun_prop
        have g : 1 < ((1 - (0 : ℝ)) • scores x Q L i + (0 : ℝ) • scores x Q' L' i) (x.1 i).2 - ((1 - (0 : ℝ)) • scores x Q L i + (0 : ℝ) • scores x Q' L' i) j := by
          rw [sub_zero, one_smul, zero_smul, add_zero]
          by_contra hn
          exact hi ⟨j, hj, not_lt.1 hn⟩
        exact (c.continuousAt.eventually_const_lt g).mono fun _ g _ => g
    obtain ⟨t, h1, h2⟩ := ((ev.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and (Ioo_mem_nhdsGT one_pos)).exists
    have ho : Holds (even κ 1) x ((1 - t) • Q + t • Q') ((1 - t) • L + t • L') := by
      refine ⟨(h.1.flatQ.smul _).add (h'.flatQ.smul _), (h.1.flatL.smul _).add (h'.flatL.smul _), fun k => ?_⟩
      rw [scores_middle]
      rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
      · exact fun j hj => (h1 j hj).le
      · have g := h'.keep j
        rw [scores_erase] at g
        exact (h.1.keep (i.succAbove j)).middle g (sub_nonneg.2 h2.2.le) h2.1.le (by ring)
    have c1 := h.2 _ _ ho
    rw [charge_middle Q Q' L L' (by ring)] at c1
    have s1 := sqn_nonneg (Q - Q')
    have s2 := sqn_nonneg (paid o L - paid o L')
    have s3 : 0 ≤ (1 - t) * t * (sqn (Q - Q') + sqn (paid o L - paid o L')) := mul_nonneg (mul_nonneg (sub_nonneg.2 h2.2.le) h2.1.le) (add_nonneg s1 s2)
    nlinarith [h2.1]

theorem Fine.mono {p₀ M M' : ℝ} (hM : M ≤ M') {τ : Rows η κ n} (h : Fine o p₀ M τ) : Fine o p₀ M' τ :=
  ⟨h.one, h.size.trans (mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg _)), h.many⟩

/-- **A minimizer exists** when some fit exists and all classes occur. -/
theorem exact_exists {p₀ M : ℝ} (p0 : 0 < p₀) (hn : 0 < n) {x : Sample η κ n d} (hf : Fine o p₀ M x.1) (h : ∃ Q L, Holds (even κ 1) x Q L) :
    ∃ Q L, Exact o x Q L := by
  obtain ⟨Q₀, L₀, h0⟩ := h
  obtain ⟨c, hc⟩ : ∃ c, c = charge o Q₀ L₀ := ⟨_, rfl⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- the scores of the noise part are bounded for this sample
  obtain ⟨M', h1, h2⟩ : ∃ M', M ≤ M' ∧ sqn x.2 * |c| ≤ M' * n := ⟨max M (sqn x.2 * |c| / n), le_max_left _ _, by
    rw [← div_le_iff₀ n0]; exact le_max_right _ _⟩
  have b1 : ∀ p : Matrix (Fin d) κ ℝ × Matrix η κ ℝ, Holds (even κ 1) x p.1 p.2 ∧ charge o p.1 p.2 ≤ c → sqn p.1 ≤ |c| := fun p hp => by
    have := pen_nonneg o p.2
    have h2 := hp.2
    unfold charge at h2
    linarith [le_abs_self c]
  have b2 : ∀ p : Matrix (Fin d) κ ℝ × Matrix η κ ℝ, Holds (even κ 1) x p.1 p.2 ∧ charge o p.1 p.2 ≤ c → sqn p.2 ≤ c + ∑ _j : κ, (1 + 2 * √(2 * (M' + M' * |c|)) / p₀) ^ 2 := fun p hp => by
    refine offers_bound (m := even κ 1) (B := 1) p0 (fun _ _ => by simp [even]) zero_le_one hn (p := (x.1, p.1, p.2, scores x p.1 p.2)) ⟨hp.1.flatQ, hp.1.flatL, hp.1.keep, hp.2⟩ (hf.mono h1) ?_
    have e : scores x p.1 p.2 - marks x.1 * p.2 = x.2 * p.1 := by unfold scores; rw [add_sub_cancel_right]
    change sqn (scores x p.1 p.2 - marks x.1 * p.2) ≤ _
    rw [e]
    refine (MNL.sqn_mul _ _).trans (le_trans ?_ h2)
    exact mul_le_mul_of_nonneg_left (b1 p hp) (sqn_nonneg _)
  let S : Set (Matrix (Fin d) κ ℝ × Matrix η κ ℝ) := {p | Holds (even κ 1) x p.1 p.2 ∧ charge o p.1 p.2 ≤ c}
  have cc : Continuous fun p : Matrix (Fin d) κ ℝ × Matrix η κ ℝ => charge o p.1 p.2 :=
    (continuous_sqn.comp continuous_fst).add (continuous_sqn.comp ((paid_cont o).comp continuous_snd))
  have cS : IsClosed S := by
    have c0 : Continuous fun p : Matrix (Fin d) κ ℝ × Matrix η κ ℝ => (x.1, p.1, p.2, scores x p.1 p.2) :=
      continuous_const.prodMk (continuous_fst.prodMk (continuous_snd.prodMk ((continuous_const.matrix_mul continuous_fst).add (continuous_const.matrix_mul continuous_snd))))
    have := (offers_closed o (even κ 1) c n d).preimage c0
    convert this using 1
    ext p
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1.flatQ, h1.flatL, h1.keep, h2⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩
  have kS : IsCompact S := by
    refine ((compact_sqn (isClosed_le continuous_sqn continuous_const) (b := |c|) fun _ h => h).prod
      (compact_sqn (isClosed_le continuous_sqn continuous_const) (b := c + ∑ _j : κ, (1 + 2 * √(2 * (M' + M' * |c|)) / p₀) ^ 2) fun _ h => h)).of_isClosed_subset cS fun p hp => ⟨b1 p hp, b2 p hp⟩
  obtain ⟨p, hp, hm⟩ := kS.exists_isMinOn ⟨(Q₀, L₀), h0, hc.ge⟩ cc.continuousOn
  refine ⟨p.1, p.2, hp.1, fun Q' L' h' => ?_⟩
  by_cases hl : charge o Q' L' ≤ c
  · exact hm (show (Q', L') ∈ S from ⟨h', hl⟩)
  · exact hp.2.trans (not_le.1 hl).le

end MNL
