import Maximal
import Spread
import Split

/-! **Exactly orthonormal columns.** The largest margin does not change in the limit when the paid coefficients have orthonormal columns. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {o : Option η} {B : Matrix κ η ℝ} {δ t b : ℝ}

theorem len_mulVec_le {m d : Type} [Fintype m] [Fintype d] (E : Matrix m d ℝ) (w : d → ℝ) : len (E *ᵥ w) ≤ sqn E * len w := by
  unfold len sqn mulVec dotProduct
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (E i) w
  rw [← sq]
  refine this.trans (le_of_eq ?_)
  congr 1
  exact Finset.sum_congr rfl fun j _ => sq _

theorem keep_cent {ι : Type} {M : Matrix ι κ ℝ} (h : Flat M) : M * cent κ = M := by
  ext i j
  rw [mul_cent, h.sum i, zero_mul, sub_zero]

theorem above_gram {s : Type} {a b : ℕ} (P : Matrix (Fin a) s ℝ) (Q : Matrix (Fin b) s ℝ) : (above P Q)ᵀ * above P Q = Pᵀ * P + Qᵀ * Q := by
  ext i j
  simp [above, Matrix.mul_apply, Fin.sum_univ_add]

/-- A symmetric matrix close to the identity on the vectors with sum zero is at most `1 + e` there. -/
theorem quad_close [Nonempty κ] {G : Matrix κ κ ℝ} (fl : Flat G) (sy : Gᵀ = G) {e : ℝ} (e0 : 0 ≤ e) (he : sqn (G - cent κ) ≤ e ^ 2) (v : κ → ℝ) :
    v ⬝ᵥ G *ᵥ v ≤ (1 + e) * (v ⬝ᵥ cent κ *ᵥ v) := by
  obtain ⟨w, hw⟩ : ∃ w, w = cent κ *ᵥ v := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = G - cent κ := ⟨_, rfl⟩
  have fE : Flat E := by
    unfold Flat at fl ⊢
    rw [hE, sub_mulVec, fl, show cent κ *ᵥ 1 = 0 from cent_flat, sub_zero]
  have sE : Eᵀ = E := by rw [hE, transpose_sub, sy, cent_symm]
  have e1 : E *ᵥ v = E *ᵥ w := by rw [hw, mulVec_mulVec, keep_cent fE]
  have e2 : v ⬝ᵥ E *ᵥ v = w ⬝ᵥ E *ᵥ w := by
    calc v ⬝ᵥ E *ᵥ v = v ⬝ᵥ E *ᵥ w := by rw [e1]
      _ = (E *ᵥ v) ⬝ᵥ w := by rw [dotProduct_mulVec, ← mulVec_transpose, sE]
      _ = w ⬝ᵥ E *ᵥ w := by rw [e1, dotProduct_comm]
  have e3 : len w = v ⬝ᵥ cent κ *ᵥ v := by
    unfold len
    rw [hw, cent_dot, mulVec_mulVec, cent_sq]
  have w0 := len_nonneg w
  have a1 : (w ⬝ᵥ E *ᵥ w) ^ 2 ≤ (e * len w) ^ 2 := by
    have c1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (E *ᵥ w)
    have c2 : ∑ i, w i ^ 2 = len w := Finset.sum_congr rfl fun i _ => sq _
    have c3 : ∑ i, (E *ᵥ w) i ^ 2 = len (E *ᵥ w) := Finset.sum_congr rfl fun i _ => sq _
    rw [c2, c3] at c1
    have c4 := len_mulVec_le E w
    rw [← hE] at he
    calc (w ⬝ᵥ E *ᵥ w) ^ 2 ≤ len w * len (E *ᵥ w) := c1
      _ ≤ len w * (e ^ 2 * len w) := mul_le_mul_of_nonneg_left (c4.trans (mul_le_mul_of_nonneg_right he w0)) w0
      _ = _ := by ring
  have a2 := abs_le_of_sq_le_sq a1 (mul_nonneg e0 w0)
  have a3 : v ⬝ᵥ G *ᵥ v = v ⬝ᵥ cent κ *ᵥ v + v ⬝ᵥ E *ᵥ v := by
    rw [← dotProduct_add, ← add_mulVec, hE, add_sub_cancel]
  rw [a3, e2, ← e3]
  linarith [(abs_le.1 a2).2]

/-- **Completing a frame.** A fit with nearly orthonormal columns is scaled and completed in a block of reserved columns. -/
theorem frame_join [Nonempty κ] {n a b : ℕ} (x : Sample η κ n a) {Q : Matrix (Fin a) κ ℝ} {L : Matrix η κ ℝ} {m e C : ℝ} (h : Holds (even κ m) x Q L) (e0 : 0 ≤ e) (he : sqn (paidGram o Q L - cent κ) ≤ e ^ 2)
    (X : Matrix (Fin n) (Fin b) ℝ) {V : Matrix (Fin b) κ ℝ} (hV : Vᵀ * V = 1) (C0 : 0 ≤ C) (hC : ∀ i j, (X * V) i j ^ 2 ≤ C) :
    ∃ Q' L', Holds (even κ ((√(1 + e))⁻¹ * m - 2 * √(2 * Fintype.card κ ^ 2 * C * e))) ((x.1, beside (x.2, X)) : Sample η κ n (a + b)) Q' L' ∧ paidGram o Q' L' = cent κ := by
  obtain ⟨G, hG⟩ : ∃ G, G = paidGram o Q L := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = (√(1 + e))⁻¹ := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; positivity
  have pp : p ^ 2 * (1 + e) = 1 := by rw [hp, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  have k1 : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have fpaid : Flat (paid o L) := by
    unfold Flat
    ext i
    have := h.flatL.sum i
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply]
    unfold paid
    by_cases hi : o = some i
    · simp [hi]
    · simpa [hi] using this
  have fG : Flat G := by rw [hG]; exact (flat_mul _ h.flatQ).add (flat_mul _ fpaid)
  have sG : Gᵀ = G := by
    rw [hG]; unfold paidGram
    rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose]
  rw [← hG] at he
  obtain ⟨S, hS⟩ : ∃ S, S = cent κ - p ^ 2 • G := ⟨_, rfl⟩
  have psd : S.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · unfold IsHermitian
      rw [conjTranspose_eq_transpose_of_trivial, hS, transpose_sub, transpose_smul, sG, cent_symm]
    · rw [star_trivial, hS, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
      have := mul_le_mul_of_nonneg_left (quad_close fG sG e0 he v) (sq_nonneg p)
      rw [← mul_assoc, pp, one_mul] at this
      linarith
  have fS : Flat S := by
    unfold Flat at fG ⊢
    rw [hS, sub_mulVec, smul_mulVec, fG, show cent κ *ᵥ 1 = 0 from cent_flat, smul_zero, sub_zero]
  have trS : S.trace ≤ 2 * Fintype.card κ * e := by
    have d : ∀ i, (cent κ - G) i i ≤ e := fun i => by
      have h1 : (G - cent κ) i i ^ 2 ≤ e ^ 2 := by
        refine le_trans ?_ he
        unfold sqn
        refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, (G - cent κ) i j ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
        exact Finset.single_le_sum (f := fun j => (G - cent κ) i j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have := (abs_le.1 (abs_le_of_sq_le_sq h1 e0)).1
      rw [Matrix.sub_apply] at this ⊢
      linarith
    have t1 : (cent κ - G).trace ≤ Fintype.card κ * e := by
      unfold Matrix.trace
      refine (Finset.sum_le_sum fun i _ => d i).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have t2 : (cent κ).trace ≤ Fintype.card κ := by rw [trace_cent]; linarith
    have e1 : S = (1 - p ^ 2) • cent κ + p ^ 2 • (cent κ - G) := by rw [hS]; module
    have q1 : p ^ 2 ≤ 1 := by nlinarith [sq_nonneg p]
    have q2 : 1 - p ^ 2 ≤ e := by nlinarith [sq_nonneg p]
    rw [e1, trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
    have b1 : (1 - p ^ 2) * (cent κ).trace ≤ e * Fintype.card κ :=
      mul_le_mul q2 t2 (by rw [trace_cent]; linarith) e0
    have b2 : p ^ 2 * (cent κ - G).trace ≤ 1 * (Fintype.card κ * e) :=
      (mul_le_mul_of_nonneg_left t1 (sq_nonneg p)).trans (mul_le_mul_of_nonneg_right q1 (by positivity))
    linarith
  obtain ⟨R, hR⟩ : ∃ R, R = root S := ⟨_, rfl⟩
  have RR : Rᵀ * R = S := by rw [hR, root_symm, root_sq psd]
  have fR : Flat R := by rw [hR]; exact flat_root psd fS
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = √(2 * Fintype.card κ ^ 2 * C * e) := ⟨_, rfl⟩
  have small : ∀ i k, |(X * (V * R)) i k| ≤ τ := fun i k => by
    rw [hτ]
    refine Real.abs_le_sqrt ?_
    rw [← Matrix.mul_assoc, Matrix.mul_apply]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    have s1 : ∑ j, (X * V) i j ^ 2 ≤ Fintype.card κ * C := by
      refine (Finset.sum_le_sum fun j _ => hC i j).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have s2 : ∑ j, R j k ^ 2 ≤ 2 * Fintype.card κ * e := by
      refine le_trans ?_ trS
      rw [← RR, ← sqn_trace]
      unfold sqn
      exact Finset.sum_le_sum fun j _ => Finset.single_le_sum (f := fun k => R j k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    refine (mul_le_mul s1 s2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans (le_of_eq ?_)
    ring
  rw [← hp, ← hτ]
  refine ⟨above (p • Q) (V * R), p • L, ⟨?_, h.flatL.smul p, fun i j hj => ?_⟩, ?_⟩
  · have g1 := h.flatQ.smul p
    have g2 : Flat (V * R) := flat_mul V fR
    unfold Flat at g1 g2 ⊢
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · have := congrFun g1 i
      simpa [mulVec, dotProduct, above] using this
    · have := congrFun g2 i
      simpa [mulVec, dotProduct, above] using this
  · have es : scores ((x.1, beside (x.2, X)) : Sample η κ n (a + b)) (above (p • Q) (V * R)) (p • L) = p • scores x Q L + X * (V * R) := by
      unfold scores
      rw [beside_mul, Matrix.mul_smul, Matrix.mul_smul, smul_add]
      abel
    rw [es]
    have k := mul_le_mul_of_nonneg_left (h.keep i j hj) p0.le
    have b1 := abs_le.1 (small i (x.1 i).2)
    have b2 := abs_le.1 (small i j)
    change p * m - 2 * τ ≤ (p * scores x Q L i (x.1 i).2 + (X * (V * R)) i (x.1 i).2) - (p * scores x Q L i j + (X * (V * R)) i j)
    change p * m ≤ p * (scores x Q L i (x.1 i).2 - scores x Q L i j) at k
    linarith [b1.1, b2.2]
  · have e1 : paid o (p • L) = p • paid o L := by
      ext i j
      unfold paid
      simp only [of_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    have e2 : (V * R)ᵀ * (V * R) = S := by
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul, RR]
    have e3 : paidGram o (above (p • Q) (V * R)) (p • L) = p ^ 2 • G + S := by
      unfold paidGram
      rw [above_gram, e1, e2, hG]
      unfold paidGram
      rw [transpose_smul, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, ← sq, smul_add]
      abel
    rw [e3, hS, add_sub_cancel]

/-- **Bounded orthonormal columns exist with high probability.** -/
theorem spread_prob {N b : ℕ → ℕ} (hN : Tendsto N atTop atTop) {θ : ℝ} (θ0 : 0 < θ) (hb : Tendsto (fun j => (b j : ℝ) / N j) atTop (𝓝 θ)) {η₀ : ℝ} (η0 : 0 < η₀) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ j in atTop, (gmat (Fin (N j)) (Fin (b j))).real {X | ¬∃ V : Matrix (Fin (b j)) κ ℝ, Vᵀ * V = 1 ∧ ∀ i k, (X * V) i k ^ 2 ≤ C} ≤ η₀ := by
  obtain ⟨M, hM⟩ : ∃ M, M = 64 * (θ + 2) / η₀ := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  refine ⟨2 * M / θ, by positivity, ?_⟩
  have lN : Tendsto (fun j => (N j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hb' : Tendsto (fun j => (b j : ℝ) / N j - Fintype.card κ / N j) atTop (𝓝 θ) := by
    have := hb.sub (tendsto_const_nhds.div_atTop lN : Tendsto (fun j => (Fintype.card κ : ℝ) / N j) atTop (𝓝 0))
    rwa [sub_zero] at this
  filter_upwards [hb.eventually_lt_const (show θ < θ + 1 by linarith), hb'.eventually_const_lt (show θ / 2 < θ by linarith), lN.eventually_gt_atTop 0] with j h1 h2 n0
  rw [div_lt_iff₀ n0] at h1
  rw [← sub_div, lt_div_iff₀ n0] at h2
  obtain ⟨F, F0, iF, mF, hF⟩ := operator_bound (Fin (N j)) (Fin (b j))
  have p1 : (gmat (Fin (N j)) (Fin (b j))).real {X | M * N j ≤ F X} ≤ η₀ := by
    refine (markov F0 iF (by positivity)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    refine mF.trans ?_
    simp only [Fintype.card_fin]
    have : η₀ * (M * N j) = 64 * ((θ + 2) * N j) := by rw [hM]; field_simp
    rw [this]
    nlinarith
  refine (measureReal_mono fun X hX => ?_).trans p1
  by_contra hc
  have hc : F X < M * N j := not_le.1 hc
  refine hX ?_
  have pos : (0 : ℝ) < b j - Fintype.card κ := lt_of_le_of_lt (by positivity) h2
  have lt : Fintype.card κ < b j := by
    have : (Fintype.card κ : ℝ) < b j := by linarith
    exact_mod_cast this
  obtain ⟨V, v1, v2⟩ := spread_columns (κ := κ) X (show 0 ≤ M * N j by positivity) (fun x => by
    have := hF Unit X (Matrix.of fun i _ => x i)
    have e1 : sqn (X * Matrix.of fun i (_ : Unit) => x i) = len (X *ᵥ x) := by
      unfold sqn len
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.univ_unique, Finset.sum_singleton]
      exact sq _
    have e2 : sqn (Matrix.of fun i (_ : Unit) => x i) = len x := by
      unfold sqn len
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.univ_unique, Finset.sum_singleton]
      exact sq _
    rw [e1, e2] at this
    exact this.trans (mul_le_mul_of_nonneg_right hc.le (len_nonneg x))) (m := b j - Fintype.card κ) (by omega) (by omega)
  refine ⟨V, v1, fun i k => ?_⟩
  have := v2 i k
  rw [Nat.cast_sub lt.le] at this
  rw [le_div_iff₀ θ0]
  have n1 := mul_le_mul_of_nonneg_left h2.le (sq_nonneg ((X * V) i k))
  have n2 : (X * V) i k ^ 2 * (θ / 2) ≤ M := le_of_mul_le_mul_right (by linarith) n0
  linarith

/-- With probability tending to one there is a fit of margin `s < t` whose columns are nearly orthonormal. -/
theorem near_frames (h : Exchangeable ρ o B) (hκ : 2 ≤ Fintype.card κ) (t0 : 0 < t) (hδ : curve ρ B t = δ)
    {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ)) {s e : ℝ} (hs : s < t) (e0 : 0 < e) :
    Tendsto (fun j => (data ρ (N j) (D j)).real {x | ¬∃ Q L, Holds (even κ s) x Q L ∧ sqn (paidGram o Q L - cent κ) ≤ e}) atTop (𝓝 0) := by
  obtain ⟨b, hb, eb⟩ := curve_att h hκ t0.le
  obtain ⟨θ, θ0, l1, l2⟩ := MNL.diagonal (fun _ _ => measureReal_nonneg) fun ε ε0 => symmetric_margin h hκ t0 hδ hN hD ε0
  have hm : Tendsto (fun j => t - θ j) atTop (𝓝 t) := by
    have := (tendsto_const_nhds (x := t)).sub l1
    rwa [sub_zero] at this
  have l3 := symmetric_fits h hκ t0 hδ hb eb.symm hN hD hm (tendsto_const_nhds (x := (Fintype.card κ : ℝ) - 1)) e0
  have l4 := l2.add l3
  rw [add_zero] at l4
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ l4
  filter_upwards [hm.eventually_const_lt hs, hm.eventually_const_lt t0] with j j1 j2
  have pd := data_prob (ρ := ρ) (N j) (D j)
  refine (measureReal_mono fun x hx => ?_).trans (measureReal_union_le _ _)
  by_contra hcon
  rw [mem_union, not_or] at hcon
  obtain ⟨n1, n2⟩ := hcon
  have n1 := (not_not.1 n1).1
  unfold best at n1
  simp only [lt_iSup_iff] at n1
  obtain ⟨u, ⟨u0, Q, L, h1, h2⟩, h3⟩ := n1
  have hu : t - θ j < u := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg j2.le).1 h3
  have lower : ∀ u', u' ≤ u → Holds (even κ u') x Q L := fun u' h' => ⟨h1.flatQ, h1.flatL, fun i => (h1.keep i).mono fun _ _ _ => h'⟩
  refine hx ⟨Q, L, lower s (by linarith), ?_⟩
  by_contra hc
  exact n2 ⟨Q, L, lower _ hu.le, h2, Or.inr (Or.inr (Or.inl (not_le.1 hc).le))⟩

/-- **Exact frames reach every smaller margin.** -/
theorem exact_frames (h : Exchangeable ρ o B) (hκ : 2 ≤ Fintype.card κ) (t0 : 0 < t) (hδ : curve ρ B t = δ)
    {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ)) {s : ℝ} (hs : s < t) :
    Tendsto (fun j => (data ρ (N j) (D j)).real {x | ¬∃ Q L, Holds (even κ s) x Q L ∧ paidGram o Q L = cent κ}) atTop (𝓝 0) := by
  have ne : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨t₁, a1, a2⟩ := exists_between (max_lt hs t0)
  obtain ⟨s', b1, b2⟩ := exists_between ((le_max_left _ _).trans_lt a1)
  have t10 : 0 < t₁ := (le_max_right _ _).trans_lt a1
  obtain ⟨δ₁, hδ₁⟩ : ∃ δ₁, δ₁ = curve ρ B t₁ := ⟨_, rfl⟩
  have d0 : 0 < δ₁ := hδ₁ ▸ curve_pos h hκ t10.le
  have d1 : δ₁ < δ := by rw [hδ₁, ← hδ]; exact curve_strict h hκ (mem_Ici.2 t10.le) (mem_Ici.2 t0.le) a2
  have lN : Tendsto (fun j => (N j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hA : Tendsto (fun j => (⌊δ₁ * N j⌋₊ : ℝ) / N j) atTop (𝓝 δ₁) := (tendsto_nat_floor_mul_div_atTop d0.le).comp lN
  have hB : Tendsto (fun j => ((D j - ⌊δ₁ * N j⌋₊ : ℕ) : ℝ) / N j) atTop (𝓝 (δ - δ₁)) := by
    refine (hD.sub hA).congr' ?_
    filter_upwards [(hD.sub hA).eventually_const_lt (show 0 < δ - δ₁ by linarith), lN.eventually_gt_atTop 0] with j j1 n0
    rw [← sub_div, lt_div_iff₀ n0, zero_mul, sub_pos, Nat.cast_lt] at j1
    rw [Nat.cast_sub j1.le, sub_div]
  refine Metric.tendsto_nhds.2 fun η₀ η0 => ?_
  obtain ⟨C, C0, hC⟩ := spread_prob (κ := κ) hN (show 0 < δ - δ₁ by linarith) hB (show 0 < η₀ / 2 by positivity)
  -- the loss of margin
  obtain ⟨e, e1, e0⟩ : ∃ e : ℝ, s < (√(1 + e))⁻¹ * s' - 2 * √(2 * Fintype.card κ ^ 2 * C * e) ∧ 0 < e := by
    have c : ContinuousAt (fun e : ℝ => (√(1 + e))⁻¹ * s' - 2 * √(2 * Fintype.card κ ^ 2 * C * e)) 0 := by
      have : (√(1 + (0 : ℝ))) ≠ 0 := by simp
      fun_prop (disch := assumption)
    have l : Tendsto (fun e : ℝ => (√(1 + e))⁻¹ * s' - 2 * √(2 * Fintype.card κ ^ 2 * C * e)) (𝓝[>] 0) (𝓝 s') := by
      have := c.tendsto
      simp only [add_zero, Real.sqrt_one, inv_one, one_mul, mul_zero, Real.sqrt_zero, sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨e, h1, h2⟩ := ((l.eventually_const_lt b1).and self_mem_nhdsWithin).exists
    exact ⟨e, h1, h2⟩
  have near := near_frames h hκ t10 hδ₁.symm hN hA b2 (pow_pos e0 2)
  filter_upwards [hC, near.eventually_lt_const (show 0 < η₀ / 2 by positivity), (hD.sub hA).eventually_const_lt (show 0 < δ - δ₁ by linarith), lN.eventually_gt_atTop 0] with j j1 j2 j3 n0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  rw [← sub_div, lt_div_iff₀ n0, zero_mul, sub_pos, Nat.cast_lt] at j3
  have split : ∀ (n a b d : ℕ), d = a + b → (data ρ n a).real {x | ¬∃ Q L, Holds (even κ s') x Q L ∧ sqn (paidGram o Q L - cent κ) ≤ e ^ 2} < η₀ / 2 →
      (gmat (Fin n) (Fin b)).real {X | ¬∃ V : Matrix (Fin b) κ ℝ, Vᵀ * V = 1 ∧ ∀ i k, (X * V) i k ^ 2 ≤ C} ≤ η₀ / 2 →
      (data ρ n d).real {x | ¬∃ Q L, Holds (even κ s) x Q L ∧ paidGram o Q L = cent κ} < η₀ := by
    rintro n a b _ rfl g1 g2
    have pa := data_prob (ρ := ρ) n a
    have pg : IsProbabilityMeasure (gmat (Fin n) (Fin b)) := inferInstance
    have pp := data_prob (ρ := ρ) n (a + b)
    obtain ⟨U₁, hU₁⟩ : ∃ U₁ : Set (Sample η κ n a), U₁ = {x | ¬∃ Q L, Holds (even κ s') x Q L ∧ sqn (paidGram o Q L - cent κ) ≤ e ^ 2} := ⟨_, rfl⟩
    obtain ⟨U₂, hU₂⟩ : ∃ U₂ : Set (Matrix (Fin n) (Fin b) ℝ), U₂ = {X | ¬∃ V : Matrix (Fin b) κ ℝ, Vᵀ * V = 1 ∧ ∀ i k, (X * V) i k ^ 2 ≤ C} := ⟨_, rfl⟩
    have cover : {z : Sample η κ n a × Matrix (Fin n) (Fin b) ℝ | (z.1.1, beside (z.1.2, z.2)) ∈ {x : Sample η κ n (a + b) | ¬∃ Q L, Holds (even κ s) x Q L ∧ paidGram o Q L = cent κ}} ⊆
        U₁ ×ˢ univ ∪ univ ×ˢ U₂ := fun z hz => by
      by_contra hcon
      simp only [mem_union, mem_prod, mem_univ, and_true, true_and, not_or] at hcon
      rw [hU₁, hU₂] at hcon
      obtain ⟨c1, c2⟩ := hcon
      obtain ⟨Q, L, q1, q2⟩ := not_not.1 c1
      obtain ⟨V, v1, v2⟩ := not_not.1 c2
      obtain ⟨Q', L', r1, r2⟩ := frame_join z.1 q1 e0.le q2 z.2 v1 C0 v2
      exact hz ⟨Q', L', ⟨r1.flatQ, r1.flatL, fun i => (r1.keep i).mono fun _ _ _ => e1.le⟩, r2⟩
    have key := (data_split_le (ρ := ρ) n a b _).trans ((measure_mono cover).trans (measure_union_le _ _))
    rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul] at key
    have key2 := ENNReal.toReal_mono (by finiteness) key
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at key2
    rw [← hU₁] at g1
    rw [← hU₂] at g2
    refine lt_of_le_of_lt key2 ?_
    change (data ρ n a).real U₁ + (gmat (Fin n) (Fin b)).real U₂ < η₀
    linarith
  exact split _ _ _ _ (by omega) j2 j1

/-- The largest margin of coefficients whose paid columns are orthonormal in contrast coordinates. -/
def frameBest (o : Option η) {n d : ℕ} (x : Sample η κ n d) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 ≤ t ∧ ∃ Q L, Holds (even κ t) x Q L ∧ paidGram o Q L = cent κ), ENNReal.ofReal t

/-- An orthonormal frame has squared norm `r = k - 1`. -/
theorem frame_charge [Nonempty κ] {d : ℕ} {Q : Matrix (Fin d) κ ℝ} {L : Matrix η κ ℝ} (h : paidGram o Q L = cent κ) : charge o Q L = Fintype.card κ - 1 := by
  have := congrArg Matrix.trace h
  unfold paidGram at this
  rwa [trace_add, ← sqn_trace, ← sqn_trace, trace_cent] at this

theorem frameBest_le [Nonempty κ] {n d : ℕ} (x : Sample η κ n d) : frameBest o x ≤ best o (Fintype.card κ - 1) x :=
  iSup₂_le fun t ht => by
    obtain ⟨t0, Q, L, h1, h2⟩ := ht
    exact le_iSup₂_of_le (f := fun (t : ℝ) (_ : 0 ≤ t ∧ ∃ Q L, Holds (even κ t) x Q L ∧ charge o Q L ≤ Fintype.card κ - 1) => ENNReal.ofReal t) t ⟨t0, Q, L, h1, (frame_charge h2).le⟩ le_rfl

/-- **Corollary 10, orthonormal columns.** The best margin of an exact frame converges to the same limit `t = f⁻¹(δ)`. -/
theorem frame_margin (h : Exchangeable ρ o B) (hκ : 2 ≤ Fintype.card κ) (t0 : 0 < t) (hδ : curve ρ B t = δ)
    {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ)) {ε : ℝ} (ε0 : 0 < ε) :
    Tendsto (fun j => (data ρ (N j) (D j)).real {x | ¬(ENNReal.ofReal (t - ε) < frameBest o x ∧ frameBest o x < ENNReal.ofReal (t + ε))}) atTop (𝓝 0) := by
  have ne : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨s, s1, s2⟩ := exists_between (max_lt (show t - ε < t by linarith) t0)
  have s0 : 0 < s := (le_max_right _ _).trans_lt s1
  have l := (symmetric_margin h hκ t0 hδ hN hD ε0).add (exact_frames h hκ t0 hδ hN hD s2)
  rw [add_zero] at l
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_) l
  have pd := data_prob (ρ := ρ) (N j) (D j)
  refine (measureReal_mono fun x hx => ?_).trans (measureReal_union_le _ _)
  by_contra hcon
  rw [mem_union, not_or] at hcon
  obtain ⟨n1, n2⟩ := hcon
  obtain ⟨Q, L, h1, h2⟩ := not_not.1 n2
  refine hx ⟨?_, (frameBest_le x).trans_lt (not_not.1 n1).2⟩
  refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff s0).2 ((le_max_left _ _).trans_lt s1)) ?_
  exact le_iSup₂_of_le (f := fun (t : ℝ) (_ : 0 ≤ t ∧ ∃ Q L, Holds (even κ t) x Q L ∧ paidGram o Q L = cent κ) => ENNReal.ofReal t) s ⟨s0.le, Q, L, h1, h2⟩ le_rfl

end MNL
