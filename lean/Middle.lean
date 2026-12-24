import Duel

/-! **The middle comparison.** On cells where both roots are nearly constant the payoffs with a
rotation have the value of the ordinary payoff, and weak duality is applied to the finitely many
pairs of cells. -/

open MeasureTheory ProbabilityTheory Matrix Real Set Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {m d s t : Type} [Fintype m] [Fintype d] [Fintype s] [Fintype t] [DecidableEq s]

theorem sqn_mul_frame (H : Matrix d s ℝ) {O : Matrix s s ℝ} (hO : O ∈ frames s s) : sqn (H * O) = sqn H := by
  have h : Oᵀ ∈ frames s s := by
    change Oᵀᵀ * Oᵀ = 1
    rw [transpose_transpose]
    exact mul_eq_one_comm.1 hO
  rw [← sqn_transpose, transpose_mul, frame_sqn h, sqn_transpose]

theorem spin_law {O : Matrix s s ℝ} (hO : O ∈ frames s s) :
    MeasurePreserving (fun q : Matrix m s ℝ × Matrix d s ℝ => (q.1, q.2 * O)) (two m d s) (two m d s) := by
  have e := map_rmul (m := d) O (1 : Matrix s s ℝ) (by rw [show Oᵀ * O = 1 from hO, transpose_one, Matrix.one_mul])
  simp only [Matrix.mul_one] at e
  have h : MeasurePreserving (fun H : Matrix d s ℝ => H * O) (gmat d s) (gmat d s) :=
    ⟨measurable_rmul O, by rw [e]; exact Measure.map_id⟩
  exact (MeasurePreserving.id (gmat m s)).prod h

theorem mean_norm (d s : Type) [Fintype d] [Fintype s] (hd : 0 < Fintype.card d) :
    Integrable (fun H : Matrix d s ℝ => √(sqn H)) (gmat d s) ∧
      ∫ H, √(sqn H) ∂(gmat d s) ≤ √(Fintype.card d) * √(Fintype.card s + 1) := by
  obtain ⟨a, ha⟩ : ∃ z : ℝ, z = √(Fintype.card d) * √(Fintype.card s + 1) := ⟨_, rfl⟩
  have d0 : (0 : ℝ) < Fintype.card d := by exact_mod_cast hd
  have a0 : 0 < a := by rw [ha]; positivity
  have aa : a ^ 2 = Fintype.card d * (Fintype.card s + 1) := by
    rw [ha, mul_pow, sq_sqrt d0.le, sq_sqrt (by positivity)]
  have pt : ∀ H : Matrix d s ℝ, √(sqn H) ≤ (2 * a)⁻¹ * sqn H + a / 2 := fun H => by
    have h1 := sq_sqrt (sqn_nonneg H)
    have e : (2 * a)⁻¹ * sqn H + a / 2 - √(sqn H) = (2 * a)⁻¹ * (√(sqn H) - a) ^ 2 := by
      rw [sub_sq, h1]
      field_simp
      ring
    have : 0 ≤ (2 * a)⁻¹ * (√(sqn H) - a) ^ 2 := by positivity
    linarith
  have dom : Integrable (fun H : Matrix d s ℝ => (2 * a)⁻¹ * sqn H + a / 2) (gmat d s) :=
    (mean_sqn.1.const_mul _).add (integrable_const _)
  have i : Integrable (fun H : Matrix d s ℝ => √(sqn H)) (gmat d s) :=
    dom.mono' continuous_sqn.sqrt.measurable.aestronglyMeasurable (Filter.Eventually.of_forall fun H => by
      rw [Real.norm_of_nonneg (sqrt_nonneg _)]
      exact pt H)
  refine ⟨i, (integral_mono i dom pt).trans ?_⟩
  rw [integral_add (mean_sqn.1.const_mul _) (integrable_const _), integral_const_mul, mean_sqn.2, integral_const,
    probReal_univ, one_smul, ← ha]
  have h1 : (2 * a)⁻¹ * ((Fintype.card d : ℝ) * Fintype.card s) ≤ (2 * a)⁻¹ * a ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [aa]
    nlinarith
  have h2 : (2 * a)⁻¹ * a ^ 2 = a / 2 := by field_simp
  linarith

namespace Duel
variable {P R : Type} [TopologicalSpace P] [CompactSpace P] [Nonempty P] [TopologicalSpace R]
    [CompactSpace R] [Nonempty R] {Q : P → Matrix d s ℝ}
    {B : R → Matrix m s ℝ} {c : P → R → ℝ} {C l : ℝ} (h : Duel P R Q B c C) (C0 : 0 < C) (l0 : 0 < l)
include h C0 l0

/-- A rotation from a net loses little when the second root is nearly constant. -/
theorem choose_spin (hsm : Fintype.card s ≤ Fintype.card m) {D : Matrix s s ℝ} (hD : sqn D ≤ C ^ 2) {η ρ : ℝ}
    (η0 : 0 ≤ η) (ρ0 : 0 ≤ ρ) (near : ∀ b, sqn (rt (B b) - D) ≤ η ^ 2) {T : Finset (Matrix s s ℝ)}
    (net : ∀ O ∈ frames s s, ∃ O' ∈ T, sqn (O' - O) ≤ ρ ^ 2) (q : Matrix m s ℝ × Matrix d s ℝ) :
    ∃ O ∈ T, vmin (flatPay l Q B c D (q.1, q.2 * O)) ≤
      vmin (lowPay l Q B c q) + l * (C * (C * ρ) + C * η) * √(sqn q.2) := by
  have hl := h.low_pay C0 l0 hsm
  obtain ⟨p, hp⟩ := inf_att (hl.top q)
  have hp : (⨆ b, lowPay l Q B c q p b) = vmin (lowPay l Q B c q) := hp
  have cO : Continuous fun O : Matrix s s ℝ => dot (Q p) (q.2 * O * D) :=
    dot_cont.comp (continuous_const.prodMk ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const))
  obtain ⟨O, hO, hmin⟩ := (isCompact_frames (m := s) (s := s)).exists_isMinOn
    (frames_nonempty le_rfl) cO.continuousOn
  obtain ⟨O', hO', hnear⟩ := net O hO
  refine ⟨O', hO', ?_⟩
  have sQ := root_le C0.le (h.sizeQ p)
  have hf := h.flat_pay C0 l0 hD
  refine (inf_le (hf.top (q.1, q.2 * O')) p).trans (ciSup_le fun b => ?_)
  have h1 := le_sup (hl.row q p) b
  rw [hp] at h1
  refine le_trans ?_ (add_le_add_left h1 _)
  obtain ⟨W, hW, eW⟩ := nuc_rot hsm (B b) (Q p) q.2
  have h2 : dot (Q p) (q.2 * O * D) ≤ dot (Q p) (q.2 * W * D) := hmin hW
  have h3 : dot (Q p) (q.2 * O' * D) ≤ dot (Q p) (q.2 * O * D) + C * (C * ρ) * √(sqn q.2) := by
    have e : dot (Q p) (q.2 * O' * D) - dot (Q p) (q.2 * O * D) = dot (Q p) (q.2 * ((O' - O) * D)) := by
      rw [← dot_sub_right]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    have h4 := (le_abs_self _).trans (dot_le_norms (Q p) (q.2 * ((O' - O) * D)) sQ)
    have h5 : √(sqn (q.2 * ((O' - O) * D))) ≤ C * ρ * √(sqn q.2) := by
      refine norm_mul_le _ _ (by positivity) ((sqn_mul _ _).trans ?_)
      calc _ ≤ ρ ^ 2 * C ^ 2 := mul_le_mul hnear hD (sqn_nonneg _) (sq_nonneg _)
        _ = _ := by ring
    have := mul_le_mul_of_nonneg_left h5 C0.le
    linarith
  have h6 : dot (Q p) (q.2 * W * D) ≤ dot (Q p) (q.2 * W * rt (B b)) + C * η * √(sqn q.2) := by
    have e : dot (Q p) (q.2 * W * D) - dot (Q p) (q.2 * W * rt (B b)) = dot (Q p) (q.2 * W * (D - rt (B b))) := by
      rw [← dot_sub_right, Matrix.mul_sub]
    have h4 := (le_abs_self _).trans (dot_le_norms (Q p) (q.2 * W * (D - rt (B b))) sQ)
    have h5 : √(sqn (q.2 * W * (D - rt (B b)))) ≤ η * √(sqn q.2) := by
      have := norm_mul_le (q.2 * W) (D - rt (B b)) η0 (by rw [sqn_sub_comm]; exact near b)
      rwa [sqn_mul_frame _ hW] at this
    have := mul_le_mul_of_nonneg_left h5 C0.le
    linarith
  rw [eW] at h6
  have h7 : dot (Q p) (q.2 * O' * D) ≤ -nuc (B b * (Q p)ᵀ * q.2) + (C * (C * ρ) + C * η) * √(sqn q.2) := by linarith
  have h8 := mul_le_mul_of_nonneg_left h7 l0.le
  unfold flatPay lowPay
  simp only
  linarith

/-- The ordinary payoff changes little when the second root is replaced by a constant. -/
theorem zero_flat {D : Matrix s s ℝ} (hD : sqn D ≤ C ^ 2) {η : ℝ} (η0 : 0 ≤ η)
    (near : ∀ b, sqn (rt (B b) - D) ≤ η ^ 2) (q : Matrix m s ℝ × Matrix d s ℝ) :
    vmin (zeroPay l Q B c q) ≤ vmin (flatPay l Q B c D q) + l * (C * η) * √(sqn q.2) := by
  have hz := h.zero_pay C0 l0
  have hf := h.flat_pay C0 l0 hD
  have := inf_close (hz.top q) (hf.top q) (c := l * (C * η) * √(sqn q.2)) fun p =>
    sup_close (hz.row q p) (hf.row q p) fun b => by
      have e : zeroPay l Q B c q p b - flatPay l Q B c D q p b = l * dot (Q p) (q.2 * (rt (B b) - D)) := by
        unfold zeroPay flatPay
        rw [Matrix.mul_sub, dot_sub_right]
        ring
      rw [e, abs_mul, abs_of_pos l0, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((dot_le_norms _ _ (root_le C0.le (h.sizeQ p))).trans ?_) l0.le
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_mul_le _ _ η0 (near b)) C0.le
  have := (abs_le.1 this).2
  unfold vmin
  linarith

end Duel

/-- **One cell.** When the root of the maximizing player is nearly constant, the payoff with a
rotation has at least the value of the ordinary payoff. -/
theorem cell_low (s : Type) [Fintype s] [DecidableEq s] {C K ε : ℝ} (C0 : 0 < C) (K0 : 0 < K) (ε0 : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ (m d : Type) [Fintype m] [Fintype d], Fintype.card s ≤ Fintype.card m →
      0 < Fintype.card d → ∀ l : ℝ, 0 < l → l ≤ l₀ → l * √(Fintype.card d) ≤ K →
      ∀ (P R : Type) [TopologicalSpace P] [CompactSpace P] [Nonempty P] [TopologicalSpace R]
        [CompactSpace R] [Nonempty R] (Q : P → Matrix d s ℝ) (B : R → Matrix m s ℝ) (c : P → R → ℝ),
        Duel P R Q B c C → ∀ D : Matrix s s ℝ, sqn D ≤ C ^ 2 → (∀ b, sqn (rt (B b) - D) ≤ η ^ 2) →
        ∫ q, vmin (zeroPay l Q B c q) ∂(two m d s) ≤ ∫ q, vmin (lowPay l Q B c q) ∂(two m d s) + ε := by
  classical
  obtain ⟨S, hS⟩ : ∃ z : ℝ, z = √(Fintype.card s + 1) := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; positivity
  obtain ⟨ρ, hρ⟩ : ∃ z : ℝ, z = ε / (4 * (C * C * K * S)) := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  obtain ⟨η, hη⟩ : ∃ z : ℝ, z = ε / (8 * (C * K * S)) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  obtain ⟨T, hTs, hT⟩ := (isCompact_frames (m := s) (s := s)).elim_nhds_subcover
    (fun O => {O' | sqn (O - O') < ρ ^ 2}) fun O _ =>
      (isOpen_lt (continuous_sqn.comp (continuous_const.sub continuous_id)) continuous_const).mem_nhds (by
        change sqn (O - O) < _
        rw [sub_self, sqn_zero]
        positivity)
  have net : ∀ O ∈ frames s s, ∃ O' ∈ T, sqn (O' - O) ≤ ρ ^ 2 := fun O hO => by
    obtain ⟨O', h1, h2⟩ := mem_iUnion₂.1 (hT hO)
    exact ⟨O', h1, le_of_lt h2⟩
  have Tn : T.Nonempty := by
    obtain ⟨O, h, _⟩ := net 1 (by simp [frames])
    exact ⟨O, h⟩
  have card0 : (0 : ℝ) < T.card := by exact_mod_cast Tn.card_pos
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = C ^ 2 * (2 + √(Fintype.card s)) := ⟨_, rfl⟩
  have z0 : 0 < z := by rw [hz]; positivity
  refine ⟨η, η0, ε / (4 * (T.card * (2 * z))), by positivity, fun m d _ _ hsm hd l l0 hl hK P R _ _ _ _ _ _ Q B c h D hD near => ?_⟩
  have hlow := (h.low_pay C0 l0 hsm).vmin_conc (slope_pos s l0 C0)
  have hzero := (h.zero_pay C0 l0).vmin_conc (slope_pos s l0 C0)
  have hflat := (h.flat_pay C0 l0 hD).vmin_conc (slope_pos s l0 C0)
  obtain ⟨iN, mN⟩ := mean_norm d s hd
  have iN2 : Integrable (fun q : Matrix m s ℝ × Matrix d s ℝ => √(sqn q.2)) (two m d s) := iN.comp_snd (gmat m s)
  have mN2 : ∫ q, √(sqn q.2) ∂(two m d s) ≤ √(Fintype.card d) * S := by
    unfold two
    rw [integral_fun_snd (f := fun H : Matrix d s ℝ => √(sqn H)), probReal_univ, one_smul, hS]
    exact mN
  -- step one: the constant root
  have s1 : ∫ q, vmin (zeroPay l Q B c q) ∂(two m d s) ≤
      ∫ q, vmin (flatPay l Q B c D q) ∂(two m d s) + l * (C * η) * (√(Fintype.card d) * S) := by
    refine (integral_mono hzero.int (hflat.int.add (iN2.const_mul (l * (C * η))))
      fun q => h.zero_flat C0 l0 hD η0.le near q).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hflat.int (iN2.const_mul _), integral_const_mul]
    have := mul_le_mul_of_nonneg_left mN2 (show 0 ≤ l * (C * η) by positivity)
    linarith
  -- step two: finitely many rotations
  have : Nonempty T := Tn.to_subtype
  have fl (O : T) : (fun q : Matrix m s ℝ × Matrix d s ℝ => vmin (flatPay l Q B c D (q.1, q.2 * O.1))) =
      fun q => vmin (flatPay l Q B c (O.1 * D) q) := by
    funext q
    congr 1
    funext p b
    unfold flatPay
    simp only [Matrix.mul_assoc]
  have conc (O : T) : Conc (two m d s) (fun q => vmin (flatPay l Q B c D (q.1, q.2 * O.1))) (slope s l C) := by
    rw [fl]
    exact (h.flat_pay C0 l0 (by rw [frame_sqn (hTs _ O.2)]; exact hD)).vmin_conc (slope_pos s l0 C0)
  have same (O : T) : ∫ q, vmin (flatPay l Q B c D q) ∂(two m d s) ≤
      ∫ q : Matrix m s ℝ × Matrix d s ℝ, vmin (flatPay l Q B c D (q.1, q.2 * O.1)) ∂(two m d s) := by
    have mp := spin_law (m := m) (d := d) (hTs _ O.2)
    have := integral_map (μ := two m d s) mp.measurable.aemeasurable
      (f := fun q => vmin (flatPay l Q B c D q)) (by rw [mp.map_eq]; exact hflat.mem.1)
    rw [mp.map_eq] at this
    exact this.le
  have s2 := Conc.min_mean conc (slope_pos s l0 C0).le same
    (g := fun q => vmin (lowPay l Q B c q) + l * (C * (C * ρ) + C * η) * √(sqn q.2))
    (hlow.int.add (iN2.const_mul _)) fun q => by
      obtain ⟨O, hO, hle⟩ := h.choose_spin C0 l0 hsm hD η0.le ρ0.le near net q
      exact ⟨⟨O, hO⟩, hle⟩
  rw [integral_add hlow.int (iN2.const_mul _), integral_const_mul, Fintype.card_coe] at s2
  have s3 := mul_le_mul_of_nonneg_left mN2 (show 0 ≤ l * (C * (C * ρ) + C * η) by positivity)
  have s4 : (T.card : ℝ) * (2 * slope s l C) ≤ ε / 4 := by
    rw [le_div_iff₀ (by positivity)] at hl
    unfold slope
    rw [← hz]
    linarith
  have a1 : l * (C * η) * (√(Fintype.card d) * S) ≤ ε / 8 := by
    calc _ = (l * √(Fintype.card d)) * (C * η * S) := by ring
      _ ≤ K * (C * η * S) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = _ := by rw [hη]; field_simp
  have a2 : l * (C * (C * ρ) + C * η) * (√(Fintype.card d) * S) ≤ ε / 4 + ε / 8 := by
    calc _ = (l * √(Fintype.card d)) * (C * C * ρ * S + C * η * S) := by ring
      _ ≤ K * (C * C * ρ * S + C * η * S) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = _ := by rw [hη, hρ]; field_simp
  linarith

end MNL
