import Saddle

/-! **Convex losses (Corollary 5).** For a loss that is convex in the weights and the output
together, the comparison with one common rotation is exact. -/

open MeasureTheory ProbabilityTheory Matrix Real Set Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {m d s t : Type} [Fintype m] [Fintype d] [Fintype s] [Fintype t] [DecidableEq s]

/-- The outputs of size at most `r`. -/
def ball (m s : Type) [Fintype m] [Fintype s] (r : ℝ) : Set (Matrix m s ℝ) := {Y | sqn Y ≤ r ^ 2}

theorem ball_compact (r : ℝ) : IsCompact (ball m s r) :=
  compact_sqn (isClosed_le continuous_sqn continuous_const) fun _ h => h

theorem ball_zero (r : ℝ) : (0 : Matrix m s ℝ) ∈ ball m s r := by
  change sqn 0 ≤ _; rw [sqn_zero]; positivity

theorem ball_convex {r : ℝ} (r0 : 0 ≤ r) : Convex ℝ (ball m s r) := by
  intro A hA B hB a b a0 b0 hab
  have h1 : √(sqn A) ≤ r := root_le r0 hA
  have h2 : √(sqn B) ≤ r := root_le r0 hB
  have h3 : sqn (a • A + b • B) = a ^ 2 * sqn A + 2 * (a * b) * dot A B + b ^ 2 * sqn B := by
    unfold sqn dot
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h4 : dot A B ≤ r * r := (le_abs_self _).trans ((abs_dot_le A B).trans
    (mul_le_mul h1 h2 (sqrt_nonneg _) r0))
  change sqn _ ≤ r ^ 2
  have hA : sqn A ≤ r ^ 2 := hA
  have hB : sqn B ≤ r ^ 2 := hB
  rw [h3]
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * (a * b) by positivity)
  have h6 := mul_le_mul_of_nonneg_left hA (sq_nonneg a)
  have h7 := mul_le_mul_of_nonneg_left hB (sq_nonneg b)
  have h8 : (a + b) ^ 2 * r ^ 2 = r ^ 2 := by rw [hab]; ring
  nlinarith

/-- The best pairing with a matrix of bounded size is the norm. -/
theorem ball_dual (r : ℝ) (Z : Matrix m s ℝ) :
    ∃ B ∈ ball m s r, dot B Z = r * √(sqn Z) := by
  by_cases hz : sqn Z = 0
  · refine ⟨0, ball_zero r, ?_⟩
    rw [hz, sqrt_zero, mul_zero]
    unfold dot; simp
  · have pz : 0 < √(sqn Z) := sqrt_pos.2 (lt_of_le_of_ne (sqn_nonneg _) (Ne.symm hz))
    have e : ∀ a : ℝ, sqn (a • Z) = a ^ 2 * sqn Z ∧ dot (a • Z) Z = a * sqn Z := fun a => by
      unfold sqn dot
      simp only [Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
      exact ⟨Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring,
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring⟩
    have sq' := sq_sqrt (sqn_nonneg Z)
    refine ⟨(r / √(sqn Z)) • Z, ?_, ?_⟩
    · change sqn _ ≤ _
      rw [(e _).1, div_pow, sq']
      exact le_of_eq (div_mul_cancel₀ _ hz)
    · rw [(e _).2]
      nth_rewrite 2 [← sq']
      rw [sq, ← mul_assoc, div_mul_cancel₀ _ pz.ne']

/-- A loss with a cap on the output, as a game: the minimizing player chooses the weights and an
output `Y`, the other player punishes a difference with the actual output. -/
def capped {P : Type} (f : P → Matrix m s ℝ → ℝ) (l : ℝ) (r r' : ℝ) (p : P × ball m s r) (b : ball m s r') : ℝ :=
  f p.1 p.2 - l * dot b.1 p.2.1

theorem capped_value {P : Type} [TopologicalSpace P] [CompactSpace P] [Nonempty P] {f : P → Matrix m s ℝ → ℝ}
    {l r C : ℝ} (l0 : 0 ≤ l) (C0 : 0 ≤ C) (p : P) (Y : ball m s r) (A : Matrix m s ℝ) :
    (⨆ b : ball m s C, (capped f l r C (p, Y) b + l * dot b.1 A)) = f p Y + l * (C * √(sqn (A - Y.1))) := by
  have : Nonempty (ball m s C) := ⟨⟨0, ball_zero C⟩⟩
  have : CompactSpace (ball m s C) := isCompact_iff_compactSpace.1 (ball_compact C)
  have e : ∀ b : ball m s C, capped f l r C (p, Y) b + l * dot b.1 A = f p Y + l * dot b.1 (A - Y.1) := fun b => by
    unfold capped
    rw [dot_sub_right]; ring
  simp only [e]
  refine le_antisymm (ciSup_le fun b => ?_) ?_
  · have h1 := (le_abs_self _).trans (dot_le_norms b.1 (A - Y.1) (root_le C0 b.2))
    have := mul_le_mul_of_nonneg_left h1 l0
    linarith
  · obtain ⟨B, hB, e⟩ := ball_dual C (A - Y.1)
    rw [← e]
    exact le_sup (φ := fun b : ball m s C => f p Y + l * dot b.1 (A - Y.1))
      (continuous_const.add (continuous_const.mul (dot_cont.comp (continuous_subtype_val.prodMk continuous_const))))
      (⟨B, hB⟩ : ball m s C)

theorem sqn_neg' (A : Matrix m s ℝ) : sqn (-A) = sqn A := by
  unfold sqn; simp

/-- Some capped output is nearly as good as the actual one. -/
theorem cap_near {P : Type} {f : P → Matrix m s ℝ → ℝ} {l r C : ℝ} (l0 : 0 ≤ l) (C0 : 0 ≤ C) (r0 : 0 < r)
    (hf : ∀ p A B, |f p A - f p B| ≤ l * (C * √(sqn (A - B)))) (p : P) (A : Matrix m s ℝ) :
    ∃ Y : ball m s r, f p Y + l * (C * √(sqn (A - Y.1))) ≤ f p A + 2 * (l * (C * (sqn A / r))) := by
  by_cases h : sqn A ≤ r ^ 2
  · refine ⟨⟨A, h⟩, ?_⟩
    have : 0 ≤ 2 * (l * (C * (sqn A / r))) := by have := sqn_nonneg A; positivity
    simp only [sub_self, sqn_zero, sqrt_zero, mul_zero, add_zero]
    linarith
  · refine ⟨⟨0, ball_zero r⟩, ?_⟩
    have h1 := (abs_le.1 (hf p 0 A)).2
    rw [zero_sub, sqn_neg'] at h1
    have h2 : √(sqn A) ≤ sqn A / r := by
      have h3 : r ≤ √(sqn A) := by
        rw [← sqrt_sq r0.le]; exact sqrt_le_sqrt (not_le.1 h).le
      rw [le_div_iff₀ r0]
      nlinarith [mul_self_sqrt (sqn_nonneg A), sqrt_nonneg (sqn A)]
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 C0) l0
    simp only [sub_zero]
    linarith

section capgame
variable {P : Type} [TopologicalSpace P] [CompactSpace P] [Nonempty P] {Q : P → Matrix d s ℝ}
  {f : P → Matrix m s ℝ → ℝ} {l r C : ℝ}

theorem cap_duel (hc : Continuous fun z : P × Matrix m s ℝ => f z.1 z.2) (hQ : Continuous Q)
    (sQ : ∀ p, sqn (Q p) ≤ C ^ 2) :
    Duel (P × ball m s r) (ball m s C) (fun p => Q p.1) (fun b => b.1) (capped f l r C) C where
  contQ := hQ.comp continuous_fst
  contB := continuous_subtype_val
  contc := by
    have c1 : Continuous fun x : (P × ball m s r) × ball m s C => f x.1.1 x.1.2.1 :=
      hc.comp (f := fun x : (P × ball m s r) × ball m s C => (x.1.1, x.1.2.1)) (by fun_prop)
    have c2 : Continuous fun x : (P × ball m s r) × ball m s C => dot x.2.1 x.1.2.1 :=
      dot_cont.comp (f := fun x : (P × ball m s r) × ball m s C => (x.2.1, x.1.2.1)) (by fun_prop)
    exact c1.sub (continuous_const.mul c2)
  sizeQ p := sQ p.1
  sizeB b := b.2

/-- The cap on the output changes a minimum little. -/
theorem cap_gap {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [Nonempty Z] {g : Z → P} {A : Z → Matrix m s ℝ}
    (l0 : 0 ≤ l) (C0 : 0 ≤ C) (r0 : 0 < r) (hf : ∀ p A B, |f p A - f p B| ≤ l * (C * √(sqn (A - B))))
    (c1 : Continuous fun z => f (g z) (A z))
    (c2 : Continuous fun z : Z × ball m s r => f (g z.1) z.2.1 + l * (C * √(sqn (A z.1 - z.2.1)))) {S : ℝ}
    (hS : ∀ z, sqn (A z) ≤ S) :
    |(⨅ z : Z × ball m s r, (f (g z.1) z.2.1 + l * (C * √(sqn (A z.1 - z.2.1))))) - ⨅ z, f (g z) (A z)| ≤
      2 * (l * (C * (S / r))) := by
  have : Nonempty (ball m s r) := ⟨⟨0, ball_zero r⟩⟩
  have : CompactSpace (ball m s r) := isCompact_iff_compactSpace.1 (ball_compact r)
  obtain ⟨z, hz⟩ := inf_att c1
  have low : (⨅ z, f (g z) (A z)) ≤
      ⨅ z : Z × ball m s r, (f (g z.1) z.2.1 + l * (C * √(sqn (A z.1 - z.2.1)))) :=
    le_ciInf fun w => (inf_le c1 w.1).trans (by have := (abs_le.1 (hf (g w.1) (A w.1) w.2.1)).2; linarith)
  obtain ⟨Y, hY⟩ := cap_near l0 C0 r0 hf (g z) (A z)
  have up := (inf_le c2 (z, Y)).trans hY
  have h1 : 2 * (l * (C * (sqn (A z) / r))) ≤ 2 * (l * (C * (S / r))) := by
    have := div_le_div_of_nonneg_right (hS z) r0.le
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this C0) l0
    linarith
  have hz : f (g z) (A z) = ⨅ z, f (g z) (A z) := hz
  rw [hz] at up
  have h2 : 0 ≤ 2 * (l * (C * (S / r))) := by
    have := (sqn_nonneg (A z)).trans (hS z)
    positivity
  exact abs_le.2 ⟨by linarith, by linarith⟩

end capgame

theorem dot_lin (B M N : Matrix m s ℝ) (a b : ℝ) : dot B (a • M + b • N) = a * dot B M + b * dot B N := by
  unfold dot
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The capped game of a convex loss has a value. -/
theorem cap_value {E : Type} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {D : Set E} (cD : Convex ℝ D) (kD : IsCompact D) (nD : D.Nonempty)
    {Q : E →ₗ[ℝ] Matrix d s ℝ} {f : E → Matrix m s ℝ → ℝ} {l r C : ℝ} (r0 : 0 ≤ r) (C0 : 0 ≤ C)
    (hc : Continuous fun z : D × Matrix m s ℝ => f z.1 z.2) (hQ : Continuous fun p : D => Q p)
    (cf : ConvexOn ℝ (D ×ˢ (univ : Set (Matrix m s ℝ))) (fun z => f z.1 z.2)) (X : Matrix m d ℝ) :
    vmin (primPay l (fun p : D × ball m s r => Q p.1) (fun b : ball m s C => b.1) (capped (fun p : D => f p) l r C) X) ≤
      vmax (primPay l (fun p : D × ball m s r => Q p.1) (fun b : ball m s C => b.1) (capped (fun p : D => f p) l r C) X) := by
  let F : E × Matrix m s ℝ → Matrix m s ℝ → ℝ := fun z b => f z.1 z.2 - l * dot b z.2 + l * dot b (X * Q z.1)
  have hF : Continuous fun z : ↥(D ×ˢ ball m s r) × ball m s C => F z.1 z.2 := by
    have g1 : Continuous fun z : ↥(D ×ˢ ball m s r) × ball m s C => (⟨z.1.1.1, z.1.2.1⟩ : D) :=
      Continuous.subtype_mk (by fun_prop) _
    have g2 : Continuous fun z : ↥(D ×ˢ ball m s r) × ball m s C => z.1.1.2 := by fun_prop
    have g3 : Continuous fun z : ↥(D ×ˢ ball m s r) × ball m s C => z.2.1 := by fun_prop
    have g4 : Continuous fun z : ↥(D ×ˢ ball m s r) × ball m s C => X * Q z.1.1.1 :=
      continuous_const.matrix_mul (hQ.comp g1)
    exact ((hc.comp (g1.prodMk g2)).sub (continuous_const.mul (dot_cont.comp (g3.prodMk g2)))).add
      (continuous_const.mul (dot_cont.comp (g3.prodMk g4)))
  have key := value_exists (cD.prod (ball_convex (m := m) (s := s) r0)) (kD.prod (ball_compact r))
    (nD.prod ⟨0, ball_zero r⟩) (ball_convex C0) (ball_compact C) ⟨0, ball_zero C⟩ hF
    (fun b _ => by
      refine ⟨cD.prod (ball_convex r0), fun z hz w hw a b' a0 b0 hab => ?_⟩
      have h1 := cf.2 (x := z) ⟨hz.1, mem_univ _⟩ (y := w) ⟨hw.1, mem_univ _⟩ a0 b0 hab
      have h2 : dot b (X * Q (a • z.1 + b' • w.1)) = a * dot b (X * Q z.1) + b' * dot b (X * Q w.1) := by
        rw [map_add, map_smul, map_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, dot_lin]
      have h3 := dot_lin b z.2 w.2 a b'
      simp only [F, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 ⊢
      rw [h2, h3]
      nlinarith)
    (fun z _ => by
      refine ⟨ball_convex C0, fun b _ w _ a b' a0 b0 hab => le_of_eq ?_⟩
      simp only [F, smul_eq_mul]
      rw [dot_comm (a • b + b' • w), dot_comm (a • b + b' • w), dot_lin, dot_lin, dot_comm z.2, dot_comm z.2,
        dot_comm (X * Q z.1), dot_comm (X * Q z.1)]
      have : f z.1 z.2 = a * f z.1 z.2 + b' * f z.1 z.2 := by rw [← add_mul, hab, one_mul]
      linarith)
  let e : D × ball m s r ≃ ↥(D ×ˢ ball m s r) := (Equiv.Set.prod D (ball m s r)).symm
  have e1 : vmin (primPay l (fun p : D × ball m s r => Q p.1) (fun b : ball m s C => b.1) (capped (fun p : D => f p) l r C) X) =
      vmin (fun (z : ↥(D ×ˢ ball m s r)) (b : ball m s C) => F z b) :=
    e.iInf_congr fun z => rfl
  have e2 : vmax (primPay l (fun p : D × ball m s r => Q p.1) (fun b : ball m s C => b.1) (capped (fun p : D => f p) l r C) X) =
      vmax (fun (z : ↥(D ×ˢ ball m s r)) (b : ball m s C) => F z b) :=
    iSup_congr fun b => e.iInf_congr fun z => rfl
  rw [e1, e2]
  exact key

theorem mean_three {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g h : Ω → ℝ} (a b : ℝ) (i1 : Integrable f μ)
    (i2 : Integrable g μ) (i3 : Integrable h μ) : Integrable (fun x => f x + a * g x + b * h x) μ ∧
      ∫ x, (f x + a * g x + b * h x) ∂μ = ∫ x, f x ∂μ + a * ∫ x, g x ∂μ + b * ∫ x, h x ∂μ := by
  have j : Integrable (fun x => f x + a * g x) μ := i1.add (i2.const_mul a)
  refine ⟨j.add (i3.const_mul b), ?_⟩
  rw [integral_add j (i3.const_mul b), integral_add i1 (i2.const_mul a), integral_const_mul, integral_const_mul]

/-- **Convex losses (Corollary 5).** The domain is a compact convex set in any topological vector
space, so it may contain extra coordinates. -/
theorem convex_rotate (s : Type) [Fintype s] [DecidableEq s] {C Cd ε : ℝ} (C0 : 0 < C) (D0 : 0 < Cd) (ε0 : 0 < ε) :
    ∃ N : ℕ, ∀ (m d : Type) [Fintype m] [Fintype d], N ≤ Fintype.card m →
      (Fintype.card d : ℝ) ≤ Cd * Fintype.card m → (Fintype.card m : ℝ) ≤ Cd * Fintype.card d →
      ∀ (E : Type) [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E]
        [ContinuousSMul ℝ E] (D : Set E), Convex ℝ D → IsCompact D → D.Nonempty →
        ∀ (Q : E →ₗ[ℝ] Matrix d s ℝ) (f : E → Matrix m s ℝ → ℝ),
          Loss D (fun p => Q p.1) (fun p => f p.1) C →
          ConvexOn ℝ (D ×ˢ (univ : Set (Matrix m s ℝ))) (fun z => f z.1 z.2) →
          ∫ x, |(⨅ z : D × frames m s, f z.1 (aux (Q z.1) z.2.1 x.2)) - ⨅ p : D, f p (x.1 * Q p)| ∂(both m d s) ≤ ε := by
  obtain ⟨S, hS⟩ : ∃ z : ℝ, z = Fintype.card s := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; positivity
  obtain ⟨ρ, hρ⟩ : ∃ z : ℝ, z = 2 * (C ^ 3 * (1 + Cd) * (128 + 8 * S)) / ε := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  obtain ⟨N, hN⟩ := ordered s C0 D0 (show 0 < ε / 10 by positivity)
  refine ⟨max N (max 1 (Fintype.card s)), fun m d _ _ hm hd hd' E _ _ _ _ _ D cD kD nD Q f h cf => ?_⟩
  have m0 : 0 < Fintype.card m := lt_of_lt_of_le one_pos ((le_max_left _ _).trans ((le_max_right _ _).trans hm))
  have hsm : Fintype.card s ≤ Fintype.card m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  have m0' : (0 : ℝ) < Fintype.card m := by exact_mod_cast m0
  have q0 : 0 < √(Fintype.card m : ℝ) := sqrt_pos.2 m0'
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ρ * √(Fintype.card m) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 1 / √(Fintype.card m) := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [hl]; positivity
  have : CompactSpace D := isCompact_iff_compactSpace.1 kD
  have : Nonempty D := nD.to_subtype
  have : Nonempty (frames m s) := (frames_nonempty hsm).to_subtype
  have : Nonempty (ball m s r) := ⟨⟨0, ball_zero r⟩⟩
  have : CompactSpace (ball m s r) := isCompact_iff_compactSpace.1 (ball_compact r)
  have : Nonempty (ball m s C) := ⟨⟨0, ball_zero C⟩⟩
  have : CompactSpace (ball m s C) := isCompact_iff_compactSpace.1 (ball_compact C)
  have hf : ∀ (p : D) (A B : Matrix m s ℝ), |f p A - f p B| ≤ l * (C * √(sqn (A - B))) := fun p A B => by
    refine (h.lip p A B).trans (le_of_eq ?_)
    rw [hl]; ring
  have duel := cap_duel (f := fun p : D => f p.1) (Q := fun p : D => Q p.1) (r := r) (l := l) h.cont h.contQ h.size
  have ord := hN m d ((le_max_left _ _).trans hm) hd hd' _ _ _ _ _ duel
  rw [← hl] at ord
  have gap : ∫ x, vmin (primPay l (fun p : D × ball m s r => Q p.1) (fun b : ball m s C => b.1)
        (capped (fun p : D => f p.1) l r C) x.1) ∂(both m d s) ≤
      ∫ x, vmax (primPay l (fun p : D × ball m s r => Q p.1) (fun b : ball m s C => b.1)
        (capped (fun p : D => f p.1) l r C) x.1) ∂(both m d s) + 0 := by
    rw [add_zero]
    exact integral_mono ord.prim_min.int ord.prim_max.int fun x =>
      cap_value cD kD nD r0.le C0.le h.cont h.contQ cf x.1
  have main := (ord.agree gap le_rfl (by positivity)).1
  -- the primary side
  obtain ⟨F, F0, iF, mF, hF⟩ := operator_bound m d
  have near1 : ∀ X : Matrix m d ℝ, |vmin (primPay l (fun p : D × ball m s r => Q p.1) (fun b : ball m s C => b.1)
        (capped (fun p : D => f p.1) l r C) X) - ⨅ p : D, f p (X * Q p)| ≤ 2 * (l * (C * (F X * C ^ 2 / r))) := fun X => by
    have e : vmin (primPay l (fun p : D × ball m s r => Q p.1) (fun b : ball m s C => b.1)
        (capped (fun p : D => f p.1) l r C) X) =
        ⨅ z : D × ball m s r, (f z.1 z.2.1 + l * (C * √(sqn (X * Q z.1 - z.2.1)))) :=
      iInf_congr fun z => capped_value (f := fun p : D => f p.1) l0.le C0.le z.1 z.2 (X * Q z.1)
    rw [e]
    have k1 : Continuous fun p : D => X * Q p := continuous_const.matrix_mul h.contQ
    refine cap_gap (f := fun p : D => f p.1) (g := id) (A := fun p : D => X * Q p) l0.le C0.le r0 hf
      (h.cont.comp (continuous_id.prodMk k1)) ?_ fun p => ?_
    · exact (h.cont.comp (f := fun z : D × ball m s r => (z.1, z.2.1)) (by fun_prop)).add (continuous_const.mul
        (continuous_const.mul (continuous_sqn.comp ((k1.comp continuous_fst).sub
          (continuous_subtype_val.comp continuous_snd))).sqrt))
    · exact (hF s X _).trans (mul_le_mul_of_nonneg_left (h.size p) (F0 X))
  -- the auxiliary side
  have near2 : ∀ q : Matrix m s ℝ × Matrix d s ℝ, |vmin (rotPay l (fun p : D × ball m s r => Q p.1)
        (fun b : ball m s C => b.1) (capped (fun p : D => f p.1) l r C) q) -
        ⨅ z : D × frames m s, f z.1 (aux (Q z.1) z.2.1 q)| ≤
        2 * (l * (C * ((2 * C) ^ 2 * (sqn q.1 + sqn q.2) / r))) := fun q => by
    let e : (D × ball m s r) × frames m s ≃ (D × frames m s) × ball m s r :=
      { toFun := fun z => ((z.1.1, z.2), z.1.2)
        invFun := fun z => ((z.1.1, z.2), z.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have e1 : vmin (rotPay l (fun p : D × ball m s r => Q p.1)
        (fun b : ball m s C => b.1) (capped (fun p : D => f p.1) l r C) q) =
        ⨅ z : (D × frames m s) × ball m s r, (f z.1.1 z.2.1 + l * (C * √(sqn (aux (Q z.1.1) z.1.2.1 q - z.2.1)))) :=
      e.iInf_congr fun z => (capped_value (f := fun p : D => f p.1) l0.le C0.le z.1.1 z.1.2 (aux (Q z.1.1) z.2.1 q)).symm
    rw [e1]
    have k1 : Continuous fun z : D × frames m s => aux (Q z.1) z.2.1 q :=
      aux_cont.comp (f := fun z : D × frames m s => (q, Q z.1, z.2.1))
        (continuous_const.prodMk ((h.contQ.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
    refine cap_gap (f := fun p : D => f p.1) (g := fun z : D × frames m s => z.1)
      (A := fun z : D × frames m s => aux (Q z.1) z.2.1 q) l0.le C0.le r0 hf
      (h.cont.comp (continuous_fst.prodMk k1)) ?_ fun z => ?_
    · exact (h.cont.comp (f := fun z : (D × frames m s) × ball m s r => (z.1.1, z.2.1)) (by fun_prop)).add
        (continuous_const.mul (continuous_const.mul (continuous_sqn.comp ((k1.comp continuous_fst).sub
          (continuous_subtype_val.comp continuous_snd))).sqrt))
    · have h1 := aux_lip C0.le (h.size z.1) (frames_sub z.2.2) q 0
      have h0 : aux (Q z.1) z.2.1 (0 : Matrix m s ℝ × Matrix d s ℝ) = 0 := by simp [aux]
      rw [h0, sub_zero] at h1
      simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at h1
      have h2 := pow_le_pow_left₀ (sqrt_nonneg _) h1 2
      rwa [mul_pow, sq_sqrt (sqn_nonneg _), sq_sqrt (add_nonneg (sqn_nonneg _) (sqn_nonneg _))] at h2
  have i1 : Integrable (fun x : Matrix m d ℝ × (Matrix m s ℝ × Matrix d s ℝ) => F x.1) (both m d s) := by
    unfold both; exact iF.comp_fst _
  have m1 : ∫ x, F x.1 ∂(both m d s) = ∫ X, F X ∂(gmat m d) := by
    unfold both
    rw [integral_fun_fst (f := F), probReal_univ, one_smul]
  have hG := mean_sqn (m := m) (s := s)
  have hH := mean_sqn (m := d) (s := s)
  have i2' : Integrable (fun q : Matrix m s ℝ × Matrix d s ℝ => sqn q.1 + sqn q.2) (two m d s) := by
    unfold two; exact (hG.1.comp_fst _).add (hH.1.comp_snd _)
  have m2' : ∫ q, (sqn q.1 + sqn q.2) ∂(two m d s) = Fintype.card m * S + Fintype.card d * S := by
    unfold two
    rw [integral_add (hG.1.comp_fst _) (hH.1.comp_snd _), integral_fun_fst (f := fun G : Matrix m s ℝ => sqn G),
      integral_fun_snd (f := fun G : Matrix d s ℝ => sqn G), probReal_univ, probReal_univ, one_smul, one_smul,
      hG.2, hH.2, hS]
  have i2 : Integrable (fun x : Matrix m d ℝ × (Matrix m s ℝ × Matrix d s ℝ) => sqn x.2.1 + sqn x.2.2) (both m d s) := by
    unfold both; exact i2'.comp_snd _
  have m2 : ∫ x, (sqn x.2.1 + sqn x.2.2) ∂(both m d s) = Fintype.card m * S + Fintype.card d * S := by
    unfold both
    rw [integral_fun_snd (f := fun q : Matrix m s ℝ × Matrix d s ℝ => sqn q.1 + sqn q.2), probReal_univ, one_smul, m2']
  have i3 := (ord.rot.int.sub ord.prim_min.int).abs
  obtain ⟨a₁, ha₁⟩ : ∃ z : ℝ, z = 2 * (l * (C * (C ^ 2 / r))) := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ z : ℝ, z = 2 * (l * (C * ((2 * C) ^ 2 / r))) := ⟨_, rfl⟩
  have a₁0 : 0 ≤ a₁ := by rw [ha₁]; positivity
  have a₂0 : 0 ≤ a₂ := by rw [ha₂]; positivity
  have dom := mean_three a₁ a₂ i3 i1 i2
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _) dom.1
    (Filter.Eventually.of_forall fun x => ?_)).trans ?_
  · have n1 := abs_le.1 (near1 x.1)
    have n2 := abs_le.1 (near2 x.2)
    have n3 := abs_le.1 (le_refl |vmin (rotPay l (fun p : D × ball m s r => Q p.1) (fun b : ball m s C => b.1)
      (capped (fun p : D => f p.1) l r C) x.2) - vmin (primPay l (fun p : D × ball m s r => Q p.1)
      (fun b : ball m s C => b.1) (capped (fun p : D => f p.1) l r C) x.1)|)
    have e1 : 2 * (l * (C * (F x.1 * C ^ 2 / r))) = a₁ * F x.1 := by rw [ha₁]; ring
    have e2 : 2 * (l * (C * ((2 * C) ^ 2 * (sqn x.2.1 + sqn x.2.2) / r))) = a₂ * (sqn x.2.1 + sqn x.2.2) := by
      rw [ha₂]; ring
    rw [e1] at n1
    rw [e2] at n2
    simp only [Pi.sub_apply]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · refine le_trans (le_of_eq dom.2) ?_
    rw [m1, m2]
    simp only [Pi.sub_apply]
    have lr : l / r = 1 / (ρ * Fintype.card m) := by
      rw [hl, hr, div_div, mul_comm (ρ : ℝ), ← mul_assoc, mul_self_sqrt m0'.le, mul_comm (ρ : ℝ)]
    have b1 : a₁ * ∫ X, F X ∂(gmat m d) ≤ 128 * (C ^ 3 * (1 + Cd)) / ρ := by
      have h1 : ∫ X, F X ∂(gmat m d) ≤ 64 * (1 + Cd) * Fintype.card m := by
        refine mF.trans ?_
        linarith
      refine (mul_le_mul_of_nonneg_left h1 a₁0).trans (le_of_eq ?_)
      have : a₁ = 2 * C ^ 3 * (l / r) := by rw [ha₁]; ring
      rw [this, lr]
      field_simp
      ring
    have b2 : a₂ * (Fintype.card m * S + Fintype.card d * S) ≤ 8 * S * (C ^ 3 * (1 + Cd)) / ρ := by
      have h1 : (Fintype.card m : ℝ) * S + Fintype.card d * S ≤ S * (1 + Cd) * Fintype.card m := by
        have := mul_le_mul_of_nonneg_right hd S0
        linarith
      refine (mul_le_mul_of_nonneg_left h1 a₂0).trans (le_of_eq ?_)
      have : a₂ = 8 * C ^ 3 * (l / r) := by rw [ha₂]; ring
      rw [this, lr]
      field_simp
    have b3 : 128 * (C ^ 3 * (1 + Cd)) / ρ + 8 * S * (C ^ 3 * (1 + Cd)) / ρ = ε / 2 := by
      rw [← add_div, hρ]
      have : 0 < 128 + 8 * S := by positivity
      field_simp
    linarith

end MNL
