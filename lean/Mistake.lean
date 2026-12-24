import Simplex
import Maximal
import Mathlib.Probability.CDF

/-! **The limiting test error** of fits whose margin is nearly maximal. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {o : Option η} {B : Matrix κ η ℝ} {δ t b : ℝ}

/-- The label `l` has the highest score, without a tie. -/
def Wins (l : κ) (y : κ → ℝ) : Prop := ∀ j, j ≠ l → y j < y l

theorem wins_set : MeasurableSet {p : κ × (κ → ℝ) | Wins p.1 p.2} := by
  have : {p : κ × (κ → ℝ) | Wins p.1 p.2} = ⋃ l : κ, {l} ×ˢ ⋂ j : κ, ⋂ _ : j ≠ l, {y : κ → ℝ | y j < y l} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_singleton_iff, mem_iInter]
    exact ⟨fun h => ⟨p.1, rfl, h⟩, fun ⟨l, h1, h2⟩ => by rw [← h1] at h2; exact h2⟩
  rw [this]
  exact MeasurableSet.iUnion fun l => (measurableSet_singleton l).prod (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply l))

theorem wins_meas {Ω : Type*} [MeasurableSpace Ω] {l : Ω → κ} {Y : Ω → κ → ℝ} (ml : Measurable l) (mY : Measurable Y) : MeasurableSet {ω | Wins (l ω) (Y ω)} := (ml.prodMk mY) wins_set

theorem wins_scale {c : ℝ} (c0 : 0 < c) (l : κ) (y : κ → ℝ) : Wins l (c • y) ↔ Wins l y := by
  unfold Wins
  simp only [Pi.smul_apply, smul_eq_mul, mul_lt_mul_iff_right₀ c0]

/-- **The test error**: the chance that the label of a new row does not get the highest score, given the fitted coefficients. -/
def testError (ρ : Measure (Row η κ)) {d : ℕ} (Q : Matrix (Fin d) κ ℝ) (L : Matrix η κ ℝ) : ℝ := ((gv (Fin d)).prod ρ).real {ω | ¬Wins ω.2.2 (Qᵀ *ᵥ ω.1 + Lᵀ *ᵥ ω.2.1)}

/-- The same chance for the scores `N + Lᵀ T` with `N` of covariance `A`. -/
def limitError (ρ : Measure (Row η κ)) (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ) : ℝ := (base κ ρ).real {ω | ¬Wins ω.2.2 (plain A L ω)}

theorem testError_eq {d : ℕ} (Q : Matrix (Fin d) κ ℝ) (L : Matrix η κ ℝ) : testError ρ Q L = limitError ρ (Qᵀ * Q) L := by
  have psd : (Qᵀ * Q).PosSemidef := by simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self Q
  have m1 : MeasurePreserving (fun z : Fin d → ℝ => Qᵀ *ᵥ z) (gv (Fin d)) (gauss (Qᵀ * Q)) :=
    ⟨(mulVec_cont _).measurable, image_normal psd Qᵀ (by rw [transpose_transpose])⟩
  have h1 := m1.prod (MeasurePreserving.id ρ)
  have h2 := MNL.seen_law ρ (Qᵀ * Q)
  have mg : Measurable fun a : (κ → ℝ) × Row η κ => a.1 + Lᵀ *ᵥ a.2.1 := measurable_fst.add ((mulVec_cont _).measurable.comp (measurable_fst.comp measurable_snd))
  have mS : MeasurableSet {a : (κ → ℝ) × Row η κ | ¬Wins a.2.2 (a.1 + Lᵀ *ᵥ a.2.1)} := (wins_meas (measurable_snd.comp measurable_snd) mg).compl
  exact (h1.measureReal_preimage mS.nullMeasurableSet).trans (h2.measureReal_preimage mS.nullMeasurableSet).symm

theorem matrix_tendsto {ι τ : Type} [Fintype ι] [Fintype τ] {X : ℕ → Matrix ι τ ℝ} {M : Matrix ι τ ℝ} (h : ∀ n : ℕ, sqn (X n - M) < 1 / ((n : ℝ) + 1)) : Tendsto X atTop (𝓝 M) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have l0 : Tendsto (fun n : ℕ => √(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [Real.sqrt_zero] at this
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) l0)
  rw [Real.dist_eq]
  refine Real.abs_le_sqrt (le_trans ?_ (h n).le)
  unfold sqn
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, (X n - M) i j ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun j => (X n - M) i j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

/-- **The test error is continuous where the limit has no ties.** -/
theorem limitError_tendsto {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ} (psd : A.PosSemidef) (tie : ∀ᵐ ω ∂(base κ ρ), ∀ j, j ≠ ω.2.2 → plain A L ω j ≠ plain A L ω ω.2.2)
    {X : ℕ → Matrix κ κ ℝ} {Y : ℕ → Matrix η κ ℝ} (pX : ∀ n, (X n).PosSemidef) (hX : Tendsto X atTop (𝓝 A)) (hY : Tendsto Y atTop (𝓝 L)) :
    Tendsto (fun n => limitError ρ (X n) (Y n)) atTop (𝓝 (limitError ρ A L)) := by
  have rl : Tendsto (fun n => root (X n)) atTop (𝓝 (root A)) := (root_cont A psd).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hX, Eventually.of_forall pX⟩)
  have pl : ∀ (ω : (κ → ℝ) × Row η κ) (i : κ), Tendsto (fun n => plain (X n) (Y n) ω i) atTop (𝓝 (plain A L ω i)) := fun ω i => by
    have c1 : Continuous fun M : Matrix κ κ ℝ => (M *ᵥ ω.1) i := by unfold mulVec dotProduct; fun_prop
    have c2 : Continuous fun M : Matrix η κ ℝ => (Mᵀ *ᵥ ω.2.1) i := by unfold mulVec dotProduct transpose; fun_prop
    exact ((c1.tendsto _).comp rl).add ((c2.tendsto _).comp hY)
  have mS : ∀ (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ), MeasurableSet {ω : (κ → ℝ) × Row η κ | ¬Wins ω.2.2 (plain A L ω)} := fun A L => (wins_meas (measurable_snd.comp measurable_snd) (plain_meas A L)).compl
  have e : ∀ (A : Matrix κ κ ℝ) (L : Matrix η κ ℝ), limitError ρ A L = ∫ ω, {ω : (κ → ℝ) × Row η κ | ¬Wins ω.2.2 (plain A L ω)}.indicator (fun _ => (1 : ℝ)) ω ∂(base κ ρ) := fun A L => by
    rw [integral_indicator_const _ (mS A L), smul_eq_mul, mul_one]; rfl
  simp only [e]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun n => (measurable_const.indicator (mS _ _)).aestronglyMeasurable) (integrable_const _) (fun n => Eventually.of_forall fun ω => ?_) ?_
  · refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [norm_one]
  · filter_upwards [tie] with ω hω
    by_cases w : Wins ω.2.2 (plain A L ω)
    · have ev : ∀ᶠ n in atTop, ∀ j, j ≠ ω.2.2 → plain (X n) (Y n) ω j < plain (X n) (Y n) ω ω.2.2 := by
        refine eventually_all.2 fun j => ?_
        by_cases hj : j = ω.2.2
        · exact Eventually.of_forall fun _ h => (h hj).elim
        · exact ((pl ω j).eventually_lt (pl ω ω.2.2) (w j hj)).mono fun _ h _ => h
      rw [indicator_of_notMem (by simpa using w)]
      exact tendsto_const_nhds.congr' (ev.mono fun n hn => (indicator_of_notMem (fun h : ¬Wins ω.2.2 (plain (X n) (Y n) ω) => h hn) _).symm)
    · have w' := w
      unfold Wins at w'
      push Not at w'
      obtain ⟨j, hj, hle⟩ := w'
      have lt : plain A L ω ω.2.2 < plain A L ω j := lt_of_le_of_ne hle fun h => hω j hj h.symm
      rw [indicator_of_mem (by simpa using w)]
      refine tendsto_const_nhds.congr' (((pl ω ω.2.2).eventually_lt (pl ω j) lt).mono fun n hn => ?_)
      have no : ¬Wins ω.2.2 (plain (X n) (Y n) ω) := fun hw => lt_asymm hn (hw j hj)
      exact (indicator_of_mem (s := {ω : (κ → ℝ) × Row η κ | ¬Wins ω.2.2 (plain (X n) (Y n) ω)}) no (fun _ => (1 : ℝ))).symm

theorem limitError_near {A : Matrix κ κ ℝ} {L : Matrix η κ ℝ} (psd : A.PosSemidef) (tie : ∀ᵐ ω ∂(base κ ρ), ∀ j, j ≠ ω.2.2 → plain A L ω j ≠ plain A L ω ω.2.2) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ ∀ A' L', A'.PosSemidef → sqn (A' - A) < e → sqn (L' - L) < e → |limitError ρ A' L' - limitError ρ A L| < ε := by
  by_contra hcon
  push Not at hcon
  choose X Y b1 b2 b3 b4 using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have z := ((limitError_tendsto psd tie b1 (matrix_tendsto b2) (matrix_tendsto b3)).sub_const (limitError ρ A L)).abs
  rw [sub_self, abs_zero] at z
  obtain ⟨n, hn⟩ := (z.eventually_lt_const ε0).exists
  exact absurd (b4 n) (not_le.2 hn)

/-- The chance of an error of the scores `Z + b T`. -/
def spotError (ρ : Measure (Row η κ)) (B : Matrix κ η ℝ) (b : ℝ) : ℝ := (base κ ρ).real {ω | ¬Wins ω.2.2 (spot B b ω)}

theorem plain_spot [Nonempty κ] (B : Matrix κ η ℝ) {q : ℝ} (q0 : 0 ≤ q) (b : ℝ) (ω : (κ → ℝ) × Row η κ) : plain (q ^ 2 • cent κ) ((q * b) • Bᵀ) ω = q • spot B b ω := by
  unfold plain spot
  rw [root_scale q0, signal, smul_mulVec, smul_add, smul_smul]

/-- The Gaussian part excludes ties. -/
theorem spot_ties (ρ : Measure (Row η κ)) [IsProbabilityMeasure ρ] (B : Matrix κ η ℝ) (b : ℝ) : ∀ᵐ ω ∂(base κ ρ), ∀ j, j ≠ ω.2.2 → spot B b ω j ≠ spot B b ω ω.2.2 := by
  have key : ∀ i j : κ, i ≠ j → ∀ᵐ ω ∂(base κ ρ), spot B b ω i ≠ spot B b ω j := fun i j hij => by
    have mS : MeasurableSet {ω : (κ → ℝ) × Row η κ | spot B b ω i = spot B b ω j} := measurableSet_eq_fun ((measurable_pi_apply i).comp (spot_meas B b)) ((measurable_pi_apply j).comp (spot_meas B b))
    change (base κ ρ) {ω | ¬spot B b ω i ≠ spot B b ω j} = 0
    simp only [ne_eq, not_not]
    unfold base
    rw [Measure.prod_apply_symm mS]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun r => ?_)
    have a0 : (Pi.single i 1 - Pi.single j 1 : κ → ℝ) ≠ 0 := fun h => by
      have := congrFun h i
      simp [Pi.single_eq_of_ne hij] at this
    refine measure_mono_null (fun z hz => ?_) (dot_ne a0 (b * (B *ᵥ r.1) j - b * (B *ᵥ r.1) i))
    have hz : spot B b (z, r) i = spot B b (z, r) j := hz
    unfold spot at hz
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz
    have g := cent_gap z i j
    simp only [mem_compl_iff, mem_ofPred_eq, not_not]
    rw [sub_dotProduct, single_one_dotProduct, single_one_dotProduct]
    linarith
  have all : ∀ᵐ ω ∂(base κ ρ), ∀ i j : κ, i ≠ j → spot B b ω i ≠ spot B b ω j := ae_all_iff.2 fun i => ae_all_iff.2 fun j => by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    · exact (key i j hij).mono fun _ h _ => h
  exact all.mono fun ω h j hj => h j _ hj

/-- **The limiting test error for symmetric classes.** For all fits with margin near the largest one at a cost near `k - 1`, the test error is close
to the chance that `Z + b T` misses the label. -/
theorem symmetric_error (h : Exchangeable ρ o B) (hκ : 2 ≤ Fintype.card κ) (t0 : 0 < t) (hδ : curve ρ B t = δ) (hb : B = 0 → b = 0) (e : value ρ B t b = curve ρ B t)
    {N D : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ))
    {m c : ℕ → ℝ} (hm : Tendsto m atTop (𝓝 t)) (hc : Tendsto c atTop (𝓝 (Fintype.card κ - 1))) {ε : ℝ} (ε0 : 0 < ε) :
    Tendsto (fun j => (data ρ (N j) (D j)).real {x | ∃ Q L, Holds (even κ (m j)) x Q L ∧ charge o Q L ≤ c j ∧ ε ≤ |testError ρ Q L - spotError ρ B b|}) atTop (𝓝 0) := by
  have ne : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  have q0 := shrink_pos b
  have psd : (shrink b ^ 2 • cent κ).PosSemidef := psd_scale (sq_nonneg _)
  have same : limitError ρ (shrink b ^ 2 • cent κ) ((shrink b * b) • Bᵀ) = spotError ρ B b := by
    unfold limitError spotError
    simp only [plain_spot B q0.le, wins_scale q0]
  have tie : ∀ᵐ ω ∂(base κ ρ), ∀ j, j ≠ ω.2.2 → plain (shrink b ^ 2 • cent κ) ((shrink b * b) • Bᵀ) ω j ≠ plain (shrink b ^ 2 • cent κ) ((shrink b * b) • Bᵀ) ω ω.2.2 := by
    refine (spot_ties ρ B b).mono fun ω hω j hj => ?_
    rw [plain_spot B q0.le]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact fun hc => hω j hj (mul_left_cancel₀ q0.ne' hc)
  obtain ⟨η', h0, near'⟩ := limitError_near psd tie ε0
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => measureReal_mono ?_) (symmetric_fits h hκ t0 hδ hb e hN hD hm hc h0)
  rintro x ⟨Q, L, h1, h2, h3⟩
  refine ⟨Q, L, h1, h2, ?_⟩
  by_contra hcon
  push Not at hcon
  have := near' (Qᵀ * Q) L (by simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self Q) hcon.1 hcon.2.1
  rw [same, ← testError_eq] at this
  exact absurd h3 (not_le.2 this)

/-- Independent standard normal rivals below a random level. -/
theorem rivals (l : κ) (c : ℝ) : (gv κ).real {z | ∀ j, j ≠ l → z j < z l + c} = ∫ u, cdf (gaussianReal 0 1) (u + c) ^ (Fintype.card κ - 1) ∂(gaussianReal 0 1) := by
  classical
  let γ := gaussianReal 0 1
  obtain ⟨p, hp⟩ : ∃ p : κ → Prop, ∀ i, p i ↔ i = l := ⟨fun i => i = l, fun _ => Iff.rfl⟩
  have pl : p l := (hp l).2 rfl
  have mp : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ => ℝ) p) (Measure.pi fun _ : κ => γ) ((Measure.pi fun _ : {i // p i} => γ).prod (Measure.pi fun _ : {i // ¬p i} => γ)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : κ => γ) p
  let S : Set (({i // p i} → ℝ) × ({i // ¬p i} → ℝ)) := {w | ∀ j, w.2 j < w.1 ⟨l, pl⟩ + c}
  have mS : MeasurableSet S := by
    have : S = ⋂ j, {w : ({i // p i} → ℝ) × ({i // ¬p i} → ℝ) | w.2 j < w.1 ⟨l, pl⟩ + c} := by ext w; simp [S]
    rw [this]
    have ma : Measurable fun w : ({i // p i} → ℝ) × ({i // ¬p i} → ℝ) => w.1 ⟨l, pl⟩ := (measurable_pi_apply _).comp measurable_fst
    exact MeasurableSet.iInter fun j => measurableSet_lt ((measurable_pi_apply j).comp measurable_snd) (ma.add_const c)
  have e1 : (gv κ).real {z | ∀ j, j ≠ l → z j < z l + c} = ((Measure.pi fun _ : {i // p i} => γ).prod (Measure.pi fun _ : {i // ¬p i} => γ)).real S := by
    rw [← mp.measureReal_preimage mS.nullMeasurableSet]
    exact congrArg _ (Set.ext fun z => ⟨fun h j => h j.1 fun e => j.2 ((hp _).2 e), fun h j hj => h ⟨j, fun e => hj ((hp _).1 e)⟩⟩)
  have cd : ∀ x, γ.real (Iio x) = cdf γ x := fun x => by
    have na := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [cdf_eq_real]
    exact measureReal_congr Iio_ae_eq_Iic
  have card : Fintype.card {i // ¬p i} = Fintype.card κ - 1 := by
    have one : Fintype.card {i // p i} = 1 := Fintype.card_eq_one_iff.2 ⟨⟨l, pl⟩, fun y => Subtype.ext ((hp y).1 y.2)⟩
    rw [Fintype.card_subtype_compl, one]
  have sec : ∀ a : {i // p i} → ℝ, (Measure.pi fun _ : {i // ¬p i} => γ).real (Prod.mk a ⁻¹' S) = cdf γ (a ⟨l, pl⟩ + c) ^ (Fintype.card κ - 1) := fun a => by
    have : Prod.mk a ⁻¹' S = Set.pi univ fun _ : {i // ¬p i} => Iio (a ⟨l, pl⟩ + c) := by ext w; simp [S]
    rw [this, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ, card, ← cd]
    rfl
  have iS : Integrable (S.indicator (1 : ({i // p i} → ℝ) × ({i // ¬p i} → ℝ) → ℝ)) ((Measure.pi fun _ : {i // p i} => γ).prod (Measure.pi fun _ : {i // ¬p i} => γ)) := (integrable_const (1 : ℝ)).indicator mS
  rw [e1, ← integral_indicator_one mS, integral_prod _ iS]
  have in' : ∀ a : {i // p i} → ℝ, ∫ w, S.indicator (1 : ({i // p i} → ℝ) × ({i // ¬p i} → ℝ) → ℝ) (a, w) ∂(Measure.pi fun _ : {i // ¬p i} => γ) = cdf γ (a ⟨l, pl⟩ + c) ^ (Fintype.card κ - 1) := fun a => by
    rw [← sec a, ← integral_indicator_one (measurable_prodMk_left mS)]
    rfl
  simp only [in']
  have ev : MeasurePreserving (fun a : {i // p i} → ℝ => a ⟨l, pl⟩) (Measure.pi fun _ : {i // p i} => γ) γ := measurePreserving_eval (fun _ : {i // p i} => γ) ⟨l, pl⟩
  have mf : Measurable fun u : ℝ => cdf γ (u + c) ^ (Fintype.card κ - 1) := ((monotone_cdf γ).measurable.comp (measurable_id.add_const c)).pow_const _
  exact expect (f := fun u : ℝ => cdf γ (u + c) ^ (Fintype.card κ - 1)) ev mf.aestronglyMeasurable

/-- **The limiting test error of the mixture** is `1 - E Φ(N₀ + μ x)^(k - 1)` with `x = b / √(1 + b²)`. -/
theorem blend_error [Nonempty κ] (fr : Bᵀ * B = Matrix.diagonal fun i => if o = some i then 0 else 1) (sp : B * Bᵀ = cent κ) (μ b : ℝ) :
    spotError (blend o B μ) B b = 1 - ∫ u, cdf (gaussianReal 0 1) (u + μ * (b / √(1 + b ^ 2))) ^ (Fintype.card κ - 1) ∂(gaussianReal 0 1) := by
  have n0 := norm_pos b
  let T : Set ((κ → ℝ) × Row η κ) := {ω | Wins ω.2.2 (spot B b ω)}
  have mT : MeasurableSet T := wins_meas (measurable_snd.comp measurable_snd) (spot_meas B b)
  have e0 : spotError (blend o B μ) B b = 1 - (base κ (blend o B μ)).real T := probReal_compl_eq_one_sub mT
  rw [e0, ← (blend_parts o B μ).measureReal_preimage mT.nullMeasurableSet]
  congr 1
  let G : κ → Set (κ → ℝ) := fun l => {y | ∀ j, j ≠ l → y j < y l + b * μ}
  have mG : ∀ l, MeasurableSet (G l) := fun l => by
    have : G l = ⋂ j, ⋂ _ : j ≠ l, {y : κ → ℝ | y j < y l + b * μ} := by ext y; simp [G]
    rw [this]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply j) ((measurable_pi_apply l).add_const _)
  have mU : MeasurableSet ((fun p : κ × ((κ → ℝ) × (κ → ℝ)) => (p.2.1, blendRow o B μ (p.1, p.2.2))) ⁻¹' T) := (blend_parts o B μ).measurable mT
  have sl : ∀ l : κ, ((gv κ).prod (gv κ)).real (Prod.mk l ⁻¹' ((fun p : κ × ((κ → ℝ) × (κ → ℝ)) => (p.2.1, blendRow o B μ (p.1, p.2.2))) ⁻¹' T)) =
      ∫ u, cdf (gaussianReal 0 1) (u + μ * (b / √(1 + b ^ 2))) ^ (Fintype.card κ - 1) ∂(gaussianReal 0 1) := fun l => by
    have s1 : Prod.mk l ⁻¹' ((fun p : κ × ((κ → ℝ) × (κ → ℝ)) => (p.2.1, blendRow o B μ (p.1, p.2.2))) ⁻¹' T) = (fun z : (κ → ℝ) × (κ → ℝ) => z.1 + b • z.2) ⁻¹' G l := by
      ext z
      change Wins l (spot B b (z.1, blendRow o B μ (l, z.2))) ↔ ∀ j, j ≠ l → (z.1 + b • z.2) j < (z.1 + b • z.2) l + b * μ
      have := blend_spot (μ := μ) fr sp b (l, z)
      rw [show spot B b (z.1, blendRow o B μ (l, z.2)) = _ from this]
      refine forall_congr' fun j => forall_congr' fun hj => ?_
      have g1 := cent_gap (z.1 + b • z.2) l j
      have g2 := vertex_gap (b * μ) hj
      simp only [Pi.add_apply _ (tip' (b * μ) l)]
      constructor <;> intro h <;> linarith
    have s2 := pair_scale b (G := (G l).indicator (1 : (κ → ℝ) → ℝ)) (measurable_one.indicator (mG l))
    have m1 : Measurable fun z : (κ → ℝ) × (κ → ℝ) => z.1 + b • z.2 := measurable_fst.add (measurable_snd.const_smul b)
    have m2 : Measurable fun z : κ → ℝ => √(1 + b ^ 2) • z := (continuous_const_smul _).measurable
    rw [s1, ← integral_indicator_one (m1 (mG l)), ← rivals l]
    refine s2.trans ?_
    have s3 : {z : κ → ℝ | ∀ j, j ≠ l → z j < z l + μ * (b / √(1 + b ^ 2))} = (fun z : κ → ℝ => √(1 + b ^ 2) • z) ⁻¹' G l := by
      ext z
      refine forall_congr' fun j => forall_congr' fun _ => ?_
      change z j < z l + μ * (b / √(1 + b ^ 2)) ↔ √(1 + b ^ 2) * z j < √(1 + b ^ 2) * z l + b * μ
      have : √(1 + b ^ 2) * z l + b * μ = √(1 + b ^ 2) * (z l + μ * (b / √(1 + b ^ 2))) := by field_simp
      rw [this, mul_lt_mul_iff_right₀ n0]
    rw [s3, ← integral_indicator_one (m2 (mG l))]
    rfl
  have iU : Integrable (((fun p : κ × ((κ → ℝ) × (κ → ℝ)) => (p.2.1, blendRow o B μ (p.1, p.2.2))) ⁻¹' T).indicator (1 : κ × ((κ → ℝ) × (κ → ℝ)) → ℝ)) ((evenLabels κ).prod ((gv κ).prod (gv κ))) :=
    (integrable_const (1 : ℝ)).indicator mU
  rw [← integral_indicator_one mU, integral_prod _ iU]
  have in' : ∀ l : κ, ∫ z, ((fun p : κ × ((κ → ℝ) × (κ → ℝ)) => (p.2.1, blendRow o B μ (p.1, p.2.2))) ⁻¹' T).indicator (1 : κ × ((κ → ℝ) × (κ → ℝ)) → ℝ) (l, z) ∂((gv κ).prod (gv κ)) =
      ∫ u, cdf (gaussianReal 0 1) (u + μ * (b / √(1 + b ^ 2))) ^ (Fintype.card κ - 1) ∂(gaussianReal 0 1) := fun l => by
    rw [← sl l, ← integral_indicator_one (measurable_prodMk_left mU)]
    rfl
  simp only [in']
  rw [integral_const, probReal_univ, one_smul]

end MNL
