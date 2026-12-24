import Likely
import Fitlaw

/-! **Average losses on the sample.** For a coercive loss with a unique best fit, the least average loss converges, and
every nearly optimal fit has the parameters and the law of the best fit. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {s η κ : Type} [Fintype s] [DecidableEq s] [TopologicalSpace s] [DiscreteTopology s] [MeasurableSpace s] [BorelSpace s] [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ] {δ : ℝ} {o : Option η} {A : Matrix s s ℝ} {L : Matrix η s ℝ} {r : (s → ℝ) × Row η κ → s → ℝ} {g : κ → (s → ℝ) → ℝ}

/-- The coded law of the scores of a fit, the marks and the label. -/
def predLaw (ρ : Measure (Row η κ)) (A : Matrix s s ℝ) (L : Matrix η s ℝ) (r : (s → ℝ) × Row η κ → s → ℝ) : Measure (Fin (dims s η κ) → ℝ) :=
  (base s ρ).map fun ω => code (pred A L r ω, ω.2)

theorem pred_law {P : Measure (Tri s η κ)} [IsProbabilityMeasure P] (h : Fit ρ δ A r)
    (f : Fits ρ δ A P (fun x => root A *ᵥ x.1.1) (fun x => x.1.2) (fun x => x.2)) (e : ∀ᵐ x ∂P, x.2 = r (root A *ᵥ x.1.1, x.1.2)) :
    P.map (fun x => code (full A L x, x.1.2)) = predLaw ρ A L r := by
  let u : (s → ℝ) × Row η κ → Fin (dims s η κ) → ℝ := fun a => code (a.1 + Lᵀ *ᵥ a.2.1 + r a, a.2)
  have mu : Measurable u := coded_meas.comp (((measurable_fst.add ((mulVec_cont _).measurable.comp (measurable_fst.comp measurable_snd))).add h.1).prodMk measurable_snd)
  have mp := MNL.seen_law ρ A
  have e1 : predLaw ρ A L r = ((gauss A).prod ρ).map u := by
    rw [← mp.map_eq, Measure.map_map mu mp.measurable]
    rfl
  have e2 : P.map (fun x => code (full A L x, x.1.2)) = P.map (u ∘ fun x : Tri s η κ => (root A *ᵥ x.1.1, x.1.2)) := Measure.map_congr (e.mono fun x hx => by
    change code (full A L x, x.1.2) = code (root A *ᵥ x.1.1 + Lᵀ *ᵥ x.1.2.1 + r (root A *ᵥ x.1.1, x.1.2), x.1.2)
    rw [← hx]; rfl)
  rw [e2, e1, ← f.law, Measure.map_map mu (f.mN.prodMk f.mb)]

/-- Proposals at distance `ε` from the limiting Gram matrix, mark coefficients or law. -/
def strayed (A : Matrix s s ℝ) (L : Matrix η s ℝ) (ν : Measure (Fin (dims s η κ) → ℝ)) (ε : ℝ) (n d : ℕ) : Set (Point s η κ n d) :=
  {p | ε ≤ sqn (p.2.1ᵀ * p.2.1 - A)} ∪ ({p | ε ≤ sqn (p.2.2.1 - L)} ∪ {p | ENNReal.ofReal ε ≤ W2 (trained p.1 p.2.2.2) ν})

theorem strayed_closed (ν : Measure (Fin (dims s η κ) → ℝ)) (ε : ℝ) {n : ℕ} (hn : 0 < n) (d : ℕ) : IsClosed (strayed A L ν ε n d) := by
  have c1 : Continuous fun p : Point s η κ n d => p.2.1 := continuous_fst.comp continuous_snd
  have c2 : Continuous fun p : Point s η κ n d => p.2.2.1 := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have k1 : IsClosed {p : Point s η κ n d | ε ≤ sqn (p.2.1ᵀ * p.2.1 - A)} :=
    isClosed_le continuous_const (continuous_sqn.comp ((c1.matrix_transpose.matrix_mul c1).sub continuous_const))
  have k2 : IsClosed {p : Point s η κ n d | ε ≤ sqn (p.2.2.1 - L)} := isClosed_le continuous_const (continuous_sqn.comp (c2.sub continuous_const))
  exact k1.union (k2.union (trained_closed hn ν _))

/-- A loss that grows at least linearly along every fit at ratio `δ`. -/
structure Steep (ρ : Measure (Row η κ)) (δ : ℝ) (g : κ → (s → ℝ) → ℝ) : Prop where
  toll : ∃ C, 0 < C ∧ Toll g C
  gaps : ∀ l y, g l (cent s *ᵥ y) = g l y
  floor : ∃ (h : κ → (s → ℝ) → ℝ) (C h₀ : ℝ), Toll h C ∧ (∀ l y (t : ℝ), 0 ≤ t → h l (t • y) = t * h l y) ∧ (∀ l y, h l y ≤ g l y) ∧ 0 < h₀ ∧
    ∀ A L r, (A, L) ∈ sphere η s → Fit ρ δ A r → h₀ ≤ mean h ρ A L r

/-- A best fit among all centered parameters, which is the only one. -/
structure Best (ρ : Measure (Row η κ)) (δ : ℝ) (g : κ → (s → ℝ) → ℝ) (A : Matrix s s ℝ) (L : Matrix η s ℝ) (r : (s → ℝ) × Row η κ → s → ℝ) : Prop where
  fit : Fit ρ δ A r
  flatA : Flat A
  flatL : Flat L
  least : ∀ A' L' r', Flat A' → Flat L' → Fit ρ δ A' r' → mean g ρ A L r ≤ mean g ρ A' L' r'
  only : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N R : Ω → s → ℝ} {b : Ω → Row η κ} {A' : Matrix s s ℝ} {L' : Matrix η s ℝ},
    Fits ρ δ A' P N b R → Flat A' → Flat L' → ∫ ω, g (b ω).2 (N ω + L'ᵀ *ᵥ (b ω).1 + R ω) ∂P ≤ mean g ρ A L r →
      A' = A ∧ L' = L ∧ (∀ᵐ ω ∂P, R ω = r (N ω, b ω)) ∧ ∀ u : s → ℝ, ∫ ω, (u ⬝ᵥ R ω) ^ 2 ∂P = δ * (u ⬝ᵥ A' *ᵥ u)

theorem bill_nonneg {C : ℝ} (T : Toll g C) {n : ℕ} (τ : Rows η κ n) (Y : Matrix (Fin n) s ℝ) : 0 ≤ bill g τ Y :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => T.nonneg _ _)

section sample
variable {N D : ℕ → ℕ}

/-- **Coefficients with a bounded average loss are bounded**, with high probability. -/
theorem Steep.tame (S : Steep ρ δ g) (hρ : Model ρ o) (δ0 : 0 < δ) (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ)) (c : ℝ) :
    ∃ K : ℝ, Tendsto (fun j => (data ρ (N j) (D j)).real {x | ∃ Q L, Flat Q ∧ Flat L ∧ bill g x.1 (predictor x Q L) ≤ c ∧ K < sqn Q + sqn L}) atTop (𝓝 0) := by
  obtain ⟨h, C, h₀, T, hom, le, p0, low⟩ := S.floor
  refine ⟨(2 * |c| / h₀) ^ 2, ?_⟩
  have rare : Tendsto (fun j => (data ρ (N j) (D j)).real (hits (lossy h (sphere η s) (h₀ / 2) (univ : Set (Point s η κ (N j) (D j)))))) atTop (𝓝 0) := by
    by_contra hP
    obtain ⟨ψ, p, A, L, π, -, rc, mem, k⟩ := reach_toll hρ δ0 T hN hD sphere_closed (K := 1) (fun p hp => hp.2.le) (tendsto_const_nhds (x := h₀ / 2)) (fun _ => isClosed_univ) hP
    obtain ⟨r, h1, h2, -⟩ := T.standard hρ.two rc.fit L
    have := (low A L r mem h1).trans (h2.trans k)
    linarith
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_) rare
  have pd := data_prob (ρ := ρ) (N j) (D j)
  refine measureReal_mono fun x hx => ?_
  obtain ⟨Q, L, fQ, fL, h1, h2⟩ := hx
  obtain ⟨t, ht⟩ : ∃ t, t = √(sqn Q + sqn L) := ⟨_, rfl⟩
  have K0 : 0 ≤ 2 * |c| / h₀ := by positivity
  have t0 : 2 * |c| / h₀ < t := by rw [ht]; exact Real.lt_sqrt_of_sq_lt h2
  have t1 : 0 < t := K0.trans_lt t0
  have t2 : t ^ 2 = sqn Q + sqn L := by rw [ht, Real.sq_sqrt (add_nonneg (sqn_nonneg _) (sqn_nonneg _))]
  have u : (t⁻¹) ^ 2 * (sqn Q + sqn L) = 1 := by rw [← t2]; field_simp
  refine ⟨t⁻¹ • Q, t⁻¹ • L, ⟨⟨⟨flat_gram (fQ.smul _), fL.smul _⟩, ?_⟩, ?_⟩, mem_univ _⟩
  · change ((t⁻¹ • Q)ᵀ * (t⁻¹ • Q)).trace + sqn (t⁻¹ • L) = 1
    rw [← sqn_trace, sqn_smul, sqn_smul, ← mul_add, u]
  · change bill h x.1 (predictor x (t⁻¹ • Q) (t⁻¹ • L)) ≤ h₀ / 2
    have e : bill h x.1 (predictor x (t⁻¹ • Q) (t⁻¹ • L)) = t⁻¹ * bill h x.1 (predictor x Q L) := by
      rw [predictor_smul]
      unfold bill
      have : ∀ i, h (x.1 i).2 ((t⁻¹ • predictor x Q L) i) = t⁻¹ * h (x.1 i).2 (predictor x Q L i) := fun i => hom _ _ _ (inv_nonneg.2 t1.le)
      simp only [this]
      rw [← Finset.mul_sum]; ring
    have b : bill h x.1 (predictor x Q L) ≤ |c| := by
      refine le_trans ?_ (h1.trans (le_abs_self c))
      unfold bill
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => le _ _) (by positivity)
    rw [e, inv_mul_le_iff₀ t1]
    rw [div_lt_iff₀ p0] at t0
    linarith

/-- **Rare properties of nearly optimal fits.** A closed property that no limiting fit at the least loss can have is rare. -/
theorem Steep.rare (S : Steep ρ δ g) (hρ : Model ρ o) (δ0 : 0 < δ) (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ)) {c : ℕ → ℝ} {v : ℝ} (hc : Tendsto c atTop (𝓝 v))
    {Z : ∀ j, Set (Point s η κ (N j) (D j))} (cZ : ∀ j, 0 < N j → IsClosed (Z j))
    (no : ∀ (ψ : ℕ → ℕ) (p : ∀ k, Point s η κ (N (ψ k)) (D (ψ k))) (A : Matrix s s ℝ) (L : Matrix η s ℝ) (π : ProbabilityMeasure (Tri s η κ)),
      (∀ k, p k ∈ Z (ψ k)) → Reached ρ δ ψ p A L π → Flat A → Flat L → ¬∫ x, g x.1.2.2 (full A L x) ∂(π : Measure (Tri s η κ)) ≤ v) :
    Tendsto (fun j => (data ρ (N j) (D j)).real {x | ∃ Q L, Flat Q ∧ Flat L ∧ bill g x.1 (predictor x Q L) ≤ c j ∧ (x.1, Q, L, predictor x Q L) ∈ Z j}) atTop (𝓝 0) := by
  obtain ⟨C, -, T⟩ := S.toll
  obtain ⟨K, hK⟩ := S.tame hρ δ0 hN hD (v + 1)
  let Z' : ∀ j, Set (Point s η κ (N j) (D j)) := fun j => if 0 < N j then Z j else ∅
  have cZ' : ∀ j, IsClosed (Z' j) := fun j => by
    by_cases hj : 0 < N j
    · simp only [Z', if_pos hj]; exact cZ j hj
    · simp only [Z', if_neg hj]; exact isClosed_empty
  have rare : Tendsto (fun j => (data ρ (N j) (D j)).real (hits (lossy g (disc η s K) (c j) (Z' j)))) atTop (𝓝 0) := by
    by_contra hP
    obtain ⟨ψ, p, A, L, π, z, rc, mem, k⟩ := reach_toll hρ δ0 T hN hD (disc_closed K) (K := K) (fun p hp => hp.2) hc cZ' hP
    exact no ψ p A L π (fun k => by have := z k; simp only [Z', if_pos (rc.pos k)] at this; exact this) rc mem.1.1 mem.1.2 k
  have both := rare.add hK
  rw [add_zero] at both
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ both
  filter_upwards [hN.eventually_gt_atTop 0, hc.eventually_lt_const (lt_add_one v)] with j hj hv
  have pd := data_prob (ρ := ρ) (N j) (D j)
  refine (measureReal_mono fun x hx => ?_).trans (measureReal_union_le _ _)
  obtain ⟨Q, L, fQ, fL, h1, h2⟩ := hx
  by_cases hs : sqn Q + sqn L ≤ K
  · refine Or.inl ⟨Q, L, ⟨⟨⟨flat_gram fQ, fL⟩, ?_⟩, h1⟩, ?_⟩
    · change (Qᵀ * Q).trace + sqn L ≤ K
      rw [← sqn_trace]; exact hs
    · simp only [Z', if_pos hj]; exact h2
  · exact Or.inr ⟨Q, L, fQ, fL, h1.trans hv.le, not_le.1 hs⟩

/-- The infimum of the average loss over all coefficients. -/
def bottom (g : κ → (s → ℝ) → ℝ) {n d : ℕ} (x : Sample η κ n d) : ℝ := sInf (range fun q : Matrix (Fin d) s ℝ × Matrix η s ℝ => bill g x.1 (predictor x q.1 q.2))

theorem bottom_le {C : ℝ} (T : Toll g C) {n d : ℕ} (x : Sample η κ n d) (Q : Matrix (Fin d) s ℝ) (L : Matrix η s ℝ) : bottom g x ≤ bill g x.1 (predictor x Q L) :=
  csInf_le ⟨0, by rintro _ ⟨q, rfl⟩; exact bill_nonneg T _ _⟩ ⟨(Q, L), rfl⟩

theorem bill_cent [Nonempty s] (hg : ∀ l y, g l (cent s *ᵥ y) = g l y) {n d : ℕ} (x : Sample η κ n d) (Q : Matrix (Fin d) s ℝ) (L : Matrix η s ℝ) :
    bill g x.1 (predictor x (Q * cent s) (L * cent s)) = bill g x.1 (predictor x Q L) := by
  rw [predictor_cent]
  unfold bill
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hg _ (predictor x Q L i)]
  congr 1
  rw [← vecMul_transpose, cent_symm]
  rfl

theorem bottom_lt [Nonempty s] (hg : ∀ l y, g l (cent s *ᵥ y) = g l y) {n d : ℕ} {x : Sample η κ n d} {c : ℝ} (h : bottom g x < c) : ∃ Q L, Flat Q ∧ Flat L ∧ bill g x.1 (predictor x Q L) ≤ c := by
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := exists_lt_of_csInf_lt (range_nonempty _) h
  exact ⟨q.1 * cent s, q.2 * cent s, flat_cent _, flat_cent _, by rw [bill_cent hg]; exact hq.le⟩

/-- **The least average loss is not above the loss of any fit.** -/
theorem bottom_upper {C : ℝ} (T : Toll g C) (C0 : 0 < C) (hρ : Model ρ o) (δ0 : 0 < δ) (h : Fit ρ δ A r) (L : Matrix η s ℝ) (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ))
    {ε : ℝ} (ε0 : 0 < ε) : Tendsto (fun j => (data ρ (N j) (D j)).real {x | mean g ρ A L r + ε < bottom g x}) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_) (T.attained C0 hρ δ0 h L hN hD ε0)
  have pd := data_prob (ρ := ρ) (N j) (D j)
  exact measureReal_mono fun x (hx : _ < _) Q _ => hx.trans_le (bottom_le T x Q L)

/-- **The least average loss converges** to the loss of the best fit. -/
theorem Best.bottom [Nonempty s] (S : Steep ρ δ g) (h : Best ρ δ g A L r) (hρ : Model ρ o) (δ0 : 0 < δ) (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ))
    {ε : ℝ} (ε0 : 0 < ε) : Tendsto (fun j => (data ρ (N j) (D j)).real {x | ε < |MNL.bottom g x - mean g ρ A L r|}) atTop (𝓝 0) := by
  obtain ⟨C, C0, T⟩ := S.toll
  have up := bottom_upper T C0 hρ δ0 h.fit L hN hD ε0
  have dn := S.rare hρ δ0 hN hD (tendsto_const_nhds (x := mean g ρ A L r - ε)) (Z := fun _ => univ) (fun _ _ => isClosed_univ) fun ψ p A' L' π _ rc fA fL k => by
    obtain ⟨r', h1, h2, -⟩ := T.standard hρ.two rc.fit L'
    have := (h.least A' L' r' fA fL h1).trans (h2.trans k)
    linarith
  have both := up.add dn
  rw [add_zero] at both
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_) both
  have pd := data_prob (ρ := ρ) (N j) (D j)
  refine (measureReal_mono fun x hx => ?_).trans (measureReal_union_le _ _)
  have hx : ε < |MNL.bottom g x - mean g ρ A L r| := hx
  rcases lt_abs.1 hx with h1 | h1
  · exact Or.inl (show mean g ρ A L r + ε < MNL.bottom g x by linarith)
  · obtain ⟨Q, L', a1, a2, a3⟩ := bottom_lt S.gaps (show MNL.bottom g x < mean g ρ A L r - ε by linarith)
    exact Or.inr ⟨Q, L', a1, a2, a3, mem_univ _⟩

theorem gone {ι τ : Type} [Fintype ι] [Fintype τ] {M : ℕ → Matrix ι τ ℝ} {B : Matrix ι τ ℝ} (hM : Tendsto M atTop (𝓝 B)) : Tendsto (fun k => sqn (M k - B)) atTop (𝓝 0) := by
  have := (continuous_sqn.tendsto (B - B)).comp (hM.sub_const B)
  rw [sub_self] at this
  have z : sqn (0 : Matrix ι τ ℝ) = 0 := by simp [sqn]
  rwa [z] at this

/-- **Nearly optimal fits** have the parameters and the law of the best fit. -/
theorem Best.near (S : Steep ρ δ g) (h : Best ρ δ g A L r) (hρ : Model ρ o) (δ0 : 0 < δ) (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ))
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 (mean g ρ A L r))) {ε : ℝ} (ε0 : 0 < ε) :
    Tendsto (fun j => (data ρ (N j) (D j)).real {x | ∃ Q L', Flat Q ∧ Flat L' ∧ bill g x.1 (predictor x Q L') ≤ c j ∧ (x.1, Q, L', predictor x Q L') ∈ strayed A L (predLaw ρ A L r) ε (N j) (D j)}) atTop (𝓝 0) := by
  refine S.rare hρ δ0 hN hD hc (fun j hj => strayed_closed _ ε hj _) fun ψ p A' L' π z rc fA fL k => ?_
  obtain ⟨e1, e2, s1, s2⟩ := h.only rc.fit fA fL k
  subst e1 e2
  have t1 := rc.trained hρ.two (fun v => (s2 v).ge) (half_pos ε0)
  rw [pred_law h.fit rc.fit s1] at t1
  obtain ⟨n, g1, g2, g3⟩ := (t1.and (((gone rc.gram).eventually_lt_const ε0).and ((gone rc.coef).eventually_lt_const ε0))).exists
  rcases z n with h1 | h1 | h1
  · exact absurd (show ε ≤ _ from h1) (not_le.2 g2)
  · exact absurd (show ε ≤ _ from h1) (not_le.2 g3)
  · have h1 : ENNReal.ofReal ε ≤ W2 (MNL.trained (p n).1 (p n).2.2.2) (predLaw ρ A' L' r) := h1
    exact absurd (h1.trans g1) (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff ε0).2 (half_lt_self ε0)))

end sample

/-- A sequence that is small in probability is below a deterministic sequence that tends to zero. -/
theorem small_seq {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)] {P : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (P j)] {e : ∀ j, Ω j → ℝ}
    (h : ∀ θ, 0 < θ → Tendsto (fun j => (P j).real {x | θ < e j x}) atTop (𝓝 0)) :
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧ (∀ j, 0 < t j) ∧ Tendsto (fun j => (P j).real {x | t j < e j x}) atTop (𝓝 0) := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun n : ℕ => 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have a0 : ∀ n, 0 < a n := fun n => by rw [ha]; positivity
  have al : Tendsto a atTop (𝓝 0) := by rw [ha]; exact tendsto_one_div_add_atTop_nhds_zero_nat
  have ex : ∀ n, ∃ J : ℕ, ∀ j, J ≤ j → (P j).real {x | a n < e j x} < a n := fun n => eventually_atTop.1 ((h (a n) (a0 n)).eventually_lt_const (a0 n))
  choose J hJ using ex
  -- the largest index allowed at `j`
  let good : ℕ → ℕ → Prop := fun j n => ∀ m ≤ n, m ≤ j ∧ J m ≤ j
  have dec : ∀ j, DecidablePred (good j) := fun j => Classical.decPred _
  let k : ℕ → ℕ := fun j => @Nat.findGreatest (good j) (dec j) j
  have kl : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    obtain ⟨M, hM⟩ : ∃ M, ∀ m ≤ n, m ≤ M ∧ J m ≤ M := ⟨n + ∑ m ∈ Finset.range (n + 1), J m, fun m hm => ⟨by omega, by
      have : J m ≤ ∑ m ∈ Finset.range (n + 1), J m := Finset.single_le_sum (f := J) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
      omega⟩⟩
    filter_upwards [eventually_ge_atTop M] with j hj
    exact @Nat.le_findGreatest _ (good j) (dec j) _ (((hM n le_rfl).1).trans hj) fun m hm => ⟨(hM m hm).1.trans hj, (hM m hm).2.trans hj⟩
  refine ⟨fun j => a (k j), al.comp kl, fun j => a0 _, ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ (al.comp kl)
  filter_upwards [kl.eventually_ge_atTop 1] with j hj
  have : good j (k j) := by
    let _ := dec j
    exact Nat.findGreatest_of_ne_zero (P := good j) (n := j) rfl (by omega)
  exact (hJ (k j) j (this (k j) le_rfl).2).le

section sample
variable {N D : ℕ → ℕ}

/-- A property that is rare for fits below any sequence tending to the least loss is rare for fits within `o_p(1)` of the infimum. -/
theorem Best.slack [Nonempty s] (S : Steep ρ δ g) (h : Best ρ δ g A L r) (hρ : Model ρ o) (δ0 : 0 < δ) (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ))
    {e : ∀ j, Sample η κ (N j) (D j) → ℝ} (he : ∀ θ, 0 < θ → Tendsto (fun j => (data ρ (N j) (D j)).real {x | θ < e j x}) atTop (𝓝 0)) {W : ∀ j, Set (Point s η κ (N j) (D j))}
    (hW : ∀ c : ℕ → ℝ, Tendsto c atTop (𝓝 (mean g ρ A L r)) →
      Tendsto (fun j => (data ρ (N j) (D j)).real {x | ∃ Q L', Flat Q ∧ Flat L' ∧ bill g x.1 (predictor x Q L') ≤ c j ∧ (x.1, Q, L', predictor x Q L') ∈ W j}) atTop (𝓝 0)) :
    Tendsto (fun j => (data ρ (N j) (D j)).real {x | ∃ Q L', Flat Q ∧ Flat L' ∧ bill g x.1 (predictor x Q L') ≤ MNL.bottom g x + e j x ∧ (x.1, Q, L', predictor x Q L') ∈ W j}) atTop (𝓝 0) := by
  have pd := fun j => data_prob (ρ := ρ) (N j) (D j)
  obtain ⟨t, t1, -, t2⟩ := small_seq he
  obtain ⟨u, u1, -, u2⟩ := small_seq fun θ θ0 => h.bottom S hρ δ0 hN hD θ0
  have c1 : Tendsto (fun j => mean g ρ A L r + u j + t j) atTop (𝓝 (mean g ρ A L r)) := by
    have := (tendsto_const_nhds (x := mean g ρ A L r)).add (u1.add t1)
    simpa [add_assoc] using this
  have all := (hW _ c1).add (t2.add u2)
  rw [add_zero, add_zero] at all
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_) all
  refine (measureReal_mono fun x hx => ?_).trans ((measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le _ _) _))
  obtain ⟨Q, L', a1, a2, a3, a4⟩ := hx
  by_cases b1 : t j < e j x
  · exact Or.inr (Or.inl b1)
  by_cases b2 : u j < |MNL.bottom g x - mean g ρ A L r|
  · exact Or.inr (Or.inr b2)
  refine Or.inl ⟨Q, L', a1, a2, a3.trans ?_, a4⟩
  have := (abs_le.1 (not_lt.1 b2)).2
  linarith [not_lt.1 b1]

/-- **Every fit within `o_p(1)` of the infimum** has the parameters and the law of the best fit. -/
theorem Best.close [Nonempty s] (S : Steep ρ δ g) (h : Best ρ δ g A L r) (hρ : Model ρ o) (δ0 : 0 < δ) (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ))
    {e : ∀ j, Sample η κ (N j) (D j) → ℝ} (he : ∀ θ, 0 < θ → Tendsto (fun j => (data ρ (N j) (D j)).real {x | θ < e j x}) atTop (𝓝 0)) {ε : ℝ} (ε0 : 0 < ε) :
    Tendsto (fun j => (data ρ (N j) (D j)).real {x | ∃ Q L', Flat Q ∧ Flat L' ∧ bill g x.1 (predictor x Q L') ≤ MNL.bottom g x + e j x ∧
      (x.1, Q, L', predictor x Q L') ∈ strayed A L (predLaw ρ A L r) ε (N j) (D j)}) atTop (𝓝 0) :=
  h.slack S hρ δ0 hN hD he fun _ hc => h.near S hρ δ0 hN hD hc ε0

/-- **Averages of a test function** over the rows of a nearly optimal fit converge. -/
theorem Best.tested [Nonempty s] (S : Steep ρ δ g) (h : Best ρ δ g A L r) (hρ : Model ρ o) (δ0 : 0 < δ) (hN : Tendsto N atTop atTop) (hD : Tendsto (fun j => (D j : ℝ) / N j) atTop (𝓝 δ))
    {e : ∀ j, Sample η κ (N j) (D j) → ℝ} (he : ∀ θ, 0 < θ → Tendsto (fun j => (data ρ (N j) (D j)).real {x | θ < e j x}) atTop (𝓝 0)) (F : BoundedContinuousFunction (Row η κ × (s → ℝ)) ℝ)
    {ε : ℝ} (ε0 : 0 < ε) :
    Tendsto (fun j => (data ρ (N j) (D j)).real {x | ∃ Q L', Flat Q ∧ Flat L' ∧ bill g x.1 (predictor x Q L') ≤ MNL.bottom g x + e j x ∧
      ε ≤ |((N j : ℕ) : ℝ)⁻¹ * ∑ i, F (x.1 i, predictor x Q L' i) - ∫ ω, F (ω.2, pred A L r ω) ∂(base s ρ)|}) atTop (𝓝 0) := by
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ ω, F (ω.2, pred A L r ω) ∂(base s ρ) := ⟨_, rfl⟩
  rw [← hI]
  refine h.slack S hρ δ0 hN hD he (W := fun j => {p | ε ≤ |((N j : ℕ) : ℝ)⁻¹ * ∑ i, F (p.1 i, p.2.2.2 i) - I|}) fun c hc => S.rare hρ δ0 hN hD hc (fun j _ => ?_) fun ψ p A' L' π z rc fA fL k => ?_
  · have c3 : Continuous fun p : Point s η κ (N j) (D j) => p.2.2.2 := continuous_snd.comp (continuous_snd.comp continuous_snd)
    refine isClosed_le continuous_const (((continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)).sub continuous_const).abs)
    exact F.continuous.comp (((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp c3))
  · obtain ⟨e1, e2, s1, -⟩ := h.only rc.fit fA fL k
    subst e1 e2
    have w := rc.weak F
    have e3 : ∫ x, F (x.1.2, full A' L' x) ∂(π : Measure (Tri s η κ)) = I := by
      let u : (s → ℝ) × Row η κ → ℝ := fun a => F (a.2, a.1 + L'ᵀ *ᵥ a.2.1 + r a)
      have mu : Measurable u := F.continuous.measurable.comp (measurable_snd.prodMk ((measurable_fst.add ((mulVec_cont _).measurable.comp (measurable_fst.comp measurable_snd))).add h.fit.1))
      have a1 : ∫ x, F (x.1.2, full A' L' x) ∂(π : Measure (Tri s η κ)) = ∫ x : Tri s η κ, u (root A' *ᵥ x.1.1, x.1.2) ∂(π : Measure (Tri s η κ)) := integral_congr_ae (s1.mono fun x hx => by
        change F (x.1.2, root A' *ᵥ x.1.1 + L'ᵀ *ᵥ x.1.2.1 + x.2) = F (x.1.2, root A' *ᵥ x.1.1 + L'ᵀ *ᵥ x.1.2.1 + r (root A' *ᵥ x.1.1, x.1.2))
        rw [← hx])
      have a2 := integral_map (μ := (π : Measure (Tri s η κ))) (rc.fit.mN.prodMk rc.fit.mb).aemeasurable mu.aestronglyMeasurable
      have mp := MNL.seen_law ρ A'
      have a3 := integral_map (μ := base s ρ) mp.measurable.aemeasurable mu.aestronglyMeasurable
      rw [mp.map_eq] at a3
      rw [rc.fit.law] at a2
      rw [a1, hI, ← a2, a3]
      rfl
    rw [e3] at w
    have a4 : ∀ k, ∫ x, F x ∂(empLaw (p k).1 (p k).2.2.2) = ((N (ψ k) : ℕ) : ℝ)⁻¹ * ∑ i, F ((p k).1 i, (p k).2.2.2 i) := fun k => by
      have m1 : Measurable fun i => ((p k).1 i, (p k).2.2.2 i) := measurable_of_countable _
      exact (integral_map m1.aemeasurable F.continuous.measurable.aestronglyMeasurable).trans (integral_unif _)
    simp only [a4] at w
    have w2 := (w.sub_const I).abs
    rw [sub_self, abs_zero] at w2
    obtain ⟨n, hn⟩ := (w2.eventually_lt_const ε0).exists
    exact absurd (z n) (not_le.2 hn)

end sample

end MNL
