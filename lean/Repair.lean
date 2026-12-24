import Fitted
import Bands.TameEvent

/-! **Correcting small errors (Lemma 6).** A Gaussian block with a positive fraction of columns turns
an error of small root mean square into a uniformly small one at a small cost. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {ι τ : Type} [Fintype ι] [Fintype τ]

/-- The Euclidean norm. -/
def nm (v : ι → ℝ) : ℝ := √(len v)

theorem nm_nonneg (v : ι → ℝ) : 0 ≤ nm v := Real.sqrt_nonneg _

theorem nm_sq (v : ι → ℝ) : nm v ^ 2 = len v := Real.sq_sqrt (len_nonneg v)

theorem nm_eq (v : ι → ℝ) : nm v = ‖WithLp.toLp 2 v‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold nm len dotProduct
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]

theorem nm_add (u v : ι → ℝ) : nm (u + v) ≤ nm u + nm v := by
  rw [nm_eq, nm_eq, nm_eq, WithLp.toLp_add]
  exact norm_add_le _ _

theorem nm_smul (c : ℝ) (v : ι → ℝ) : nm (c • v) = |c| * nm v := by
  rw [nm_eq, nm_eq, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

theorem nm_neg (v : ι → ℝ) : nm (-v) = nm v := by
  rw [nm_eq, nm_eq, WithLp.toLp_neg, norm_neg]

theorem dot_nm (u v : ι → ℝ) : u ⬝ᵥ v ≤ nm u * nm v := by
  have h := real_inner_le_norm (WithLp.toLp 2 v) (WithLp.toLp 2 u)
  rw [nm_eq, nm_eq, mul_comm]
  refine le_trans (le_of_eq ?_) h
  rw [EuclideanSpace.inner_toLp_toLp]
  simp

theorem nm_zero_iff {v : ι → ℝ} (h : nm v = 0) : v = 0 := by
  have h1 : len v = 0 := by rw [← nm_sq, h]; norm_num
  exact dotProduct_self_eq_zero.1 h1

/-- A bound on a matrix is a bound on its transpose. -/
theorem trans_bound {H : Matrix ι τ ℝ} {c : ℝ} (c0 : 0 < c) (h : ∀ v, len (H *ᵥ v) ≤ c * len v) (u : ι → ℝ) :
    len (Hᵀ *ᵥ u) ≤ c * len u := by
  have k : ((√c)⁻¹ • H) ∈ contractions ι τ := fun v => by
    rw [smul_mulVec, smul_dotProduct, dotProduct_smul, smul_smul, ← mul_inv, Real.mul_self_sqrt c0.le, smul_eq_mul, inv_mul_le_iff₀ c0]
    exact h v
  have k' := transpose_mem k u
  rw [transpose_smul, smul_mulVec, smul_dotProduct, dotProduct_smul, smul_smul, ← mul_inv, Real.mul_self_sqrt c0.le, smul_eq_mul,
    inv_mul_le_iff₀ c0] at k'
  exact k'

/-- The restricted bound extends to all vectors at the price of the sum of absolute values. -/
theorem spread {n p : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin p) ℝ} {L c η : ℝ} (c0 : 0 < c) (L0 : 0 < L) (η0 : 0 < η)
    (h : Band.Tame A L c (η * n)) (x : Fin n → ℝ) :
    c * nm x ≤ nm (Aᵀ *ᵥ x) + (c + L) / √η * ((∑ i, |x i|) / √n) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have sn : 0 < √(n : ℝ) := Real.sqrt_pos.2 n0
  have sη : 0 < √η := Real.sqrt_pos.2 η0
  rcases (nm_nonneg x).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    have := nm_nonneg (Aᵀ *ᵥ x)
    have : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    positivity
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, |x i| := ⟨_, rfl⟩
  have S0 : 0 < S := by
    rw [hS]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun hz => ?_
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (x i)).1 hz.symm
    have hx : x = 0 := funext fun i => abs_eq_zero.1 (this i (Finset.mem_univ i))
    rw [hx] at h0
    simp [nm, len] at h0
  obtain ⟨t, ht⟩ : ∃ t, t = S / (η * n) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  let I : Finset (Fin n) := Finset.univ.filter fun i => t < |x i|
  let y : Fin n → ℝ := fun i => if i ∈ I then x i else 0
  let z : Fin n → ℝ := fun i => if i ∈ I then 0 else x i
  have e : x = y + z := funext fun i => by simp only [y, z, Pi.add_apply]; split_ifs <;> simp
  have cI : (I.card : ℝ) ≤ η * n := by
    have h1 : I.card * t ≤ S := by
      rw [hS, ← nsmul_eq_mul, ← Finset.sum_const]
      have a1 : ∑ i ∈ I, t ≤ ∑ i ∈ I, |x i| := Finset.sum_le_sum fun i hi => (Finset.mem_filter.1 hi).2.le
      exact a1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun i _ _ => abs_nonneg (x i))
    rw [← le_div_iff₀ t0] at h1
    refine h1.trans (le_of_eq ?_)
    rw [ht]; field_simp
  have b1 : c * nm y ≤ nm (Aᵀ *ᵥ y) := by
    have := h.lower y I cI fun i hi => if_neg hi
    have e1 : ∀ {k : ℕ} (v : Fin k → ℝ), ∑ i, v i ^ 2 = len v := fun v => Finset.sum_congr rfl fun i _ => sq (v i)
    rw [e1, e1] at this
    unfold nm
    rw [← Real.sqrt_sq c0.le, ← Real.sqrt_mul (sq_nonneg c)]
    exact Real.sqrt_le_sqrt this
  have up : ∀ v, nm (Aᵀ *ᵥ v) ≤ L * nm v := fun v => by
    have := trans_bound (H := A) (c := L ^ 2) (by positivity) (fun w => by
      have := h.upper w
      have e1 : ∀ {k : ℕ} (v : Fin k → ℝ), ∑ i, v i ^ 2 = len v := fun v => Finset.sum_congr rfl fun i _ => sq _
      rwa [e1, e1] at this) v
    unfold nm
    conv_rhs => rw [← Real.sqrt_sq L0.le, ← Real.sqrt_mul (sq_nonneg L)]
    exact Real.sqrt_le_sqrt this
  have b2 : nm z ≤ S / (√η * √n) := by
    have : len z ≤ t * S := by
      rw [hS, Finset.mul_sum]
      unfold len dotProduct
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [z]
      split_ifs with hi
      · rw [mul_zero]; positivity
      · have : |x i| ≤ t := by
          by_contra hc
          exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, not_le.1 hc⟩)
        rw [← abs_mul_abs_self (x i)]
        exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    unfold nm
    refine (Real.sqrt_le_sqrt this).trans (le_of_eq ?_)
    rw [ht, ← Real.sqrt_mul η0.le, div_mul_eq_mul_div, ← sq, Real.sqrt_div (sq_nonneg S), Real.sqrt_sq S0.le]
  have b3 : nm (Aᵀ *ᵥ y) ≤ nm (Aᵀ *ᵥ x) + L * nm z := by
    have : Aᵀ *ᵥ y = Aᵀ *ᵥ x + Aᵀ *ᵥ (-z) := by
      rw [← mulVec_add]; congr 1; rw [e]; abel
    rw [this]
    refine (nm_add _ _).trans ?_
    have := up (-z)
    rw [nm_neg] at this
    linarith
  have b4 : nm x ≤ nm y + nm z := by conv_lhs => rw [e]
                                     exact nm_add _ _
  have b5 : (c + L) / √η * (S / √n) = (c + L) * (S / (√η * √n)) := by field_simp
  rw [← hS, b5]
  have b6 := mul_le_mul_of_nonneg_left b2 (show 0 ≤ c + L by positivity)
  have b7 := mul_le_mul_of_nonneg_left b4 c0.le
  linarith

/-- The dual form: every vector of the ball is an image plus a uniformly small vector. -/
theorem spread_dual {n p : ℕ} {A : Matrix (Fin n) (Fin p) ℝ} {c b : ℝ} (c0 : 0 < c) (b0 : 0 ≤ b)
    (h : ∀ x : Fin n → ℝ, c * nm x ≤ nm (Aᵀ *ᵥ x) + b * ∑ i, |x i|) (e : Fin n → ℝ) :
    ∃ w z, e = A *ᵥ w + z ∧ nm w ≤ nm e / c ∧ ∀ i, |z i| ≤ b * (nm e / c) := by
  let K : Set (Fin n → ℝ) := (fun q : (Fin p → ℝ) × (Fin n → ℝ) => A *ᵥ q.1 + q.2) '' ({w | nm w ≤ 1} ×ˢ {z | ∀ i, |z i| ≤ b})
  have cnm : ∀ k : ℕ, Continuous fun w : Fin k → ℝ => nm w := fun k => by
    unfold nm len dotProduct; fun_prop
  have k1 : IsCompact {w : Fin p → ℝ | nm w ≤ 1} := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (cnm p) continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : Fin p → ℝ)) (r := 1)).subset fun w hw => ?_
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg one_pos.le).2 fun i => ?_
    refine le_trans ?_ (show nm w ≤ 1 from hw)
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    rw [sq]
    exact Finset.single_le_sum (f := fun i => w i * w i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
  have k2 : IsCompact {z : Fin n → ℝ | ∀ i, |z i| ≤ b} := by
    have : {z : Fin n → ℝ | ∀ i, |z i| ≤ b} = Metric.closedBall 0 b := by
      ext z
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg b0]
      rfl
    rw [this]
    exact isCompact_closedBall _ _
  have kK : IsCompact K := (k1.prod k2).image (by fun_prop)
  have cK : Convex ℝ K := by
    refine Convex.is_linear_image (Convex.prod ?_ ?_) ⟨fun x y => ?_, fun a x => ?_⟩
    · intro x hx y hy a b' a0 b0' hab
      have hx : nm x ≤ 1 := hx
      have hy : nm y ≤ 1 := hy
      change nm (a • x + b' • y) ≤ 1
      refine (nm_add _ _).trans ?_
      rw [nm_smul, nm_smul, abs_of_nonneg a0, abs_of_nonneg b0']
      nlinarith
    · intro x hx y hy a b' a0 b0' hab i
      have hx := hx i
      have hy := hy i
      change |a * x i + b' * y i| ≤ b
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg a0, abs_of_nonneg b0']
      calc a * |x i| + b' * |y i| ≤ a * b + b' * b := by gcongr
        _ = b := by rw [← add_mul, hab, one_mul]
    · simp only [Prod.fst_add, Prod.snd_add, mulVec_add]; abel
    · simp only [Prod.smul_fst, Prod.smul_snd, mulVec_smul, smul_add]
  have ball : ∀ u : Fin n → ℝ, nm u ≤ c → u ∈ K := fun u hu => by
    by_contra hcon
    obtain ⟨f, r, h1, h2⟩ := geometric_hahn_banach_closed_point cK kK.isClosed hcon
    let x : Fin n → ℝ := fun i => f (Pi.single i 1)
    have fx : ∀ y : Fin n → ℝ, f y = x ⬝ᵥ y := fun y => by
      conv_lhs => rw [pi_eq_sum_univ y]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      congr 2
      ext j
      simp [Pi.single_apply, eq_comm]
    let w : Fin p → ℝ := (nm (Aᵀ *ᵥ x))⁻¹ • (Aᵀ *ᵥ x)
    let z : Fin n → ℝ := fun i => b * SignType.sign (x i)
    have hw : nm w ≤ 1 := by
      simp only [w]
      rw [nm_smul, abs_of_nonneg (inv_nonneg.2 (nm_nonneg _))]
      exact inv_mul_le_one
    have hz : ∀ i, |z i| ≤ b := fun i => by
      simp only [z, abs_mul, abs_of_nonneg b0]
      refine mul_le_of_le_one_right b0 ?_
      rcases lt_trichotomy (x i) 0 with h | h | h <;> simp [h]
    have h3 := h1 (A *ᵥ w + z) ⟨(w, z), ⟨hw, hz⟩, rfl⟩
    rw [fx] at h2 h3
    have e1 : x ⬝ᵥ (A *ᵥ w + z) = nm (Aᵀ *ᵥ x) + b * ∑ i, |x i| := by
      rw [dotProduct_add, dotProduct_mulVec, ← mulVec_transpose]
      congr 1
      · simp only [w]
        rw [dotProduct_smul, smul_eq_mul]
        change _ * len _ = _
        rw [← nm_sq]
        rcases (nm_nonneg (Aᵀ *ᵥ x)).eq_or_lt with h0 | h0
        · rw [← h0]; ring
        · field_simp
      · unfold dotProduct
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [z]
        rw [mul_left_comm, self_mul_sign]
    have h4 := dot_nm x u
    have h5 := mul_le_mul_of_nonneg_left hu (nm_nonneg x)
    have := h x
    linarith
  rcases (nm_nonneg e).eq_or_lt with h0 | h0
  · refine ⟨0, 0, ?_, ?_, fun i => ?_⟩
    · rw [nm_zero_iff h0.symm]; simp
    · rw [← h0]; simp [nm, len]
    · rw [← h0]; simp
  · obtain ⟨⟨w, z⟩, ⟨hw, hz⟩, hwz⟩ := ball ((c / nm e) • e) (by
      rw [nm_smul, abs_of_nonneg (by positivity)]
      exact (div_mul_cancel₀ c h0.ne').le)
    have t0 : 0 < nm e / c := by positivity
    refine ⟨(nm e / c) • w, (nm e / c) • z, ?_, ?_, fun i => ?_⟩
    · rw [mulVec_smul, ← smul_add]
      have : A *ᵥ w + z = (c / nm e) • e := hwz
      rw [this, smul_smul]
      have : nm e / c * (c / nm e) = 1 := by field_simp
      rw [this, one_smul]
    · rw [nm_smul, abs_of_pos t0]
      exact mul_le_of_le_one_right t0.le hw
    · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos t0, mul_comm]
      exact mul_le_mul_of_nonneg_right (hz i) t0.le

/-- What a good block does. -/
def Mends {n p : ℕ} (B : Matrix (Fin n) (Fin p) ℝ) (C : ℝ) : Prop :=
  ∀ e : Fin n → ℝ, ∃ w z, e = B *ᵥ w + z ∧ nm w ≤ C * (nm e / √n) ∧ ∀ i, |z i| ≤ C * (nm e / √n)

/-- **Correcting small errors (Lemma 6).** The probability of failure is exponentially small. -/
theorem correct_margin {q : ℝ} (q0 : 0 < q) : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ n p : ℕ, 0 < n → q / 2 * n ≤ p → p ≤ 2 * q * n →
    gmat (Fin n) (Fin p) {B | ¬Mends B C} ≤ ENNReal.ofReal (2 * Real.exp (-(κ * n))) := by
  obtain ⟨L, c, η, κ, c0, cL, η0, κ0, H⟩ := Band.tame_event (Real.sqrt_pos.2 q0)
  rw [Real.sq_sqrt q0.le] at H
  have L0 : 0 < L := c0.trans_le cL
  have sη : 0 < √η := Real.sqrt_pos.2 η0
  obtain ⟨b, hb⟩ : ∃ b, b = (c + L) / √η := ⟨_, rfl⟩
  have b0 : 0 < b := by rw [hb]; positivity
  refine ⟨(1 + b) / c, κ, by positivity, κ0, fun n p hn h1 h2 => (measure_mono fun B hB => ?_).trans (H n p hn h1 h2)⟩
  refine fun tame => hB fun e => ?_
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have sn : 0 < √(n : ℝ) := Real.sqrt_pos.2 n0
  have s1 := spread hn c0 L0 η0 tame
  obtain ⟨w, z, e1, e2, e3⟩ := spread_dual (A := (√n)⁻¹ • B) (b := b / √n) c0 (by positivity) (fun x => (s1 x).trans (le_of_eq (by
    rw [← hb]; ring))) e
  have r0 : 0 ≤ nm e / √n := div_nonneg (nm_nonneg _) sn.le
  refine ⟨(√n)⁻¹ • w, z, ?_, ?_, fun i => (e3 i).trans ?_⟩
  · rw [e1, mulVec_smul, smul_mulVec]
  · rw [nm_smul, abs_of_pos (inv_pos.2 sn)]
    calc (√n)⁻¹ * nm w ≤ (√n)⁻¹ * (nm e / c) := by gcongr
      _ = 1 / c * (nm e / √n) := by ring
      _ ≤ _ := by gcongr; linarith
  · calc b / √n * (nm e / c) = b / c * (nm e / √n) := by ring
      _ ≤ _ := by gcongr; linarith

/-- The matrix form, applied to each column. -/
theorem Mends.columns {s : Type} [Fintype s] {n p : ℕ} {B : Matrix (Fin n) (Fin p) ℝ} {C : ℝ} (C0 : 0 < C) (h : Mends B C) (E : Matrix (Fin n) s ℝ) :
    ∃ (W : Matrix (Fin p) s ℝ) (Z : Matrix (Fin n) s ℝ), E = B * W + Z ∧ sqn W ≤ C ^ 2 * (sqn E / n) ∧ ∀ i j, |Z i j| ≤ C * √(sqn E / n) := by
  choose w z h1 h2 h3 using fun j : s => h fun i => E i j
  have c1 : ∀ j, len (fun i => E i j) ≤ sqn E := fun j => by
    unfold sqn len dotProduct
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq]
    exact Finset.single_le_sum (f := fun j => E i j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  refine ⟨Matrix.of fun i j => w j i, Matrix.of fun i j => z j i, ?_, ?_, fun i j => (h3 j i).trans ?_⟩
  · ext i j
    exact congrFun (h1 j) i
  · have e1 : sqn (Matrix.of fun i j => w j i) = ∑ j, len (w j) := by
      unfold sqn len dotProduct
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => sq _
    have e2 : sqn E = ∑ j, len fun i => E i j := by
      unfold sqn len dotProduct
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => sq _
    rw [e1, e2, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← nm_sq, ← nm_sq]
    refine (pow_le_pow_left₀ (nm_nonneg _) (h2 j) 2).trans (le_of_eq ?_)
    rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  · refine mul_le_mul_of_nonneg_left ?_ C0.le
    unfold nm
    rw [← Real.sqrt_div (len_nonneg _)]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (c1 j) (Nat.cast_nonneg n))

end MNL
