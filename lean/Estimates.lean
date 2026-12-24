import Finest
import Unique
import Infimum

/-! **Maximum likelihood within the groups.** The multinomial loss of a rigid group has a unique centered minimizer, and
a strict separator between rigid groups gives the infimum of the full loss. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ G : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ] [Fintype G] [DecidableEq G] [Nonempty G]
  [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] {n d : ℕ}

open Classical in
/-- **The negative log likelihood of the group `f`** on its own rows. The label is read among the labels of the group. -/
def groupLoss (f : G → κ) (x : Sample η κ n d) (Q : Matrix (Fin d) G ℝ) (L : Matrix η G ℝ) : ℝ :=
  ∑ r with (x.1 r).2 ∈ range f, loss (predictor x Q L r) (Function.invFun f (x.1 r).2)

/-- **The total negative log likelihood.** -/
def fullLoss (x : Sample η κ n d) (Q : Matrix (Fin d) κ ℝ) (L : Matrix η κ ℝ) : ℝ := ∑ r, loss (scores x Q L r) (x.1 r).2

/-- A maximum likelihood estimate of the group `f` in centered coordinates. It minimizes the loss among all coefficients. -/
def Estimate (f : G → κ) (x : Sample η κ n d) (c : Matrix (Fin d) G ℝ × Matrix η G ℝ) : Prop :=
  (Flat c.1 ∧ Flat c.2) ∧ ∀ Q L, groupLoss f x c.1 c.2 ≤ groupLoss f x Q L

theorem loss_gaps {I : Type} [Fintype I] {y y' : I → ℝ} (l : I) (h : ∀ i, y i - y l = y' i - y' l) : loss y l = loss y' l := by
  unfold loss MNL.normal
  simp only [h]

theorem predictor_cent (x : Sample η κ n d) (Q : Matrix (Fin d) G ℝ) (L : Matrix η G ℝ) : predictor x (Q * cent G) (L * cent G) = predictor x Q L * cent G := by
  unfold predictor; rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]

theorem flat_cent {ι : Type} (M : Matrix ι G ℝ) : Flat (M * cent G) := by
  unfold Flat; rw [← mulVec_mulVec, show cent G *ᵥ 1 = 0 from cent_flat, mulVec_zero]

/-- Centering the coefficients does not change the loss. -/
theorem groupLoss_cent (f : G → κ) (x : Sample η κ n d) (Q : Matrix (Fin d) G ℝ) (L : Matrix η G ℝ) : groupLoss f x (Q * cent G) (L * cent G) = groupLoss f x Q L := by
  unfold groupLoss
  refine Finset.sum_congr rfl fun r _ => loss_gaps _ fun i => ?_
  rw [predictor_cent, mul_cent, mul_cent]; ring

/-- The centered coefficients as one space. -/
def Centered (η G : Type) [Fintype G] (d : ℕ) : Submodule ℝ ((Fin d ⊕ η) → G → ℝ) where
  carrier := {c | ∀ a, ∑ j, c a j = 0}
  add_mem' := fun {b c} hb hc a => by simp only [Pi.add_apply, Finset.sum_add_distrib, hb a, hc a, add_zero]
  zero_mem' := fun a => by simp
  smul_mem' := fun t c hc a => by simp only [Pi.smul_apply, ← Finset.smul_sum, hc a, smul_zero]

/-- The two coefficient matrices of a point of the space. -/
def upper (c : (Fin d ⊕ η) → G → ℝ) : Matrix (Fin d) G ℝ := Matrix.of fun a j => c (Sum.inl a) j
def lower (c : (Fin d ⊕ η) → G → ℝ) : Matrix η G ℝ := Matrix.of fun a j => c (Sum.inr a) j

theorem centered_flat (c : Centered η G d) : Flat (upper c.1) ∧ Flat (lower c.1) := by
  constructor <;> funext a
  · have := c.2 (Sum.inl a); simpa [mulVec, dotProduct, upper] using this
  · have := c.2 (Sum.inr a); simpa [mulVec, dotProduct, lower] using this

/-- One score as a linear function of the coefficients. -/
def scoreMap (x : Sample η κ n d) (r : Fin n) (i : G) : Centered η G d →ₗ[ℝ] ℝ where
  toFun c := predictor x (upper c.1) (lower c.1) r i
  map_add' b c := by
    have : predictor x (upper (b + c).1) (lower (b + c).1) = predictor x (upper b.1) (lower b.1) + predictor x (upper c.1) (lower c.1) := by rw [← predictor_add]; rfl
    rw [this]; rfl
  map_smul' t c := by
    have : predictor x (upper (t • c).1) (lower (t • c).1) = t • predictor x (upper c.1) (lower c.1) := by rw [← predictor_smul]; rfl
    rw [this]; rfl

/-- **A rigid group has a unique finite maximum likelihood estimate in centered coordinates.** -/
theorem Rigid.unique_estimate {f : G → κ} (hf : Function.Injective f) {x : Sample η κ n d} (h : Rigid f x) : ∃! c, Estimate f x c := by
  classical
  let R := {r : Fin n // (x.1 r).2 ∈ range f}
  let l : R → G := fun r => Function.invFun f (x.1 r.1).2
  let X : R → G → Centered η G d →ₗ[ℝ] ℝ := fun r i => scoreMap x r.1 i
  have fl : ∀ r : R, f (l r) = (x.1 r.1).2 := fun r => by
    obtain ⟨i, hi⟩ := r.2
    change f (Function.invFun f (x.1 r.1).2) = _
    rw [← hi, Function.leftInverse_invFun hf]
  have ls : ∀ c : Centered η G d, Block.risk X l c = groupLoss f x (upper c.1) (lower c.1) := fun c => by
    unfold groupLoss Block.risk
    exact (Finset.sum_subtype (Finset.univ.filter fun r => (x.1 r).2 ∈ range f) (fun r => by simp) fun r => loss (predictor x (upper c.1) (lower c.1) r) (Function.invFun f (x.1 r).2)).symm
  have small : ∀ c : Centered η G d, upper c.1 = 0 ∧ lower c.1 = 0 → c = 0 := fun c hc => by
    refine Subtype.ext (funext fun a => funext fun j => ?_)
    rcases a with a | a
    · exact congrFun (congrFun hc.1 a) j
    · exact congrFun (congrFun hc.2 a) j
  have key : ∃! c : Centered η G d, ∀ z, Block.risk X l c ≤ Block.risk X l z := by
    rcases isEmpty_or_nonempty R with hR | hR
    · have z : ∀ c : Centered η G d, c = 0 := fun c => small c (h _ _ (centered_flat c).1 (centered_flat c).2 fun r i hi => (hR.false ⟨r, i, hi⟩).elim)
      exact ⟨0, fun c => by rw [z c], fun c _ => z c⟩
    · refine Block.unique X l fun c hc => ?_
      by_contra hn
      push Not at hn
      refine hc (small c (h _ _ (centered_flat c).1 (centered_flat c).2 fun r i hi i' => ?_))
      have := hn (⟨r, i, hi⟩, i')
      have e : l ⟨r, i, hi⟩ = i := hf (by rw [fl]; exact hi.symm)
      change predictor x _ _ r i' - predictor x _ _ r (l ⟨r, i, hi⟩) ≤ 0 at this
      rw [e] at this
      linarith
  -- between the space and pairs of matrices
  let mk : ∀ (Q : Matrix (Fin d) G ℝ) (L : Matrix η G ℝ), Flat Q → Flat L → Centered η G d := fun Q L h1 h2 => ⟨Sum.elim Q L, fun a => by
    rcases a with a | a
    · exact h1.sum a
    · exact h2.sum a⟩
  obtain ⟨c, c1, c2⟩ := key
  refine ⟨(upper c.1, lower c.1), ⟨centered_flat c, fun Q L => ?_⟩, ?_⟩
  · have := c1 (mk (Q * cent G) (L * cent G) (flat_cent _) (flat_cent _))
    rw [ls, ls] at this
    exact this.trans_eq (groupLoss_cent f x Q L)
  · rintro ⟨Q, L⟩ ⟨⟨h1, h2⟩, h3⟩
    have := c2 (mk Q L h1 h2) fun z => by rw [ls, ls]; exact h3 _ _
    rw [← this]; rfl

/-- The labels of one group. -/
abbrev Mem (π : Setoid κ) (g : Block π) : Type := {j : κ // cls π j = g}

instance (π : Setoid κ) (g : Block π) : Nonempty (Mem π g) := by
  obtain ⟨j, hj⟩ := cls_onto g
  exact ⟨⟨j, hj⟩⟩

/-- The inclusion of a group. -/
def into (π : Setoid κ) (g : Block π) : Mem π g → κ := Subtype.val

/-- The columns of one group. -/
def cols (π : Setoid κ) (g : Block π) {ι : Type} (M : Matrix ι κ ℝ) : Matrix ι (Mem π g) ℝ := M.submatrix id (into π g)

/-- Coefficients for all labels from coefficients for each group. -/
def collect {π : Setoid κ} {ι : Type} (E : ∀ g : Block π, Matrix ι (Mem π g) ℝ) : Matrix ι κ ℝ := Matrix.of fun a j => E (cls π j) a ⟨j, rfl⟩

theorem cols_collect {π : Setoid κ} {ι : Type} (E : ∀ g : Block π, Matrix ι (Mem π g) ℝ) (g : Block π) : cols π g (collect E) = E g := by
  ext a ⟨j, h⟩
  subst h
  rfl

theorem range_into (π : Setoid κ) (g : Block π) (j : κ) : j ∈ range (into π g) ↔ cls π j = g := by
  constructor
  · rintro ⟨i, rfl⟩; exact i.2
  · exact fun h => ⟨⟨j, h⟩, rfl⟩

/-- The loss of a group with one label vanishes. -/
theorem groupLoss_single {f : G → κ} (h : Subsingleton G) (x : Sample η κ n d) (Q : Matrix (Fin d) G ℝ) (L : Matrix η G ℝ) : groupLoss f x Q L = 0 := by
  unfold groupLoss
  refine Finset.sum_eq_zero fun r _ => ?_
  have : ∀ i : G, i = Function.invFun f (x.1 r).2 := fun i => Subsingleton.elim _ _
  unfold loss MNL.normal
  rw [Fintype.sum_eq_single (Function.invFun f (x.1 r).2) fun i hi => absurd (this i) hi, sub_self, Real.exp_zero, Real.log_one]

/-- The rows and groups in the form used by the finite computations. -/
def table (π : Setoid κ) (x : Sample η κ n d) : Groups (Fin n) κ := by
  classical
  exact ⟨fun r => (x.1 r).2, fun r => Finset.univ.filter fun j => π j (x.1 r).2, fun r => Finset.mem_filter.2 ⟨Finset.mem_univ _, π.refl _⟩, {y | ∃ Q L, y = scores x Q L}⟩

theorem table_mem {π : Setoid κ} {x : Sample η κ n d} {r : Fin n} {j : κ} : j ∈ (table π x).s r ↔ π j (x.1 r).2 := by simp [table]

/-- The within-group part of the loss is the sum of the losses of the groups. -/
theorem table_part (π : Setoid κ) (x : Sample η κ n d) (Q : Matrix (Fin d) κ ℝ) (L : Matrix η κ ℝ) :
    (table π x).part (scores x Q L) = ∑ g, groupLoss (into π g) x (cols π g Q) (cols π g L) := by
  classical
  unfold Groups.part
  rw [← Finset.sum_fiberwise Finset.univ fun r => cls π (x.1 r).2]
  refine Finset.sum_congr rfl fun g _ => ?_
  unfold groupLoss
  refine Finset.sum_congr (Finset.filter_congr fun r _ => (range_into π g _).symm) fun r hr => ?_
  have hr : cls π (x.1 r).2 = g := (range_into π g _).1 (Finset.mem_filter.1 hr).2
  have e : Function.invFun (into π g) (x.1 r).2 = ⟨(x.1 r).2, hr⟩ := by
    have : (x.1 r).2 = into π g ⟨(x.1 r).2, hr⟩ := rfl
    conv_lhs => rw [this]
    exact Function.leftInverse_invFun (f := into π g) Subtype.val_injective _
  rw [e]
  unfold loss MNL.normal
  congr 1
  refine (Finset.sum_subtype ((table π x).s r) (fun j => ?_) fun j => Real.exp (scores x Q L r j - scores x Q L r (x.1 r).2)).trans rfl
  rw [table_mem, ← hr]
  exact cls_eq.symm

theorem table_full (π : Setoid κ) (x : Sample η κ n d) (Q : Matrix (Fin d) κ ℝ) (L : Matrix η κ ℝ) : (table π x).full (scores x Q L) = fullLoss x Q L := rfl

/-- **The infimum of the full loss.** With a separator that is strict between the groups, it is the sum of the group
minima, and it is attained exactly when there is one group. -/
theorem full_infimum {π : Setoid κ} {x : Sample η κ n d} (hn : 0 < n) {c : ∀ g : Block π, Matrix (Fin d) (Mem π g) ℝ × Matrix η (Mem π g) ℝ} (hc : ∀ g, Estimate (into π g) x (c g))
    {Q : Matrix (Fin d) κ ℝ} {L : Matrix η κ ℝ} (tie : ∀ r j, π j (x.1 r).2 → scores x Q L r j = scores x Q L r (x.1 r).2) (beat : ∀ r j, ¬π j (x.1 r).2 → scores x Q L r j < scores x Q L r (x.1 r).2) :
    IsGLB (range fun q : Matrix (Fin d) κ ℝ × Matrix η κ ℝ => fullLoss x q.1 q.2) (∑ g, groupLoss (into π g) x (c g).1 (c g).2) ∧
      ((∃ Q L, fullLoss x Q L = ∑ g, groupLoss (into π g) x (c g).1 (c g).2) ↔ ∀ i j, π i j) := by
  classical
  obtain ⟨Q₀, hQ₀⟩ : ∃ Q₀ : Matrix (Fin d) κ ℝ, Q₀ = collect fun g => (c g).1 := ⟨_, rfl⟩
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : Matrix η κ ℝ, L₀ = collect fun g => (c g).2 := ⟨_, rfl⟩
  have val : (table π x).part (scores x Q₀ L₀) = ∑ g, groupLoss (into π g) x (c g).1 (c g).2 := by
    rw [table_part, hQ₀, hL₀]
    exact Finset.sum_congr rfl fun g _ => by rw [cols_collect, cols_collect]
  have w : (table π x).Witness (scores x Q₀ L₀) (scores x Q L) := by
    refine ⟨?_, fun t => ⟨Q₀ + t • Q, L₀ + t • L, ?_⟩, fun r j hj => tie r j (table_mem.1 hj), fun r j hj => beat r j fun h => hj (table_mem.2 h)⟩
    · rintro _ ⟨Q', L', rfl⟩
      rw [val, table_part]
      exact Finset.sum_le_sum fun g _ => (hc g).2 _ _
    · change _ = predictor x (Q₀ + t • Q) (L₀ + t • L)
      rw [predictor_add, predictor_smul]; rfl
  have im : (table π x).full '' (table π x).feasible = range fun q : Matrix (Fin d) κ ℝ × Matrix η κ ℝ => fullLoss x q.1 q.2 := by
    ext a
    constructor
    · rintro ⟨_, ⟨Q', L', rfl⟩, rfl⟩; exact ⟨(Q', L'), rfl⟩
    · rintro ⟨⟨Q', L'⟩, rfl⟩; exact ⟨_, ⟨Q', L', rfl⟩, rfl⟩
  have glb := Groups.exact_inf w
  rw [im, val] at glb
  refine ⟨glb, fun ⟨Q', L', e⟩ => ?_, fun h => ⟨Q₀, L₀, ?_⟩⟩
  · by_contra hcon
    have split : ∃ r, (table π x).s r ≠ Finset.univ := by
      by_contra hs
      push Not at hs
      have a : ∀ j, π j (x.1 ⟨0, hn⟩).2 := fun j => table_mem.1 (by rw [hs]; exact Finset.mem_univ j)
      exact hcon fun i j => π.trans (a i) (π.symm (a j))
    have := ((Groups.unattained w split).2 _ ⟨Q', L', rfl⟩).1
    rw [val, table_full, e] at this
    exact lt_irrefl _ this
  · rw [← val, ← table_full π]
    unfold Groups.full Groups.part
    refine Finset.sum_congr rfl fun r _ => ?_
    have : (table π x).s r = Finset.univ := Finset.eq_univ_iff_forall.2 fun j => table_mem.2 (h _ _)
    rw [this]; rfl

end MNL
