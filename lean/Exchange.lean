import Near

/-! **Symmetric classes.** The charged marks are the coordinates of one vector `T` with sum zero over the
classes, and the joint law of `T` and the label does not change when the classes are permuted. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {η κ : Type} [Fintype η] [DecidableEq η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]

/-- **The setting of Corollary 10.** The row is `b = (x, l)`. The vector `T = B x` has sum zero over the classes, and the
charged entries of `x` are its coordinates in the orthonormal basis given by the columns of `B`. A free entry `o` of `x`
is an intercept, and its column of `B` is zero. With no charged marks `B = 0`. -/
structure Exchangeable (ρ : Measure (Row η κ)) (o : Option η) (B : Matrix κ η ℝ) : Prop where
  two : MemLp (fun b : Row η κ => b.1) 2 ρ
  free : ∀ i, o = some i → ∀ᵐ b ∂ρ, b.1 i = 1
  frame : Bᵀ * B = Matrix.diagonal fun i => if o = some i then 0 else 1
  span : B * Bᵀ = cent κ ∨ B = 0
  /-- The joint law of `T` and `l` is invariant under simultaneous permutations of the classes. -/
  perm : ∀ σ : Equiv.Perm κ, ρ.map (fun b => ((B *ᵥ b.1) ∘ σ, σ.symm b.2)) = ρ.map (fun b => (B *ᵥ b.1, b.2))
  overlap : ∀ (j : κ) (S : Set (η → ℝ)), MeasurableSet S → ρ {b | b.1 ∈ S ∧ b.2 = j} = 0 → ρ {b | b.1 ∈ S} = 0
  /-- `T` is not almost surely zero. This follows from full support. -/
  moves : B ≠ 0 → ¬∀ᵐ b ∂ρ, B *ᵥ b.1 = 0

theorem reads_comp (σ : Equiv.Perm κ) (y : κ → ℝ) : reads σ *ᵥ y = y ∘ σ := funext fun i => reads_apply σ y i

theorem reads_entry (σ : Equiv.Perm κ) (M : Matrix κ κ ℝ) (i j : κ) : (reads σ * M * (reads σ)ᵀ) i j = M (σ i) (σ j) := by
  simp [reads, Matrix.mul_apply]

theorem reads_mul {ι : Type} (σ : Equiv.Perm κ) (M : Matrix κ ι ℝ) (i : κ) (j : ι) : (reads σ * M) i j = M (σ i) j := by
  simp [reads, Matrix.mul_apply]

theorem mul_reads {ι : Type} (σ : Equiv.Perm κ) (M : Matrix ι κ ℝ) (i : ι) (j : κ) : (M * (reads σ)ᵀ) i j = M i (σ j) := by
  simp [reads, Matrix.mul_apply]

theorem reads_gram (σ : Equiv.Perm κ) : (reads σ)ᵀ * reads σ = (1 : Matrix κ κ ℝ) := by
  have h : reads σ * (reads σ)ᵀ = (1 : Matrix κ κ ℝ) := by
    ext i j
    rw [mul_reads, Matrix.one_apply]
    simp [reads, σ.injective.eq_iff]
  exact mul_eq_one_comm.1 h

theorem reads_cent (σ : Equiv.Perm κ) : cent κ * reads σ = reads σ * cent κ := by
  have h : reads σ * cent κ * (reads σ)ᵀ = cent κ := by
    ext i j
    rw [reads_entry]
    unfold cent
    simp [Matrix.one_apply, σ.injective.eq_iff]
  calc cent κ * reads σ = reads σ * cent κ * (reads σ)ᵀ * reads σ := by rw [h]
    _ = reads σ * cent κ := by rw [Matrix.mul_assoc, reads_gram, Matrix.mul_one]

/-- Some permutation moves two labels to two given labels. -/
theorem pair_move {a b i j : κ} (hab : a ≠ b) (hij : i ≠ j) : ∃ σ : Equiv.Perm κ, σ a = i ∧ σ b = j := by
  have h1 : Equiv.swap a i b ≠ i := fun hc => hab (by
    have : Equiv.swap a i b = Equiv.swap a i a := by rw [hc, Equiv.swap_apply_left]
    exact ((Equiv.swap a i).injective this).symm)
  refine ⟨(Equiv.swap a i).trans (Equiv.swap (Equiv.swap a i b) j), ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1.symm hij]
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

/-- **An invariant matrix with row sums zero is a multiple of the centering matrix.** -/
theorem scalar_of {M : Matrix κ κ ℝ} (h : ∀ (σ : Equiv.Perm κ) i j, M (σ i) (σ j) = M i j) (f : Flat M) : ∃ c : ℝ, M = c • cent κ := by
  rcases isEmpty_or_nonempty κ with _ | ⟨⟨a⟩⟩
  · exact ⟨0, by ext i; exact isEmptyElim i⟩
  have n0 : (Fintype.card κ : ℝ) ≠ 0 := by have : Nonempty κ := ⟨a⟩; exact_mod_cast Fintype.card_ne_zero
  have dg : ∀ i, M i i = M a a := fun i => by
    have := h (Equiv.swap i a) i i
    rw [Equiv.swap_apply_left] at this
    exact this.symm
  by_cases hs : ∃ b, b ≠ a
  · obtain ⟨b, hb⟩ := hs
    have od : ∀ i j, i ≠ j → M i j = M a b := fun i j hij => by
      obtain ⟨σ, h1, h2⟩ := pair_move hb.symm hij
      rw [← h1, ← h2]; exact h σ a b
    have s := f.sum a
    have s2 : ∑ j, M a j = (M a a - M a b) + Fintype.card κ * M a b := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Finset.sum_congr rfl fun j hj => od a j (Finset.ne_of_mem_erase hj).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (Fintype.card_pos_iff.2 ⟨a⟩)]
      push_cast; ring
    rw [s2] at s
    refine ⟨M a a - M a b, ?_⟩
    have key : M a b = -((M a a - M a b) * (Fintype.card κ : ℝ)⁻¹) := by field_simp; linarith
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul]
    unfold cent
    by_cases hij : i = j
    · subst hij
      rw [dg, Matrix.sub_apply, Matrix.one_apply_eq, of_apply]
      linarith
    · rw [od i j hij, Matrix.sub_apply, Matrix.one_apply_ne hij, of_apply]
      linarith
  · push Not at hs
    refine ⟨0, ?_⟩
    ext i j
    have s := f.sum i
    have : (Finset.univ : Finset κ) = {j} := by ext x; simp [hs x, hs j]
    rw [this, Finset.sum_singleton] at s
    rw [s, zero_smul, Matrix.zero_apply]

section frame
variable {o : Option η} {B : Matrix κ η ℝ}

/-- The columns of the frame have sum zero. -/
theorem frame_flat (h : B * Bᵀ = cent κ ∨ B = 0) : Flat Bᵀ := by
  rcases h with h | h
  · rcases isEmpty_or_nonempty κ with e | e
    · unfold Flat; ext i; simp [mulVec, dotProduct]
    refine dotProduct_self_eq_zero.1 ?_
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, h, show cent κ *ᵥ 1 = 0 from cent_flat, zero_dotProduct]
  · rw [h]; unfold Flat; simp

theorem frame_cent (h : B * Bᵀ = cent κ ∨ B = 0) : cent κ * B = B := by
  ext i j
  have s := (frame_flat h).sum j
  have : (cent κ * B) i j = (cent κ *ᵥ fun k => B k j) i := rfl
  rw [this, cent_fix (by simpa using s)]

theorem frame_three (h : B * Bᵀ = cent κ ∨ B = 0) : B * Bᵀ * B = B := by
  rcases id h with h' | h'
  · rw [h', frame_cent h]
  · rw [h', Matrix.mul_zero]

theorem frame_reads (h : B * Bᵀ = cent κ ∨ B = 0) (σ : Equiv.Perm κ) : B * Bᵀ * (reads σ * B) = reads σ * B := by
  rcases id h with h' | h'
  · rw [h', ← Matrix.mul_assoc, reads_cent, Matrix.mul_assoc, frame_cent h]
  · rw [h', Matrix.mul_zero, Matrix.mul_zero]

/-- The action of a permutation of the classes on the marks. -/
def whirl (B : Matrix κ η ℝ) (σ : Equiv.Perm κ) : Matrix η η ℝ := Bᵀ * (reads σ * B) + (1 - Bᵀ * B)

theorem frame_whirl (h : B * Bᵀ = cent κ ∨ B = 0) (σ : Equiv.Perm κ) : B * whirl B σ = reads σ * B := by
  unfold whirl
  rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc B Bᵀ B, ← Matrix.mul_assoc B Bᵀ (reads σ * B), frame_three h, sub_self, add_zero, frame_reads h]

theorem whirl_gram (h : B * Bᵀ = cent κ ∨ B = 0) (σ : Equiv.Perm κ) : (whirl B σ)ᵀ * whirl B σ = 1 := by
  have e0 : (whirl B σ)ᵀ = (reads σ * B)ᵀ * B + (1 - Bᵀ * B) := by
    unfold whirl
    rw [transpose_add, transpose_mul Bᵀ, transpose_transpose, transpose_sub, transpose_one, transpose_mul Bᵀ B, transpose_transpose]
  have e1 : (1 - Bᵀ * B) * whirl B σ = 1 - Bᵀ * B := by
    have t : (1 - Bᵀ * B) * Bᵀ = 0 := by
      have := congrArg transpose (frame_three h)
      rw [transpose_mul, transpose_mul, transpose_transpose] at this
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, this, sub_self]
    unfold whirl
    rw [Matrix.mul_add, ← Matrix.mul_assoc, t, Matrix.zero_mul, zero_add, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, t, Matrix.zero_mul, sub_zero]
  rw [e0, Matrix.add_mul, e1, Matrix.mul_assoc, frame_whirl h, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (reads σ) B, reads_gram, Matrix.one_mul,
    add_sub_cancel]

/-- The charged rows. -/
theorem paid_frame (h : Bᵀ * B = Matrix.diagonal fun i => if o = some i then 0 else 1) (L : Matrix η κ ℝ) : paid o L = Bᵀ * B * L := by
  rw [h]
  ext i j
  rw [Matrix.diagonal_mul]
  unfold paid
  by_cases hi : o = some i <;> simp [hi]

theorem sqn_dot {ι τ : Type} [Fintype ι] [Fintype τ] (M : Matrix ι τ ℝ) : sqn M = (Mᵀ * M).trace := sqn_trace M

theorem pen_frame (h : Bᵀ * B = Matrix.diagonal fun i => if o = some i then 0 else 1) (h' : B * Bᵀ = cent κ ∨ B = 0) (L : Matrix η κ ℝ) : pen o L = sqn (B * L) := by
  unfold pen
  rw [paid_frame h, sqn_dot, sqn_dot, transpose_mul, transpose_mul, transpose_transpose, transpose_mul]
  congr 1
  calc Lᵀ * (Bᵀ * B) * (Bᵀ * B * L) = Lᵀ * Bᵀ * (B * Bᵀ * B) * L := by simp only [Matrix.mul_assoc]
    _ = Lᵀ * Bᵀ * (B * L) := by rw [frame_three h']; simp only [Matrix.mul_assoc]

theorem pen_whirl (h : Bᵀ * B = Matrix.diagonal fun i => if o = some i then 0 else 1) (h' : B * Bᵀ = cent κ ∨ B = 0) (σ : Equiv.Perm κ) (L : Matrix η κ ℝ) :
    pen o (whirl B σ * L * (reads σ)ᵀ) = pen o L := by
  rw [pen_frame h h', pen_frame h h', ← Matrix.mul_assoc, ← Matrix.mul_assoc, frame_whirl h']
  unfold sqn
  simp only [mul_reads]
  have e : ∀ i j, (reads σ * B * L) i j = (B * L) (σ i) j := fun i j => by rw [Matrix.mul_assoc, reads_mul]
  simp only [e]
  rw [← Equiv.sum_comp σ fun i => ∑ j, (B * L) i j ^ 2]
  exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ fun j => (B * L) (σ i) j ^ 2

end frame

end MNL
