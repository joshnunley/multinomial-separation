import Weak
import Whiten

/-! **Convergent second moments.** Under a weak limit, the continuous functions whose second moments
converge form a linear space. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {π : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}

theorem bounded_limit (g : Ultrafilter ℕ) {a : ℕ → ℝ} {C : ℝ} (h0 : ∀ n, 0 ≤ a n) (hC : ∀ n, a n ≤ C) : ∃ l, Tendsto a g (𝓝 l) := by
  obtain ⟨l, -, hl⟩ := (isCompact_Icc (a := (0:ℝ)) (b := C)).ultrafilter_le_nhds (g.map a)
    (le_principal_iff.2 (mem_map.2 (Eventually.of_forall fun n => ⟨h0 n, hC n⟩)))
  exact ⟨l, hl⟩

/-- A second moment bounded by numbers that tend to at most its limit value converges. -/
theorem squeeze_moment (h : Tendsto π atTop (𝓝 ν)) {f : X → ℝ} (hf : Continuous f) (h2 : ∀ n, MemLp f 2 (π n : Measure X))
    {c : ℕ → ℝ} {c₀ : ℝ} (hc : ∀ n, ∫ x, f x ^ 2 ∂(π n : Measure X) ≤ c n) (hl : Tendsto c atTop (𝓝 c₀))
    (h0 : c₀ ≤ ∫ x, f x ^ 2 ∂(ν : Measure X)) :
    Tendsto (fun n => ∫ x, f x ^ 2 ∂(π n : Measure X)) atTop (𝓝 (∫ x, f x ^ 2 ∂(ν : Measure X))) := by
  obtain ⟨C, hC⟩ := hl.bddAbove_range
  refine (tendsto_iff_ultrafilter _ _ _).2 fun g hg => ?_
  obtain ⟨l, h1⟩ := bounded_limit g (a := fun n => ∫ x, f x ^ 2 ∂(π n : Measure X)) (fun n => integral_nonneg fun _ => sq_nonneg _)
    fun n => (hc n).trans (hC ⟨n, rfl⟩)
  have u1 : l ≤ c₀ := le_of_tendsto_of_tendsto h1 (hl.mono_left hg) (Eventually.of_forall hc)
  have u2 := (moment_drop (h.mono_left hg) (hf.pow 2) (fun _ => sq_nonneg _) (fun n => (h2 n).integrable_sq)
    (Eventually.of_forall fun n => le_refl _) h1).2
  have e : l = ∫ x, f x ^ 2 ∂(ν : Measure X) := le_antisymm (u1.trans h0) u2
  rwa [← e]

/-- A continuous function whose second moment converges to that of the limit. -/
structure Good (π : ℕ → ProbabilityMeasure X) (ν : ProbabilityMeasure X) (f : X → ℝ) : Prop where
  cont : Continuous f
  pre : ∀ n, MemLp f 2 (π n : Measure X)
  post : MemLp f 2 (ν : Measure X)
  lim : Tendsto (fun n => ∫ x, f x ^ 2 ∂(π n : Measure X)) atTop (𝓝 (∫ x, f x ^ 2 ∂(ν : Measure X)))

theorem Good.smul {f : X → ℝ} (hf : Good π ν f) (c : ℝ) : Good π ν fun x => c * f x := by
  refine ⟨continuous_const.mul hf.cont, fun n => (hf.pre n).const_mul c, hf.post.const_mul c, ?_⟩
  simp only [mul_pow, integral_const_mul]
  exact hf.lim.const_mul _

theorem Good.zero : Good π ν fun _ => 0 :=
  ⟨continuous_const, fun _ => memLp_const _, memLp_const _, by simp⟩

theorem parallelogram {μ : Measure X} {f f' : X → ℝ} (h1 : MemLp f 2 μ) (h2 : MemLp f' 2 μ) :
    ∫ x, (f x + f' x) ^ 2 ∂μ = (2 * ∫ x, f x ^ 2 ∂μ + 2 * ∫ x, f' x ^ 2 ∂μ) - ∫ x, (f x - f' x) ^ 2 ∂μ := by
  have i1 : Integrable (fun x => f x ^ 2) μ := h1.integrable_sq
  have i2 : Integrable (fun x => f' x ^ 2) μ := h2.integrable_sq
  have i3 : Integrable (fun x => (f x - f' x) ^ 2) μ := (h1.sub h2).integrable_sq
  have i4 : Integrable (fun x => 2 * f x ^ 2 + 2 * f' x ^ 2) μ := (i1.const_mul 2).add (i2.const_mul 2)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul 2) (i2.const_mul 2), ← integral_sub i4 i3]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

theorem Good.add (h : Tendsto π atTop (𝓝 ν)) {f f' : X → ℝ} (hf : Good π ν f) (hf' : Good π ν f') : Good π ν fun x => f x + f' x := by
  refine ⟨hf.cont.add hf'.cont, fun n => (hf.pre n).add (hf'.pre n), hf.post.add hf'.post, ?_⟩
  have s := (hf.lim.const_mul 2).add (hf'.lim.const_mul 2)
  obtain ⟨C, hC⟩ := s.bddAbove_range
  have hC' : ∀ n, 2 * ∫ x, f x ^ 2 ∂(π n : Measure X) + 2 * ∫ x, f' x ^ 2 ∂(π n : Measure X) ≤ C := fun n => hC ⟨n, rfl⟩
  have p0 : ∀ n, ∫ x, (f x + f' x) ^ 2 ∂(π n : Measure X) = _ := fun n => parallelogram (hf.pre n) (hf'.pre n)
  have n1 : ∀ n, 0 ≤ ∫ x, (f x + f' x) ^ 2 ∂(π n : Measure X) := fun n => integral_nonneg fun _ => sq_nonneg _
  have n2 : ∀ n, 0 ≤ ∫ x, (f x - f' x) ^ 2 ∂(π n : Measure X) := fun n => integral_nonneg fun _ => sq_nonneg _
  refine (tendsto_iff_ultrafilter _ _ _).2 fun g hg => ?_
  obtain ⟨a, ha⟩ := bounded_limit g (C := C) n1 fun n => by linarith [p0 n, n2 n, hC' n]
  obtain ⟨b, hb⟩ := bounded_limit g (C := C) n2 fun n => by linarith [p0 n, n1 n, hC' n]
  have d1 := (moment_drop (h.mono_left hg) ((hf.cont.add hf'.cont).pow 2) (fun _ => sq_nonneg _)
    (fun n => ((hf.pre n).add (hf'.pre n)).integrable_sq) (Eventually.of_forall fun n => le_refl _) ha).2
  have d2 := (moment_drop (h.mono_left hg) ((hf.cont.sub hf'.cont).pow 2) (fun _ => sq_nonneg _)
    (fun n => ((hf.pre n).sub (hf'.pre n)).integrable_sq) (Eventually.of_forall fun n => le_refl _) hb).2
  have t := tendsto_nhds_unique (ha.congr p0) ((s.mono_left hg).sub hb)
  have q := parallelogram hf.post hf'.post
  have d1' : ∫ x, (f x + f' x) ^ 2 ∂(ν : Measure X) ≤ a := d1
  have d2' : ∫ x, (f x - f' x) ^ 2 ∂(ν : Measure X) ≤ b := d2
  have e : a = ∫ x, (f x + f' x) ^ 2 ∂(ν : Measure X) := by linarith
  rwa [← e]

theorem Good.sum (h : Tendsto π atTop (𝓝 ν)) {ι : Type*} (S : Finset ι) {f : ι → X → ℝ} (hf : ∀ i, Good π ν (f i)) :
    Good π ν fun x => ∑ i ∈ S, f i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Good.zero
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add h ih

/-- A small error does not change the limit of a second moment. -/
theorem moment_near {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {f f' : ∀ n, Ω n → ℝ}
    (h1 : ∀ n, MemLp (f n) 2 (P n)) (h2 : ∀ n, MemLp (f' n) 2 (P n)) {l : ℝ} (hl : Tendsto (fun n => ∫ ω, f n ω ^ 2 ∂(P n)) atTop (𝓝 l))
    (h0 : Tendsto (fun n => ∫ ω, (f' n ω - f n ω) ^ 2 ∂(P n)) atTop (𝓝 0)) : Tendsto (fun n => ∫ ω, f' n ω ^ 2 ∂(P n)) atTop (𝓝 l) := by
  have e : ∀ n, ∫ ω, f' n ω ^ 2 ∂(P n) = ∫ ω, f n ω ^ 2 ∂(P n) + 2 * ∫ ω, f n ω * (f' n ω - f n ω) ∂(P n) + ∫ ω, (f' n ω - f n ω) ^ 2 ∂(P n) := fun n => by
    have i1 : Integrable (fun ω => f n ω ^ 2) (P n) := (h1 n).integrable_sq
    have i2 : Integrable (fun ω => (f' n ω - f n ω) ^ 2) (P n) := ((h2 n).sub (h1 n)).integrable_sq
    have i3 : Integrable (fun ω => 2 * (f n ω * (f' n ω - f n ω))) (P n) := ((h1 n).integrable_mul ((h2 n).sub (h1 n))).const_mul 2
    have i4 : Integrable (fun ω => f n ω ^ 2 + 2 * (f n ω * (f' n ω - f n ω))) (P n) := i1.add i3
    rw [← integral_const_mul, ← integral_add i1 i3, ← integral_add i4 i2]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have c : Tendsto (fun n => ∫ ω, f n ω * (f' n ω - f n ω) ∂(P n)) atTop (𝓝 0) := by
    have s : Tendsto (fun n => √((∫ ω, f n ω ^ 2 ∂(P n)) * ∫ ω, (f' n ω - f n ω) ^ 2 ∂(P n))) atTop (𝓝 0) := by
      have := (hl.mul h0).sqrt
      simpa using this
    refine squeeze_zero_norm (fun n => ?_) s
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (int_mul_sq_le (h1 n) ((h2 n).sub (h1 n)))
  have := (hl.add (c.const_mul 2)).add h0
  simp only [mul_zero, add_zero] at this
  exact this.congr fun n => (e n).symm

end MNL
