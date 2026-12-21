import Coercive
import Mathlib.Tactic.Ring
noncomputable section
namespace MNL.Block
open Real
variable {I : Type*} [Fintype I]

theorem midway (a b : ℝ) : 2*exp ((a+b)/2) ≤ exp a + exp b ∧
    (2*exp ((a+b)/2) = exp a + exp b → a=b) := by
  have eq : exp a + exp b - 2*exp ((a+b)/2) = (exp (a/2)-exp (b/2))^2 := by
    rw [add_div,exp_add,sub_sq,← Real.exp_nat_mul,← Real.exp_nat_mul]
    push_cast
    ring_nf
  refine ⟨by linarith [sq_nonneg (exp (a/2)-exp (b/2))], fun h => ?_⟩
  have e : exp (a/2)-exp (b/2) = 0 := sq_eq_zero_iff.mp (by linarith)
  linarith [exp_injective (sub_eq_zero.mp e)]

def rel (x : I → ℝ) (l i : I) := x i-x l-loss x l

theorem total (x : I → ℝ) (l : I) (a : ℝ) :
    (∑ i, exp (x i - x l - a)) = exp (loss x l - a) := by
  simp only [sub_eq_add_neg,exp_add,← Finset.sum_mul]
  rw [loss,exp_log (normal_pos _ _ (Finset.mem_univ _))]
  simp only [normal,sub_eq_add_neg,exp_add,Finset.sum_mul]

theorem normalized (x : I → ℝ) (l : I) : (∑ i, exp (rel x l i)) = 1 := by
  unfold rel
  rw [total,sub_self,exp_zero]

theorem mid (x y z : I → ℝ) (l : I)
    (hz : ∀ i, z i = (x i+y i)/2) :
    2*loss z l ≤ loss x l+loss y l ∧
    (2*loss z l = loss x l+loss y l → ∀ i, x i-x l=y i-y l) := by
  let a := (loss x l+loss y l)/2
  let f := fun i => 2*exp (z i-z l-a)
  let g := fun i => exp (rel x l i)+exp (rel y l i)
  have e (i : I) : z i-z l-a=(rel x l i+rel y l i)/2 := by
    rw [hz,hz]; unfold rel a; ring
  have le : ∀ i ∈ Finset.univ, f i ≤ g i := by
    intro i _
    unfold f g
    rw [e]
    exact (midway _ _).1
  have sf : ∑ i, f i = 2*exp (loss z l-a) := by rw [← total,Finset.mul_sum]
  have sg : ∑ i, g i = 2 := by unfold g; rw [Finset.sum_add_distrib,normalized,normalized];norm_num
  constructor
  · have h := Finset.sum_le_sum le
    rw [sf,sg] at h
    have h' : loss z l-a ≤ 0 := exp_le_one_iff.mp (by linarith)
    unfold a at h'
    linarith
  intro h
  have ha : loss z l-a = 0 := by unfold a;linarith
  have same := (Finset.sum_eq_sum_iff_of_le le).mp (by rw [sf,sg,ha,exp_zero,mul_one])
  have er (i : I) : rel x l i = rel y l i := by
    have hi := same _ (Finset.mem_univ i)
    unfold f g at hi
    rw [e] at hi
    exact (midway _ _).2 hi
  intro i
  have hl := er l
  have hi := er i
  unfold rel at *
  linarith

end MNL.Block
#print axioms MNL.Block.midway
#print axioms MNL.Block.total
#print axioms MNL.Block.normalized
#print axioms MNL.Block.mid
