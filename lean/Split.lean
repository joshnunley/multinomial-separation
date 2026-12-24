import Cost

/-! **Splitting off columns.** A Gaussian matrix is two independent blocks of columns. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology Access Access.Hull Access.Exposure
open scoped Topology ENNReal MatrixOrder

set_option linter.unusedSectionVars false
noncomputable section
namespace MNL

/-- Two blocks of columns side by side. -/
def beside {m : Type} {a b : ℕ} (z : Matrix m (Fin a) ℝ × Matrix m (Fin b) ℝ) : Matrix m (Fin (a + b)) ℝ := Matrix.of fun i => Fin.append (z.1 i) (z.2 i)

/-- Two blocks of rows on top of each other. -/
def above {s : Type} {a b : ℕ} (P : Matrix (Fin a) s ℝ) (Q : Matrix (Fin b) s ℝ) : Matrix (Fin (a + b)) s ℝ :=
  Matrix.of fun i j => Fin.append (fun i => P i j) (fun i => Q i j) i

theorem beside_mul {m s : Type} {a b : ℕ} (z : Matrix m (Fin a) ℝ × Matrix m (Fin b) ℝ) (P : Matrix (Fin a) s ℝ) (Q : Matrix (Fin b) s ℝ) :
    beside z * above P Q = z.1 * P + z.2 * Q := by
  ext i j
  simp [beside, above, Matrix.mul_apply, Fin.sum_univ_add]

theorem sqn_above {s : Type} [Fintype s] {a b : ℕ} (P : Matrix (Fin a) s ℝ) (Q : Matrix (Fin b) s ℝ) : sqn (above P Q) = sqn P + sqn Q := by
  simp [above, sqn, Fin.sum_univ_add]

theorem gv_append (a b : ℕ) : MeasurePreserving (fun z : (Fin a → ℝ) × (Fin b → ℝ) => Fin.append z.1 z.2) ((gv (Fin a)).prod (gv (Fin b))) (gv (Fin (a + b))) := by
  have h1 := (measurePreserving_sumPiEquivProdPi (X := fun _ : Fin a ⊕ Fin b => ℝ) fun _ => gaussianReal 0 1).symm
  have h2 := measurePreserving_piCongrLeft (α := fun _ : Fin (a + b) => ℝ) (fun _ => gaussianReal 0 1) finSumFinEquiv
  have h3 := h2.comp h1
  refine (Eq.mp ?_ h3 : _)
  congr 1
  funext z
  ext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (a + b) => ℝ) (e := finSumFinEquiv) (x := (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin a ⊕ Fin b => ℝ).symm z) (i := Sum.inl i)
    rw [Fin.append_left]
    exact this
  · have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (a + b) => ℝ) (e := finSumFinEquiv) (x := (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin a ⊕ Fin b => ℝ).symm z) (i := Sum.inr i)
    rw [Fin.append_right]
    exact this

theorem beside_law (n a b : ℕ) : MeasurePreserving (beside (m := Fin n)) ((gmat (Fin n) (Fin a)).prod (gmat (Fin n) (Fin b))) (gmat (Fin n) (Fin (a + b))) := by
  have h1 := (measurePreserving_arrowProdEquivProdArrow (Fin a → ℝ) (Fin b → ℝ) (Fin n) (fun _ => gv (Fin a)) (fun _ => gv (Fin b))).symm
  have h2 := measurePreserving_pi (fun _ : Fin n => (gv (Fin a)).prod (gv (Fin b))) (fun _ : Fin n => gv (Fin (a + b))) fun _ => gv_append a b
  exact h2.comp h1

variable {η κ : Type} [Fintype η] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ] {ρ : Measure (Row η κ)} [IsProbabilityMeasure ρ]

/-- The data with the last columns reserved. -/
theorem data_split (n a b : ℕ) : MeasurePreserving
    (fun z : (Rows η κ n × Matrix (Fin n) (Fin a) ℝ) × Matrix (Fin n) (Fin b) ℝ => (z.1.1, beside (z.1.2, z.2)))
    ((data ρ n a).prod (gmat (Fin n) (Fin b))) (data ρ n (a + b)) := by
  have h1 := measurePreserving_prodAssoc (Measure.pi fun _ : Fin n => ρ) (gmat (Fin n) (Fin a)) (gmat (Fin n) (Fin b))
  have h2 := (MeasurePreserving.id (Measure.pi fun _ : Fin n => ρ)).prod (beside_law n a b)
  exact h2.comp h1

/-- Taking the reserved columns off again. -/
def apart {n a b : ℕ} (x : Rows η κ n × Matrix (Fin n) (Fin (a + b)) ℝ) : (Rows η κ n × Matrix (Fin n) (Fin a) ℝ) × Matrix (Fin n) (Fin b) ℝ :=
  ((x.1, Matrix.of fun i j => x.2 i (Fin.castAdd b j)), Matrix.of fun i j => x.2 i (Fin.natAdd a j))

theorem apart_meas (n a b : ℕ) : Measurable (apart (η := η) (κ := κ) (n := n) (a := a) (b := b)) := by
  have h : ∀ i j, Measurable fun x : Rows η κ n × Matrix (Fin n) (Fin (a + b)) ℝ => x.2 i j := fun i j =>
    Measurable.comp (g := fun X : Matrix (Fin n) (Fin (a + b)) ℝ => X i j) ((measurable_pi_apply j).comp (measurable_pi_apply i)) measurable_snd
  refine (measurable_fst.prodMk ?_).prodMk ?_
  · exact measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => h i (Fin.castAdd b j)
  · exact measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => h i (Fin.natAdd a j)

/-- The split bounds the probability of any event. -/
theorem data_split_le (n a b : ℕ) (S : Set (Rows η κ n × Matrix (Fin n) (Fin (a + b)) ℝ)) :
    data ρ n (a + b) S ≤ ((data ρ n a).prod (gmat (Fin n) (Fin b))) {z | (z.1.1, beside (z.1.2, z.2)) ∈ S} := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (data ρ n a).prod (gmat (Fin n) (Fin b)) := ⟨_, rfl⟩
  have mp := data_split (ρ := ρ) n a b
  rw [← hμ] at mp ⊢
  let T := toMeasurable μ {z | (z.1.1, beside (z.1.2, z.2)) ∈ S}
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have e1 : ∀ x : Rows η κ n × Matrix (Fin n) (Fin (a + b)) ℝ, ((apart x).1.1, beside ((apart x).1.2, (apart x).2)) = x := fun x => by
    refine Prod.ext rfl ?_
    ext i j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [apart, beside]
  have e2 : ∀ z : (Rows η κ n × Matrix (Fin n) (Fin a) ℝ) × Matrix (Fin n) (Fin b) ℝ, apart (z.1.1, beside (z.1.2, z.2)) = z := fun z => by
    refine Prod.ext (Prod.ext rfl ?_) ?_ <;> ext i j <;> simp [apart, beside]
  have h1 : S ⊆ apart ⁻¹' T := fun x hx => subset_toMeasurable _ _ (by
    change ((apart x).1.1, beside ((apart x).1.2, (apart x).2)) ∈ S
    rwa [e1])
  refine (measure_mono h1).trans ?_
  rw [← mp.measure_preimage ((apart_meas n a b) hT).nullMeasurableSet]
  have h2 : (fun z : (Rows η κ n × Matrix (Fin n) (Fin a) ℝ) × Matrix (Fin n) (Fin b) ℝ => (z.1.1, beside (z.1.2, z.2))) ⁻¹' (apart ⁻¹' T) = T := by
    ext z
    change apart (z.1.1, beside (z.1.2, z.2)) ∈ T ↔ z ∈ T
    rw [e2]
  rw [h2]
  exact (measure_toMeasurable _).le

end MNL
