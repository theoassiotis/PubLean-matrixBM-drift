module

public import MatrixBMDrift.Conditioned
import MatrixBMDrift.MarkovHistory

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace MatrixBMDrift

/-- The scalar tilted transition density appearing in Proposition 3.1. -/
noncomputable def tiltedScalarDensity (D : DiffusionFamily) (r : ℝ)
    (t : Time) (x y : ℝ) : ℝ :=
  Real.exp (-r * (t : ℝ)) * (D.eigenfunction r y / D.eigenfunction r x) *
    D.p t x y

/-- The change of the starting-point factors under one determinant permutation. -/
noncomputable def startPermutationWeight {n : ℕ} (D : DiffusionFamily)
    (rate x : Row n) (σ : Equiv.Perm (Fin n)) : ℝ :=
  (∏ i, D.eigenfunction (rate i) (x (σ i))) /
    (∏ i, D.eigenfunction (rate i) (x i))

/-- The finite-time collision-killed density after the coordinatewise tilt,
as used in the proof of Proposition 3.1. -/
noncomputable def tiltedKilledDensity {n : ℕ} (D : DiffusionFamily)
    (rate : Row n) (t : Time) (x y : Row n) : ℝ :=
  Real.exp (-(∑ i, rate i) * (t : ℝ)) *
    (∏ i, D.eigenfunction (rate i) (y i) / D.eigenfunction (rate i) (x i)) *
    (Matrix.of fun i j => D.p t (x i) (y j)).det

/-- Each signed term of the killed determinant is a product of the permuted
scalar tilted densities, times a correction at the starting row. -/
theorem tiltedKilledDensity_eq_sum {n : ℕ} (D : DiffusionFamily)
    (rate : Row n) (t : Time) (x y : Row n)
    (hx : ∀ i j, D.eigenfunction (rate i) (x j) ≠ 0) :
    tiltedKilledDensity D rate t x y =
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
        startPermutationWeight D rate x σ *
        ∏ i, tiltedScalarDensity D (rate i) t (x (σ i)) (y i) := by
  have hExp : Real.exp (-(∑ i, rate i) * (t : ℝ)) =
      ∏ i, Real.exp (-rate i * (t : ℝ)) := by
    rw [← Real.exp_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
  simp only [tiltedKilledDensity, Matrix.det_apply', Matrix.of_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [hExp, startPermutationWeight, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  -- Combine the three products before cancelling the starting eigenfunctions.
  calc
    _ = (Equiv.Perm.sign σ : ℝ) *
        ∏ i, (Real.exp (-rate i * (t : ℝ)) *
          (D.eigenfunction (rate i) (y i) / D.eigenfunction (rate i) (x i))) *
            D.p t (x (σ i)) (y i) := by
          simp only [Finset.prod_mul_distrib]
          ring
    _ = _ := by
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      unfold tiltedScalarDensity
      field_simp [hx i i, hx i (σ i)]

/-- Summing the signed starting weights alone gives the eigenfunction
determinant divided by the diagonal product from (11). -/
theorem sum_startPermutationWeight {n : ℕ} (D : DiffusionFamily)
    (rate x : Row n) :
    (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
      startPermutationWeight D rate x σ) =
      determinantH D.eigenfunction rate x / ∏ i, D.eigenfunction (rate i) (x i) := by
  rw [determinantH, ← Matrix.det_transpose, Matrix.det_apply', Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  simp [startPermutationWeight, mul_div_assoc]

/-- Every scalar time marginal in the interior equals its conservative
tilted kernel, so the given interior density accounts for the entire mass. -/
theorem DiffusionFamily.IsAdmissibleAt.hasDensityOn_marginal
    {D : DiffusionFamily} {r x : ℝ} (h : D.IsAdmissibleAt r)
    (hx : x ∈ D.interval) {t : Time} (ht : 0 < t) :
    HasDensityOn ((D.paths r x).map (fun w => w.val t)) volume D.interval
      (tiltedScalarDensity D r t x) := by
  obtain ⟨hpath, hmark, _, hd⟩ := h.2.2.2 x hx
  have hmap := hmark.map_eq_kernel (hpath.mono fun _ h => h.1) t
  rw [hmap]
  exact hd t ht

theorem map_observe_independentLaw {n : ℕ} {D : DiffusionFamily} {rate x : Row n}
    (hrate : ∀ i, D.IsAdmissibleAt (rate i)) (hx : ∀ i, x i ∈ D.interval) (t : Time) :
    (independentLaw (fun i => D.paths (rate i)) x).map (observe t) =
      Measure.pi (fun i => (D.paths (rate i) (x i)).map (fun w => w.val t)) := by
  have hmark i := ((hrate i).2.2.2 (x i) (hx i)).2.1
  let (i : Fin n) : IsProbabilityMeasure (D.paths (rate i) (x i)) := (hmark i).1
  let (i : Fin n) : IsProbabilityMeasure ((D.paths (rate i) (x i)).map (fun w => w.val t)) :=
    (Measure.isProbabilityMeasure_map_iff ((hmark i).2.1 t).aemeasurable).2 inferInstance
  exact Measure.pi_map_pi (fun i => ((hmark i).2.1 t).aemeasurable)

end MatrixBMDrift
