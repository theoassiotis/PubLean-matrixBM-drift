module

public import MatrixBMDrift.ConditionedPermutation
public import MatrixBMDrift.TwoLevel
import MatrixBMDrift.ConditionedSpectral
import MatrixBMDrift.ConditionedLimit

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators NNReal

namespace MatrixBMDrift

/-- A common scalar Doob tilt rescales the matrix of transition densities
by one factor at each endpoint coordinate. -/
theorem det_tiltedScalarDensity {n : ℕ} (D : DiffusionFamily) (θ : ℝ)
    (t : Time) (x y : Row n) :
    (Matrix.of fun i j => tiltedScalarDensity D θ t (x i) (y j)).det =
      (Real.exp (-θ * (t : ℝ)) ^ n *
        ((∏ i, D.eigenfunction θ (y i)) / (∏ i, D.eigenfunction θ (x i)))) *
      (Matrix.of fun i j => D.p t (x i) (y j)).det := by
  let c := Real.exp (-θ * (t : ℝ))
  let X := ∏ i, D.eigenfunction θ (x i)
  let Y := ∏ i, D.eigenfunction θ (y i)
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => D.p t (x i) (y j)
  have hentry : (Matrix.of fun i j => tiltedScalarDensity D θ t (x i) (y j)) =
      (Matrix.of fun i j => (c / D.eigenfunction θ (x i)) *
        (D.eigenfunction θ (y j) * P i j)) := by
    ext i j
    simp only [Matrix.of_apply, tiltedScalarDensity, div_eq_mul_inv, P, c]
    ring
  let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    D.eigenfunction θ (y j) * P i j
  have hR : R.det = Y * P.det :=
    Matrix.det_mul_row (fun j => D.eigenfunction θ (y j)) P
  rw [hentry]
  change (Matrix.of fun i j => (c / D.eigenfunction θ (x i)) * R i j).det = _
  rw [Matrix.det_mul_column, hR, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  change (c ^ n / X) * (Y * P.det) = _
  ring

/-- The two primal densities in Lemma 4.11 agree pointwise. The determinant
of the single-particle tilted kernel has one factor from each endpoint row,
which cancels the factors of the relative eigenfunction. -/
theorem relative_doob_density_eq_generalConditionedDensity {n : ℕ}
    (D : DiffusionFamily) (rate : Row n) (θ : ℝ) (t : Time) (x y : Row n)
    (hx : ∀ i, D.eigenfunction θ (x i) ≠ 0) (hy : ∀ i, D.eigenfunction θ (y i) ≠ 0) :
    Real.exp (-(∑ i, (rate i - θ)) * (t : ℝ)) *
        (relativeDeterminantH D.eigenfunction rate θ y /
          relativeDeterminantH D.eigenfunction rate θ x) *
        (Matrix.of fun i j => tiltedScalarDensity D θ t (x i) (y j)).det =
      generalConditionedDensity D.eigenfunction D.p rate t x y := by
  let c := Real.exp (-θ * (t : ℝ))
  let X := ∏ i, D.eigenfunction θ (x i)
  let Y := ∏ i, D.eigenfunction θ (y i)
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => D.p t (x i) (y j)
  have hX : X ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)
  have hY : Y ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hy i)
  have hdet : (Matrix.of fun i j => tiltedScalarDensity D θ t (x i) (y j)).det =
      (c ^ n * (Y / X)) * P.det := det_tiltedScalarDensity D θ t x y
  have hexp : Real.exp (-(∑ i, (rate i - θ)) * (t : ℝ)) * c ^ n =
      Real.exp (-(∑ i, rate i) * (t : ℝ)) := by
    dsimp only [c]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hdet, generalConditionedDensity]
  change Real.exp (-(∑ i, (rate i - θ)) * (t : ℝ)) *
    ((determinantH D.eigenfunction rate y / Y) / (determinantH D.eigenfunction rate x / X)) *
      ((c ^ n * (Y / X)) * P.det) =
    Real.exp (-(∑ i, rate i) * (t : ℝ)) *
      (determinantH D.eigenfunction rate y / determinantH D.eigenfunction rate x) * P.det
  rw [← hexp]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp [hX, hY]

/-- The primal relative determinant has the eigenintegral used for the two
Section 4 killed-semigroup transforms, calculated from ordered Andréief. -/
theorem relativeDeterminantH_ordered_spectral_integral {n : ℕ}
    (D : DiffusionFamily) (rate : Row n) (θ : ℝ) (hθ : D.IsAdmissibleAt θ)
    (hrate : ∀ i, D.IsAdmissibleAt (rate i)) (x : Row n) (hx : ∀ i, x i ∈ D.interval)
    {t : Time} (ht : 0 < t) :
    let f := fun y : Row n => (Matrix.of fun i j => tiltedScalarDensity D θ t (x i) (y j)).det *
      relativeDeterminantH D.eigenfunction rate θ y
    IntegrableOn f (orderedIn D.interval n) ∧
      (∫ y in orderedIn D.interval n, f y) =
        Real.exp ((∑ i, (rate i - θ)) * (t : ℝ)) *
          relativeDeterminantH D.eigenfunction rate θ x := by
  let C := orderedIn D.interval n
  let X := ∏ i, D.eigenfunction θ (x i)
  let e := Real.exp (-θ * (t : ℝ)) ^ n
  let F := fun y : Row n => (Matrix.of fun i j => D.p t (x i) (y j)).det *
    determinantH D.eigenfunction rate y
  have hC := (isOpen_orderedIn (n := n) D.isOpen_interval).measurableSet
  have h_eq : (fun y : Row n => (Matrix.of fun i j =>
      tiltedScalarDensity D θ t (x i) (y j)).det *
        relativeDeterminantH D.eigenfunction rate θ y) =ᵐ[volume.restrict C]
      fun y => (e / X) * F y := by
    filter_upwards [ae_restrict_mem hC] with y hy
    have hY : (∏ i, D.eigenfunction θ (y i)) ≠ 0 :=
      (Finset.prod_pos fun i _ => hθ.2.2.1 _ (hy.1 i)).ne'
    rw [det_tiltedScalarDensity, relativeDeterminantH]
    dsimp [F, X, e]
    field_simp [hY]
  obtain ⟨hi, hval⟩ := ordered_spectral_integral_of_admissibleAt rate hrate x hx ht
  refine ⟨(hi.const_mul (e / X)).congr h_eq.symm, ?_⟩
  rw [integral_congr_ae h_eq, integral_const_mul, hval, relativeDeterminantH]
  have he : e * Real.exp ((∑ i, rate i) * (t : ℝ)) =
      Real.exp ((∑ i, (rate i - θ)) * (t : ℝ)) := by
    dsimp only [e]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [← he]
  unfold X
  ring

end MatrixBMDrift
