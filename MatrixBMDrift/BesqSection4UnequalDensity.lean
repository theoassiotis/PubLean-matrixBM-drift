module

public import MatrixBMDrift.BesqSection4Unequal

/-! Exact upper transition-density readout of the actual unequal Doob
semigroup, in the coordinates and normalization of Section 4. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift

/-- Factoring the scalar wide transform out of rows and columns. -/
theorem det_wideBesqDensity {m : ℕ} (ν θ : ℝ) (t : Time) (x y : Row m) :
    (Matrix.of fun i j : Fin m => wideBesqDensity ν θ t (x i) (y j)).det =
      (Real.exp (-θ*(t : ℝ)))^m *
        ((∏ i, besselPhi ν θ (y i)) / (∏ i, besselPhi ν θ (x i))) *
          (Matrix.of fun i j : Fin m => besqDensity ν t (x i) (y j)).det := by
  have hM : (Matrix.of fun i j : Fin m => wideBesqDensity ν θ t (x i) (y j)) =
      Matrix.of (fun i j => (Real.exp (-θ*(t : ℝ))/besselPhi ν θ (x i)) *
        (besselPhi ν θ (y j) * besqDensity ν t (x i) (y j))) := by
    ext i j
    simp only [Matrix.of_apply,wideBesqDensity]
    ring
  rw [hM,Matrix.det_mul_column]
  change (∏ i, Real.exp (-θ*(t : ℝ))/besselPhi ν θ (x i)) *
    (Matrix.of fun i j : Fin m => besselPhi ν θ (y j) * besqDensity ν t (x i) (y j)).det = _
  rw [Matrix.det_mul_row,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ring_nf
  rfl

/-- Appending the top parameter adds exactly that parameter to the sum. -/
theorem sum_appendParameter {n : ℕ} (rate : Row n) (θ : ℝ) :
    (∑ i, appendParameter rate θ i) = (∑ i, rate i) + θ := by
  rw [Fin.sum_univ_castSucc]
  simp [appendParameter]


/-- The wide scalar factors cancel against the upper determinant ratio,
leaving exactly the Section 4 upper density with the appended parameter. -/
theorem wideBesqUnequal_density_algebra {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν) (hθ : 0 ≤ θ)
    (rate : Row n) (t : Time) (x y : Row (n+1))
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hHx : relativeDeterminantH (besselPhi ν) (appendParameter rate θ) θ x ≠ 0) :
    (Matrix.of fun i j : Fin (n+1) => wideBesqDensity ν θ t (x i) (y j)).det *
        (Real.exp (-(∑ i, (rate i - θ))*(t : ℝ)) *
          (relativeDeterminantH (besselPhi ν) (appendParameter rate θ) θ y /
            relativeDeterminantH (besselPhi ν) (appendParameter rate θ) θ x)) =
      generalConditionedDensity (besselPhi ν) (besqDensity ν) (appendParameter rate θ) t x y := by
  have hX : (∏ i, besselPhi ν θ (x i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (besselPhi_pos hν hθ (hx i).le).ne'
  have hY : (∏ i, besselPhi ν θ (y i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (besselPhi_pos hν hθ (hy i).le).ne'
  have hDet : determinantH (besselPhi ν) (appendParameter rate θ) x ≠ 0 := by
    intro hh
    apply hHx
    simp only [relativeDeterminantH,hh,zero_div]
  have hExp : Real.exp (-θ*(t : ℝ))^(n+1) *
      Real.exp (-(∑ i, (rate i - θ))*(t : ℝ)) =
        Real.exp (-(∑ i, appendParameter rate θ i)*(t : ℝ)) := by
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    rw [sum_appendParameter,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    push_cast
    ring
  calc
    _ = (Real.exp (-θ*(t : ℝ))^(n+1) * Real.exp (-(∑ i, (rate i - θ))*(t : ℝ))) *
        (determinantH (besselPhi ν) (appendParameter rate θ) y /
          determinantH (besselPhi ν) (appendParameter rate θ) x) *
        (Matrix.of fun i j : Fin (n+1) => besqDensity ν t (x i) (y j)).det := by
      rw [det_wideBesqDensity]
      simp only [relativeDeterminantH]
      field_simp [hX,hY,hDet]
    _ = _ := by rw [hExp]; rfl

/-- The actual unequal upper Doob kernel has the literal appended-parameter
transition density in Section 4. -/
theorem wideBesqUnequalUpperKernel_hasDensityOn {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row n) (hrate : orderedParametersBelow rate θ) {t : Time} (ht : 0 < t)
    (x : interiorStrictChamber (Ioi 0) (n+1)) :
    HasDensityOn ((wideBesqUnequalUpperKernel hν hrate.1 rate t x).map
      (Subtype.val : interiorStrictChamber (Ioi 0) (n+1) → Row (n+1))) volume (positiveChamber (n+1))
      (generalConditionedDensity (besselPhi ν) (besqDensity ν) (appendParameter rate θ) t x.val) := by
  let H : Row (n+1) → ℝ := relativeDeterminantH (besselPhi ν) (appendParameter rate θ) θ
  have hH : Measurable H := by
    have hd : Continuous (determinantH (besselPhi ν) (appendParameter rate θ)) := by
      apply continuous_id.matrix_det.comp
      exact continuous_pi fun i => continuous_pi fun j =>
        (contDiff_besselPhi hν (appendParameter rate θ i)).continuous.comp (continuous_apply j)
    have hp : Continuous (fun y : Row (n+1) => ∏ i, besselPhi ν θ (y i)) :=
      continuous_finsetProd _ fun i _ => (contDiff_besselPhi hν θ).continuous.comp (continuous_apply i)
    exact hd.measurable.div hp.measurable
  obtain ⟨hh,hPos,hNorm⟩ := wideBesqUnequal_static_inputs hν rate hrate
  have hHpos (y : Row (n+1)) (hy : y ∈ positiveChamber (n+1)) : 0 < H y := by
    let Y : interiorStrictChamber (Ioi 0) (n+1) := ⟨y,by
      rw [← positiveChamber_eq_interiorStrictChamber]
      exact hy⟩
    have hN : 0 < wideBesqUnequalNormalizer ν rate θ Y := (hNorm Y).1
    rw [wideBesqUnequalNormalizer_eq hν rate hrate Y] at hN
    exact ENNReal.ofReal_pos.mp hN
  have hD := actualFellerKMDoobKernel_hasDensityOn (eigenRate := ∑ i, (rate i - θ))
    (wideBesqPrimalLifetimeFamily hν hrate.1) (wideBesq_regularOn hν hrate.1) zero_lt_one
    (show (0 : ℝ) < 1 from zero_lt_one) H hH hHpos (wideBesqUnequalNormalizer ν rate θ)
    (wideBesqUnequalNormalizer_eq hν rate hrate) ht x
  apply hD.congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_positiveChamber (n+1))] with y hy
  have hp : (Matrix.of fun i j : Fin (n+1) => actualLifetimeRegularDensity
      (wideBesqPrimalLifetimeFamily hν hrate.1) (wideBesq_regularOn hν hrate.1)
      constructedScalarFiltration_null_initial zero_lt_one (show (0 : ℝ) < 1 from zero_lt_one)
      t (x.val i) (y j)) =
      Matrix.of (fun i j : Fin (n+1) => wideBesqDensity ν θ t (x.val i) (y j)) := by
    ext i j
    exact wideBesqPrimalLifetimeFamily_density hν hrate.1 ⟨x.val i,x.property.2 i⟩ ⟨y j,hy.1 j⟩ ht
  rw [hp]
  exact wideBesqUnequal_density_algebra hν hrate.1 rate t x.val y x.property.2 hy.1
    (hHpos x.val (by rw [positiveChamber_eq_interiorStrictChamber]; exact x.property)).ne'

end MatrixBMDrift
