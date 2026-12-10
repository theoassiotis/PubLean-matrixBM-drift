module

public import InfiniteDyson.DenseWegnerGUEEntryDensity
public import CauchyMoments.HermitianBorderCoordinates

/-! The exact first-coordinate product split of the actual unnormalized
complex GUE entry law. The lower-left column has independent real and
imaginary `N(0,1/2)` coordinates, including the conjugation in the actual
Hermitian border convention. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory CauchyMoments
open scoped ENNReal NNReal BigOperators
namespace InfiniteDyson

def denseGUEComplexEntryLaw : Measure ℂ :=
  ((gaussianReal 0 (1/2)).prod (gaussianReal 0 (1/2))).map
    Complex.measurableEquivRealProd.symm

instance : IsProbabilityMeasure denseGUEComplexEntryLaw := by
  unfold denseGUEComplexEntryLaw
  infer_instance

def denseGUEComplexColumnLaw (n : ℕ) : Measure (Fin n → ℂ) :=
  Measure.pi (fun _ => denseGUEComplexEntryLaw)

instance (n : ℕ) : IsProbabilityMeasure (denseGUEComplexColumnLaw n) := by
  unfold denseGUEComplexColumnLaw
  infer_instance

def denseGUEComplexEntryDensity (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (gaussianPDFReal 0 (1/2) z.re * gaussianPDFReal 0 (1/2) z.im)

@[fun_prop] theorem measurable_denseGUEComplexEntryDensity : Measurable denseGUEComplexEntryDensity := by
  unfold denseGUEComplexEntryDensity
  fun_prop

theorem denseGUEComplexEntryLaw_eq_withDensity :
    denseGUEComplexEntryLaw = volume.withDensity denseGUEComplexEntryDensity := by
  rw [denseGUEComplexEntryLaw, gaussianReal_prod_eq_withDensity (1/2) (by norm_num),
    map_withDensity_measurableEquiv _ _ _ (by fun_prop)]
  rw [(Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd).map_eq]
  rfl

theorem denseGUEComplexColumnLaw_eq_withDensity (n : ℕ) :
    denseGUEComplexColumnLaw n = volume.withDensity
      (fun z => ∏ i, denseGUEComplexEntryDensity (z i)) := by
  unfold denseGUEComplexColumnLaw
  have hh := pi_eq_withDensity_real_prod
    (fun _ : Fin n => denseGUEComplexEntryLaw)
    (fun (_ : Fin n) (z : ℂ) => gaussianPDFReal 0 (1/2) z.re * gaussianPDFReal 0 (1/2) z.im)
    (fun _ => ?_) (fun _ _ => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))
    (fun _ => denseGUEComplexEntryLaw_eq_withDensity)
  · rw [hh]
    congr 1
    funext z
    exact ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg
      (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))
  · have hi := (integrable_gaussianPDFReal 0 (1/2)).mul_prod (integrable_gaussianPDFReal 0 (1/2))
    exact ((Complex.volume_preserving_equiv_real_prod).integrable_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding).mpr hi

private theorem prod_upper_border (n : ℕ) (f : HermitianUpperIndex (n+1) → ℝ) :
    (∏ p, f p) =
      (∏ i : Fin n, f ⟨(0,i.succ),Fin.succ_pos i⟩) *
        ∏ p : HermitianUpperIndex n,
          f ⟨(p.1.1.succ,p.1.2.succ),Fin.succ_lt_succ_iff.mpr p.2⟩ := by
  classical
  rw [← (hermitianUpperBorderEquiv n).symm.prod_comp f, Fintype.prod_sum_type]
  rfl

private theorem gaussianPDFReal_zero_neg (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal 0 v (-x) = gaussianPDFReal 0 v x := by
  simp only [gaussianPDFReal_def, sub_zero, neg_sq]

/-- Exact density split on the literal lower-column Hermitian border. -/
theorem denseGUEEntryDensity_hermitianBorder (n : ℕ) (B : HermitianMatrix n)
    (a : ℝ) (z : Fin n → ℂ) :
    denseGUEEntryDensity (n+1) 0 1 (hermitianBorder B a z) =
      denseGUEEntryDensity n 0 1 B *
        (gaussianPDF 0 1 a * ∏ i, denseGUEComplexEntryDensity (z i)) := by
  classical
  unfold denseGUEEntryDensity denseGUEEntryCoordinateDensity
  simp only [hermitianToCoordinates, Pi.zero_apply, Real.toNNReal_one]
  rw [Fin.prod_univ_succ, prod_upper_border]
  simp only [hermitianBorder_zero_zero, Complex.ofReal_re, hermitianBorder_succ_succ,
    hermitianBorder_zero_succ, Complex.star_def, Complex.conj_re, Complex.conj_im,
    gaussianPDFReal_zero_neg]
  simp only [denseGUEComplexEntryDensity, gaussianPDF]
  have hv : Real.toNNReal ((1 : ℝ)/2) = (1/2 : ℝ≥0) := by
    apply NNReal.eq
    norm_num [Real.coe_toNNReal]
  rw [hv]
  change ENNReal.ofReal
    ((gaussianPDFReal 0 1 a * ∏ i, gaussianPDFReal 0 1 ((B : Matrix (Fin n) (Fin n) ℂ) i i).re) *
      ((∏ i, gaussianPDFReal 0 (1/2) (z i).re * gaussianPDFReal 0 (1/2) (z i).im) *
        ∏ p : HermitianUpperIndex n, gaussianPDFReal 0 (1/2) ((B : Matrix (Fin n) (Fin n) ℂ) p.1.1 p.1.2).re *
          gaussianPDFReal 0 (1/2) ((B : Matrix (Fin n) (Fin n) ℂ) p.1.1 p.1.2).im)) =
    ENNReal.ofReal ((∏ i, gaussianPDFReal 0 1 ((B : Matrix (Fin n) (Fin n) ℂ) i i).re) *
      ∏ p : HermitianUpperIndex n, gaussianPDFReal 0 (1/2) ((B : Matrix (Fin n) (Fin n) ℂ) p.1.1 p.1.2).re *
        gaussianPDFReal 0 (1/2) ((B : Matrix (Fin n) (Fin n) ℂ) p.1.1 p.1.2).im) *
      (ENNReal.ofReal (gaussianPDFReal 0 1 a) *
        ∏ i, ENNReal.ofReal (gaussianPDFReal 0 (1/2) (z i).re * gaussianPDFReal 0 (1/2) (z i).im))
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg
    (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (mul_nonneg (Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _))
      (Finset.prod_nonneg (fun i _ => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))))]
  congr 1
  ring

@[fun_prop] theorem measurable_denseGUEEntryDensity_border (n : ℕ) :
    Measurable (denseGUEEntryDensity n 0 1) :=
  (measurable_denseGUEEntryCoordinateDensity n 0 1).comp
    (hermitianCoordinateMeasurableEquiv n).measurable

/-- Exact APSSS first-coordinate independence, at the unnormalized GUE
scale (diagonal variance one, complex coordinate variance one-half). -/
theorem denseGUEEntryLaw_eq_map_hermitianBorder (n : ℕ) :
    denseGUEEntryLaw (n+1) 0 1 =
      ((denseGUEEntryLaw n 0 1).prod ((gaussianReal 0 1).prod
        (denseGUEComplexColumnLaw n))).map (hermitianBorderMeasurableEquiv n).symm := by
  rw [denseGUEEntryLaw_eq_withDensity (n+1) 0 (by norm_num),
    denseGUEEntryLaw_eq_withDensity n 0 (by norm_num),
    gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
    denseGUEComplexColumnLaw_eq_withDensity]
  rw [prod_withDensity (measurable_gaussianPDF 0 1) (by fun_prop),
    prod_withDensity (by unfold denseGUEEntryDensity; exact
      (measurable_denseGUEEntryCoordinateDensity n 0 1).comp (hermitianCoordinateMeasurableEquiv n).measurable) (by fun_prop)]
  rw [map_withDensity_measurableEquiv _ _ _ (by fun_prop)]
  rw [← hermitianEntryMeasure_eq_map_border]
  congr 1
  funext H
  have hh := denseGUEEntryDensity_hermitianBorder n (hermitianBorderCoordinates H).1
    (hermitianBorderCoordinates H).2.1 (hermitianBorderCoordinates H).2.2
  rw [hermitianBorder_coordinates_inverse] at hh
  exact hh

end InfiniteDyson
