module

public import MatrixBMDrift.WishartGaussianGramRecursion
public import MatrixBMDrift.WishartSchurDensityStepIdentity
public import MatrixBMDrift.GeneralMatrixDensityReduction
public import MatrixBMDrift.MatrixGramRank
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! The literal centered complex Wishart matrix density, assembled from the
actual Gaussian column recursion and the exact Schur-coordinate density step. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Matrix MeasureTheory ProbabilityTheory OV.MatrixModel
open scoped BigOperators ENNReal NNReal ComplexOrder

namespace MatrixBMDrift

private theorem measurable_density_map_parameter
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (ν : Measure β) [SFinite ν] (g : α → β → ℝ≥0∞) (F : α → β → γ)
    (hg : Measurable (Function.uncurry g)) (hF : Measurable (Function.uncurry F)) :
    Measurable (fun x => (ν.withDensity (g x)).map (F x)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hslice (x : α) : Measurable (F x) := hF.of_uncurry_left
  simp_rw [Measure.map_apply (hslice _) hs, withDensity_apply _ ((hslice _) hs)]
  have hm : Measurable ((Function.uncurry F ⁻¹' s).indicator (Function.uncurry g)) :=
    hg.indicator (hs.preimage hF)
  have hi : (fun x => ∫⁻ y in F x ⁻¹' s, g x y ∂ν) =
      (fun x => ∫⁻ y, (Function.uncurry F ⁻¹' s).indicator (Function.uncurry g) (x,y) ∂ν) := by
    funext x
    rw [← lintegral_indicator ((hslice x) hs)]
    rfl
  rw [hi]
  exact hm.lintegral_prod_right'

private theorem bind_withDensity_density_map
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) [SFinite ν]
    (f : α → ℝ≥0∞) (g : α → β → ℝ≥0∞) (F : α → β → γ)
    (hf : Measurable f) (hg : Measurable (Function.uncurry g))
    (hF : Measurable (Function.uncurry F)) :
    (μ.withDensity f).bind (fun x => (ν.withDensity (g x)).map (F x)) =
      ((μ.prod ν).withDensity (fun p => f p.1 * g p.1 p.2)).map (Function.uncurry F) := by
  apply Measure.ext_of_lintegral
  intro h hh
  have hL := measurable_density_map_parameter ν g F hg hF
  have hs (x : α) : Measurable (g x) := hg.of_uncurry_left
  have hFs (x : α) : Measurable (F x) := hF.of_uncurry_left
  have htest : Measurable (fun p : α × β => g p.1 p.2 * h (F p.1 p.2)) :=
    hg.mul (hh.comp hF)
  have hw : Measurable (fun p : α × β => f p.1 * g p.1 p.2) :=
    (hf.comp measurable_fst).mul hg
  rw [Measure.lintegral_bind hL.aemeasurable hh.aemeasurable]
  have hinner (x : α) : (∫⁻ y, h y ∂(ν.withDensity (g x)).map (F x)) =
      ∫⁻ y, g x y * h (F x y) ∂ν := by
    rw [lintegral_map hh (hFs x),
      lintegral_withDensity_eq_lintegral_mul ν (hs x)
        (show Measurable (fun y => h (F x y)) from hh.comp (hFs x))]
    rfl
  simp_rw [hinner]
  rw [lintegral_withDensity_eq_lintegral_mul μ hf htest.lintegral_prod_right,
    lintegral_map hh hF,
    lintegral_withDensity_eq_lintegral_mul (μ.prod ν) hw
      (show Measurable (fun p => h (Function.uncurry F p)) from hh.comp hF)]
  simp only [Pi.mul_apply, Function.uncurry]
  rw [lintegral_prod _ (show AEMeasurable
    (fun p : α × β => (f p.1 * g p.1 p.2) * h (F p.1 p.2)) (μ.prod ν) from
      (hw.mul (hh.comp hF)).aemeasurable)]
  apply lintegral_congr
  intro x
  rw [← lintegral_const_mul (f x)
    (show Measurable (fun y => g x y * h (F x y)) from
      (hs x).mul (hh.comp (hFs x)))]
  apply lintegral_congr
  intro y
  simp only [mul_assoc]

/-- Lebesgue reference for the new off-diagonal column and real pivot. -/
def wishartGaussianColumnReference (n : ℕ) : Measure (CMatrix n 1 × ℝ) :=
  (complexColumnLebesgue n).prod volume

instance wishartGaussianColumnReference_sigmaFinite (n : ℕ) :
    SigmaFinite (wishartGaussianColumnReference n) := by
  unfold wishartGaussianColumnReference
  infer_instance

/-- The exact Gaussian/Gamma density in the residual-pivot coordinates. -/
def wishartGaussianSchurCoordinateDensity (k n : ℕ) (t : Time)
    (X : Hermitian n) (q : CMatrix n 1 × ℝ) : ℝ≥0∞ :=
  wishartOffDiagonalPDF t X.val q.1 * gammaPDF ((k-n : ℕ) : ℝ) ((2*(t : ℝ))⁻¹) q.2

theorem measurable_wishartGaussianSchurCoordinateDensity (k n : ℕ) (t : Time) :
    Measurable (Function.uncurry (wishartGaussianSchurCoordinateDensity k n t)) := by
  have hD : Measurable (fun p : Hermitian n × (CMatrix n 1 × ℝ) => p.1.val.det.re) :=
    (Complex.continuous_re.measurable.comp continuous_subtype_val.matrix_det.measurable).comp
      measurable_fst
  have hQ : Measurable (fun p : Hermitian n × (CMatrix n 1 × ℝ) =>
      wishartSchurQuadratic p.1 p.2.1) :=
    measurable_wishartSchurQuadratic_comp measurable_fst (measurable_fst.comp measurable_snd)
  have hP : Measurable (fun p : Hermitian n × (CMatrix n 1 × ℝ) =>
      wishartOffDiagonalPDF t p.1.val p.2.1) := by
    simp only [wishartOffDiagonalPDF, Matrix.trace_fin_one]
    change Measurable (fun p : Hermitian n × (CMatrix n 1 × ℝ) => ENNReal.ofReal
      ((((2*Real.pi*(t : ℝ))⁻¹)^n / p.1.val.det.re) *
        Real.exp (-wishartSchurQuadratic p.1 p.2.1 / (2*(t : ℝ)))))
    exact ((measurable_const.div hD).mul (hQ.neg.div_const _).exp).ennreal_ofReal
  exact hP.mul (((measurable_gammaPDFReal _ _).ennreal_ofReal).comp
    (measurable_snd.comp measurable_snd))

/-- The exact conditional column update, expressed on arbitrary Hermitian
states through its measurable Schur-coordinate density. -/
def wishartGaussianSchurLaw (k n : ℕ) (t : Time) (X : Hermitian n) :
    Measure (Hermitian (n+1)) :=
  ((wishartGaussianColumnReference n).withDensity
    (wishartGaussianSchurCoordinateDensity k n t X)).map
      (fun q => wishartSchurBlock X q.1 q.2)

theorem measurable_wishartGaussianSchurLaw (k n : ℕ) (t : Time) :
    Measurable (wishartGaussianSchurLaw k n t) :=
  measurable_density_map_parameter (wishartGaussianColumnReference n)
    (wishartGaussianSchurCoordinateDensity k n t)
    (fun X q => wishartSchurBlock X q.1 q.2)
    (measurable_wishartGaussianSchurCoordinateDensity k n t)
    (measurable_wishartSchurBlock n)

/-- On every full-rank preceding Gaussian matrix, the Schur law is the
actual conditional next-Gram law. -/
theorem wishartAppendGramKernel_eq_gaussianSchurLaw {k n : ℕ}
    (A : CMatrix k n) [Invertible (Aᴴ*A)] (hn : n < k) {t : Time} (ht : 0 < t) :
    wishartAppendGramKernel k n t A =
      wishartGaussianSchurLaw k n t (gaussianHermitianGram A) := by
  have hc : Continuous (fun b : CMatrix n 1 => bᴴ * (Aᴴ*A)⁻¹ * b) :=
    (continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_id
  have hq : Measurable (fun b : CMatrix n 1 => (bᴴ * (Aᴴ*A)⁻¹ * b).trace.re) :=
    Complex.continuous_re.measurable.comp hc.matrix_trace.measurable
  have hp : Measurable (wishartOffDiagonalPDF t (Aᴴ*A)) := by
    unfold wishartOffDiagonalPDF
    exact ((hq.neg.div_const _).exp.const_mul _).ennreal_ofReal
  have hg : Measurable (gammaPDF ((k-n : ℕ) : ℝ) ((2*(t : ℝ))⁻¹)) :=
    (measurable_gammaPDFReal _ _).ennreal_ofReal
  rw [wishartAppendGramKernel_eq_schur_product A hn ht,
    wishartOffDiagonalLaw_density_of_invertible ht A, gammaMeasure,
    prod_withDensity hp hg]
  rfl

/-- The actual successor Gram law is the Schur-law bind over its preceding
Hermitian Gram law. Full rank is supplied by the actual positive-time Gaussian. -/
theorem matrixGaussian_hermitianGram_succ_bind_schur {k n : ℕ}
    (hn : n < k) {t : Time} (ht : 0 < t) :
    (matrixGaussian k (n+1) t).map gaussianHermitianGram =
      ((matrixGaussian k n t).map gaussianHermitianGram).bind
        (wishartGaussianSchurLaw k n t) := by
  rw [matrixGaussian_hermitianGram_succ_bind,
    Measure.bind_map (measurable_gaussianHermitianGram k n).aemeasurable
      (measurable_wishartGaussianSchurLaw k n t).aemeasurable]
  apply Measure.bind_congr_right
  filter_upwards [matrixGaussian_ae_gram_posDef (Nat.le_of_lt hn) t ht] with A hA
  let : Invertible (Aᴴ*A) := hA.isUnit.invertible
  exact wishartAppendGramKernel_eq_gaussianSchurLaw A hn ht

/-- Binding a preceding Hermitian density with the Schur law is the
pushforward of the product reference with its exact multiplied density. -/
theorem withDensity_bind_wishartGaussianSchurLaw (k n : ℕ) (t : Time)
    (f : Hermitian n → ℝ≥0∞) (hf : Measurable f) :
    ((hermitianLebesgue n).withDensity f).bind (wishartGaussianSchurLaw k n t) =
      (((hermitianLebesgue n).prod (wishartGaussianColumnReference n)).withDensity
        (fun p => f p.1 * wishartGaussianSchurCoordinateDensity k n t p.1 p.2)).map
          (wishartSchurBlockEquiv n) :=
  bind_withDensity_density_map (hermitianLebesgue n) (wishartGaussianColumnReference n)
    f (wishartGaussianSchurCoordinateDensity k n t)
    (fun X q => wishartSchurBlock X q.1 q.2) hf
    (measurable_wishartGaussianSchurCoordinateDensity k n t)
    (measurable_wishartSchurBlock n)

/-- Measurability of the literal determinant/trace density, using its
already checked spectral-body expression. -/
theorem measurable_complexWishartMatrixDensity_of_le {k n : ℕ}
    (hkn : n ≤ k) (t : Time) :
    Measurable (fun X : Hermitian n => ENNReal.ofReal (complexWishartMatrixDensity k n t X)) := by
  simp_rw [complexWishartMatrixDensity_eq_spectralBody hkn t]
  exact ((measurable_complexWishartMatrixSpectralBody (k-n) n t).comp
    (measurable_ascendingHermitianSpectrum n)).ennreal_ofReal

private theorem matrixGaussian_hermitianGram_density_induction (k : ℕ)
    {t : Time} (ht : 0 < t)
    (hStep : ∀ n : ℕ, n < k →
      ((((hermitianLebesgue n).prod (wishartGaussianColumnReference n)).withDensity
        (fun p => ENNReal.ofReal (complexWishartMatrixDensity k n t p.1) *
          wishartGaussianSchurCoordinateDensity k n t p.1 p.2)).map
            (wishartSchurBlockEquiv n)) =
      (hermitianLebesgue (n+1)).withDensity
        (fun X => ENNReal.ofReal (complexWishartMatrixDensity k (n+1) t X))) :
    ∀ n : ℕ, n ≤ k →
      (matrixGaussian k n t).map gaussianHermitianGram =
        (hermitianLebesgue n).withDensity
          (fun X => ENNReal.ofReal (complexWishartMatrixDensity k n t X)) := by
  intro n
  induction n with
  | zero =>
    intro _
    simpa only [complexWishartMatrixDensity_eq_spectralBody (Nat.zero_le k) t,
      Nat.sub_zero] using matrixGaussian_hermitianGram_density_zero k t
  | succ n ih =>
    intro hnk
    have hn : n < k := by omega
    have hnle : n ≤ k := Nat.le_of_lt hn
    rw [matrixGaussian_hermitianGram_succ_bind_schur hn ht, ih hnle,
      withDensity_bind_wishartGaussianSchurLaw k n t _
        (measurable_complexWishartMatrixDensity_of_le hnle t)]
    exact hStep n hn

/-- The actual centered rectangular complex Gaussian Gram law has the
literal determinant/trace Wishart density in independent Hermitian entry
Lebesgue coordinates. This includes the zero-dimensional case. -/
theorem matrixGaussian_hermitianGram_density {k n : ℕ} (hkn : n ≤ k)
    (t : Time) (ht : 0 < t) :
    (matrixGaussian k n t).map (fun Z => psdToHermitian (gram Z)) =
      (hermitianLebesgue n).withDensity
        (fun X => ENNReal.ofReal (complexWishartMatrixDensity k n t X)) := by
  apply matrixGaussian_hermitianGram_density_induction k ht _ n hkn
  intro j hj
  simpa only [wishartGaussianColumnReference, wishartGaussianSchurCoordinateDensity] using
    complexWishartMatrixDensity_schur_step hj ht

/-- The same exact law in the spectral-body notation used by the proved
Weyl consumer. -/
theorem matrixGaussian_hermitianGram_spectralBody_density {k n : ℕ} (hkn : n ≤ k)
    (t : Time) (ht : 0 < t) :
    (matrixGaussian k n t).map (fun Z => psdToHermitian (gram Z)) =
      (hermitianLebesgue n).withDensity (fun X => ENNReal.ofReal
        (complexWishartMatrixSpectralBody (k-n) n t (ascendingHermitianSpectrum X))) := by
  simpa only [complexWishartMatrixDensity_eq_spectralBody hkn t] using
    matrixGaussian_hermitianGram_density hkn t ht

/-- The literal origin spectral density, with every Gaussian Gram matrix
and ordered Weyl normalization discharged. -/
theorem matrixGaussian_origin_hasDensityOn {k n : ℕ} (hkn : n ≤ k)
    (t : Time) (ht : 0 < t) :
    HasDensityOn ((matrixGaussian k n t).map (fun Z => (ascendingEigenvalues (gram Z)).val))
      volume (positiveChamber n) (centralWishartSpectralDensity (k-n) n t) :=
  matrixGaussian_origin_hasDensityOn_of_gram_determinant_trace_density hkn t ht
    (matrixGaussian_hermitianGram_density hkn t ht)

/-- At arbitrary closed starting spectra the sole remaining analytic input
is the double-unitary Bessel evaluation. -/
theorem centralSpectralSemigroup_hasDensityOn_of_orbit
    {k n : ℕ} (hkn : n ≤ k) (t : Time) (ht : 0 < t) (x : ClosedChamber n)
    (hDouble : ∀ M : CMatrix k n, ∃ c : ℝ, 0 < c ∧ ∀ y : ClosedChamber n,
      doubleAlternant (fun a z => besselSeries ((k - n : ℕ) : ℝ) (a*z))
        (ascendingEigenvalues (gram M)).val y.val = c * spectralOrbitWeight hkn M y) :
    HasDensityOn (Measure.map Subtype.val ((centralSpectralSemigroup hkn).kernel t x))
      volume (positiveChamber n) (centralSpectralDensity ((k - n : ℕ) : ℝ) t x.val) :=
  centralSpectralSemigroup_hasDensityOn_of_gram_density_and_orbit hkn t ht x
    (matrixGaussian_hermitianGram_density hkn t ht) hDouble

/-- The general Theorem 1.1 after the exact Gaussian Gram density and its
all-time spectral support have been proved. -/
theorem theorem11_of_orbit
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} (hkn : n ≤ k)
    (hDouble : ∀ M : CMatrix k n, ∃ c : ℝ, 0 < c ∧ ∀ y : ClosedChamber n,
      doubleAlternant (fun a z => besselSeries ((k - n : ℕ) : ℝ) (a*z))
        (ascendingEigenvalues (gram M)).val y.val = c * spectralOrbitWeight hkn M y) :
    theorem11Statement k n (Ω := Ω) :=
  theorem11_of_gram_density_and_orbit hkn
    (fun t ht => matrixGaussian_hermitianGram_density hkn t ht) hDouble

/-- The general Proposition 2.1 after discharging the literal Gaussian
Gram density; the single and double Haar Bessel evaluations remain explicit. -/
theorem proposition21_of_orbits
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} (hkn : n ≤ k)
    (hDouble : ∀ M : CMatrix k n, ∃ c : ℝ, 0 < c ∧ ∀ y : ClosedChamber n,
      doubleAlternant (fun a z => besselSeries ((k - n : ℕ) : ℝ) (a*z))
        (ascendingEigenvalues (gram M)).val y.val = c * spectralOrbitWeight hkn M y)
    (hSingle : ∀ M : CMatrix k n, ∃ c : ℝ, 0 < c ∧
      ∀ X : PSDMatrix n, matrixBesselH M X = c * gramOrbitWeight hkn M X) :
    proposition21Statement k n (Ω := Ω) :=
  proposition21_of_gram_density_and_orbits hkn
    (fun t ht => matrixGaussian_hermitianGram_density hkn t ht) hDouble hSingle

end MatrixBMDrift
