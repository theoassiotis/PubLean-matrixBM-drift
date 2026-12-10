module

public import MatrixBMDrift.CentralSpectralTranslationWeylSpaces
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Independence.InfinitePi



































/-! Source section: `OV/HermitianEntryCoordinates.lean`. -/

/-! # Independent-entry coordinates on finite Hermitian matrices

Diagonal entries are real, and each strict upper entry is one complex coordinate.
The lower entries are their conjugates. The full coordinate homeomorphism is
proved, including the empty matrix.
-/

@[expose] public section WeylSourcePart11

open Matrix MeasureTheory Set
open scoped ENNReal

namespace OV.MatrixModel

abbrev StrictUpperIndex (N : ℕ) := {p : Fin N × Fin N // p.1 < p.2}
abbrev HermitianEntryCoordinates (N : ℕ) := (Fin N → ℝ) × (StrictUpperIndex N → ℂ)

def fromEntryCoordinates {N : ℕ} (c : HermitianEntryCoordinates N) : Hermitian N :=
  ⟨Matrix.of (fun i j => if h : i = j then (c.1 i : ℂ)
    else if hij : i < j then c.2 ⟨(i,j), hij⟩ else star (c.2 ⟨(j,i), by change j < i; omega⟩)), by
    apply Matrix.IsHermitian.ext
    intro i j
    by_cases he : i = j
    · subst j; simp
    · by_cases hij : i < j
      · have hji : ¬ j < i := by omega
        simp [he, Ne.symm he, hij, hji]
      · have hji : j < i := by omega
        simp [he, Ne.symm he, hij, hji]⟩

def entryCoordinates {N : ℕ} (A : Hermitian N) : HermitianEntryCoordinates N :=
  (fun i => (A.val i i).re, fun p => A.val p.val.1 p.val.2)

@[simp] theorem fromEntryCoordinates_diagonal {N : ℕ} (c : HermitianEntryCoordinates N) (i : Fin N) :
    (fromEntryCoordinates c).val i i = (c.1 i : ℂ) := by simp [fromEntryCoordinates]

@[simp] theorem fromEntryCoordinates_upper {N : ℕ} (c : HermitianEntryCoordinates N) (p : StrictUpperIndex N) :
    (fromEntryCoordinates c).val p.val.1 p.val.2 = c.2 p := by
  simp [fromEntryCoordinates, p.property, ne_of_lt p.property]

@[simp] theorem entryCoordinates_fromEntryCoordinates {N : ℕ} (c : HermitianEntryCoordinates N) :
    entryCoordinates (fromEntryCoordinates c) = c := by
  apply Prod.ext <;> funext i <;> simp [entryCoordinates]

theorem hermitian_diagonal_real {N : ℕ} (A : Hermitian N) (i : Fin N) :
    ((A.val i i).re : ℂ) = A.val i i := by
  have he := A.property.apply i i
  have hi : -(A.val i i).im = (A.val i i).im := by simpa using congrArg Complex.im he
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im]
    linarith

@[simp] theorem fromEntryCoordinates_entryCoordinates {N : ℕ} (A : Hermitian N) :
    fromEntryCoordinates (entryCoordinates A) = A := by
  apply Subtype.ext
  ext i j
  by_cases he : i = j
  · subst j
    simpa only [fromEntryCoordinates_diagonal, entryCoordinates] using hermitian_diagonal_real A i
  · by_cases hij : i < j
    · simp [fromEntryCoordinates, entryCoordinates, he, hij]
    · have hji : j < i := by omega
      simpa only [fromEntryCoordinates, entryCoordinates, Matrix.of_apply, dite_eq_right he, dite_eq_right hij] using
        (A.property.apply i j)

theorem continuous_fromEntryCoordinates (N : ℕ) : Continuous (@fromEntryCoordinates N) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  dsimp only [fromEntryCoordinates, Matrix.of_apply]
  split_ifs <;> fun_prop

theorem continuous_entryCoordinates (N : ℕ) : Continuous (@entryCoordinates N) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    exact Complex.continuous_re.comp
      ((continuous_apply i).comp ((continuous_apply i).comp continuous_subtype_val))
  · apply continuous_pi
    intro p
    exact (continuous_apply p.val.2).comp ((continuous_apply p.val.1).comp continuous_subtype_val)

def entryCoordinatesHomeomorph (N : ℕ) : Hermitian N ≃ₜ HermitianEntryCoordinates N where
  toFun := entryCoordinates
  invFun := fromEntryCoordinates
  left_inv := fromEntryCoordinates_entryCoordinates
  right_inv := entryCoordinates_fromEntryCoordinates
  continuous_toFun := continuous_entryCoordinates N
  continuous_invFun := continuous_fromEntryCoordinates N

noncomputable def entryCoordinatesMeasurableEquiv (N : ℕ) : Hermitian N ≃ᵐ HermitianEntryCoordinates N :=
  (entryCoordinatesHomeomorph N).toMeasurableEquiv

/-- Product Lebesgue measure for the real diagonal and complex strict upper
entries, with the usual planar normalization for every complex coordinate. -/
noncomputable def hermitianEntryVolume (N : ℕ) : Measure (HermitianEntryCoordinates N) :=
  (volume : Measure (Fin N → ℝ)).prod (volume : Measure (StrictUpperIndex N → ℂ))

instance hermitianEntryVolume_sigmaFinite (N : ℕ) : SigmaFinite (hermitianEntryVolume N) := by
  unfold hermitianEntryVolume
  infer_instance

noncomputable def hermitianLebesgue (N : ℕ) : Measure (Hermitian N) :=
  (hermitianEntryVolume N).map fromEntryCoordinates

theorem hermitianLebesgue_map_entryCoordinates (N : ℕ) :
    (hermitianLebesgue N).map entryCoordinates = hermitianEntryVolume N := by
  rw [hermitianLebesgue, Measure.map_map (continuous_entryCoordinates N).measurable
    (continuous_fromEntryCoordinates N).measurable]
  have he : entryCoordinates ∘ fromEntryCoordinates = (id : HermitianEntryCoordinates N → _) :=
    funext entryCoordinates_fromEntryCoordinates
  rw [he, Measure.map_id]

instance hermitianLebesgue_sigmaFinite (N : ℕ) : SigmaFinite (hermitianLebesgue N) := by
  apply SigmaFinite.of_map (hermitianLebesgue N) (continuous_entryCoordinates N).measurable.aemeasurable
  rw [hermitianLebesgue_map_entryCoordinates]
  change SigmaFinite ((volume : Measure (Fin N → ℝ)).prod (volume : Measure (StrictUpperIndex N → ℂ)))
  infer_instance

theorem lintegral_hermitianLebesgue (N : ℕ) (f : Hermitian N → ℝ≥0∞) :
    ∫⁻ A, f A ∂hermitianLebesgue N = ∫⁻ c, f (fromEntryCoordinates c) ∂hermitianEntryVolume N :=
  (entryCoordinatesMeasurableEquiv N).symm.measurableEmbedding.lintegral_map f

end OV.MatrixModel


end WeylSourcePart11

/-! Extracted finite Gaussian base: `standardComplexGaussian` from
`OV/RankOneModel.lean`, `UnitarilyInvariant` from `OV/MatrixClassification.lean`,
and `conjugate_one` / `conjugate_mul` from `OV/MatrixOrbital.lean`. -/
@[expose] public section WeylSourcePart12
open Matrix MeasureTheory ProbabilityTheory
namespace OV.MatrixModel
noncomputable def standardComplexGaussian : Measure ℂ :=
  (stdGaussian ℂ).map (fun z : ℂ => (Real.sqrt 2)⁻¹ • z)
instance standardComplexGaussian_probability : IsProbabilityMeasure standardComplexGaussian := by
  unfold standardComplexGaussian
  infer_instance
def UnitarilyInvariant {N : ℕ} (μ : Measure (Hermitian N)) : Prop :=
  ∀ U : UnitaryMatrix N, μ.map (conjugate U) = μ
@[simp] theorem conjugate_one {N : ℕ} (A : Hermitian N) : conjugate 1 A = A := by
  apply Subtype.ext
  simp [conjugate]
theorem conjugate_mul {N : ℕ} (U V : UnitaryMatrix N) (A : Hermitian N) :
    conjugate (U*V) A = conjugate U (conjugate V A) := by
  apply Subtype.ext
  simp [conjugate, mul_assoc]
end OV.MatrixModel

end WeylSourcePart12

/-! Source section: `OV/ComplexGaussianDensity.lean`. -/

/-! # The scalar complex Gaussian density -/

@[expose] public section WeylSourcePart13

open Matrix MeasureTheory ProbabilityTheory Module WithLp Finset Set
open scoped ENNReal

namespace OV.MatrixModel

theorem map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (e : α ≃ᵐ β) {f : α → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map e = (μ.map e).withDensity (fun y => f (e.symm y)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs]
  have hm : Measurable (s.indicator (fun y => f (e.symm y))) :=
    (hf.comp e.symm.measurable).indicator hs
  rw [lintegral_map hm e.measurable]
  apply lintegral_congr
  intro x
  simp [Set.indicator, Set.mem_preimage]; rfl

theorem stdGaussian_complex_eq_prod : stdGaussian ℂ =
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Complex.measurableEquivRealProd.symm := by
  rw [← (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq,
    Measure.map_map Complex.measurableEquivRealProd.symm.measurable
      MeasurableEquiv.finTwoArrow.measurable,
    stdGaussian_eq_map_pi_orthonormalBasis Complex.orthonormalBasisOneI]
  congr 1
  funext x
  simp [Complex.coe_orthonormalBasisOneI, Fin.sum_univ_two,
    Complex.measurableEquivRealProd, Complex.equivRealProdCLM_symm_apply]

noncomputable def complexGaussianPDF (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(‖z‖ ^ 2) / 2))

theorem complexGaussianPDF_eq (z : ℂ) :
    gaussianPDF 0 1 z.re * gaussianPDF 0 1 z.im = complexGaussianPDF z := by
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 z.re)]
  unfold complexGaussianPDF
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    simpa only [Complex.normSq_apply, pow_two] using (Complex.normSq_eq_norm_sq z).symm
  have hπ : 0 < 2 * Real.pi := by positivity
  have hs := Real.sq_sqrt hπ.le
  have hc : (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 = (2 * Real.pi)⁻¹ := by
    rw [inv_pow, hs]
  calc
    _ = (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 *
        (Real.exp (-(z.re ^ 2) / 2) * Real.exp (-(z.im ^ 2) / 2)) := by ring
    _ = _ := by
      rw [hc, ← Real.exp_add, hnorm]
      congr 2
      ring

theorem stdGaussian_complex_density : stdGaussian ℂ = volume.withDensity complexGaussianPDF := by
  rw [stdGaussian_complex_eq_prod]
  simp only [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0)]
  have hm : Measurable (fun z : ℝ × ℝ => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2) :=
    ((measurable_gaussianPDF 0 1).comp measurable_fst).mul
      ((measurable_gaussianPDF 0 1).comp measurable_snd)
  rw [prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1),
    map_withDensity_equiv _ Complex.measurableEquivRealProd.symm hm]
  have he : (volume.prod volume : Measure (ℝ × ℝ)).map Complex.measurableEquivRealProd.symm =
      (volume : Measure ℂ) := by
    change (volume : Measure (ℝ × ℝ)).map Complex.measurableEquivRealProd.symm = _
    exact Complex.volume_preserving_equiv_real_prod.symm.map_eq
  rw [he]
  congr 1
  funext z
  exact complexGaussianPDF_eq z

end OV.MatrixModel


end WeylSourcePart13

/-! Source section: `OV/GaussianCoordinates.lean`. -/

/-! # Product coordinates of finite complex Gaussian vectors -/

@[expose] public section WeylSourcePart14

open Matrix MeasureTheory ProbabilityTheory Module WithLp Finset Set

namespace OV.MatrixModel

theorem map_pi_sigmaUncurry {I : Type*} [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)]
    (μ : (i : I) → J i → Measure ℝ) [∀ i j, IsProbabilityMeasure (μ i j)] :
    (Measure.pi (fun i => Measure.pi (μ i))).map
      (fun (x : (i : I) → J i → ℝ) (p : (i : I) × J i) => x p.1 p.2) =
        Measure.pi (fun p : (i : I) × J i => μ p.1 p.2) := by
  symm
  apply Measure.pi_eq
  intro s hs
  have hm : Measurable (fun (x : (i : I) → J i → ℝ) (p : (i : I) × J i) => x p.1 p.2) :=
    measurable_sigmaUncurry
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : (fun (x : (i : I) → J i → ℝ) (p : (i : I) × J i) => x p.1 p.2) ⁻¹'
      Set.univ.pi s = Set.univ.pi (fun i => Set.univ.pi (fun j => s ⟨i, j⟩)) := by
    ext x
    simp only [Set.mem_preimage, mem_univ_pi, Sigma.forall]
  rw [he, Measure.pi_pi]
  simp only [Measure.pi_pi, Fintype.prod_sigma]

theorem stdGaussian_complex_pi_finite (ι : Type*) [Fintype ι] :
    (Measure.pi (fun _ : ι => stdGaussian ℂ)).map (toLp 2) =
      stdGaussian (EuclideanSpace ℂ (ι)) := by
  classical
  let B := fun _ : ι => Complex.orthonormalBasisOneI
  let b := Pi.orthonormalBasis B
  let μ := Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)
  let f : (Fin 2 → ℝ) → ℂ := fun x => ∑ j, x j • Complex.orthonormalBasisOneI j
  have hf : Measurable f := by fun_prop
  have hscalar : μ.map f = stdGaussian ℂ :=
    (stdGaussian_eq_map_pi_orthonormalBasis Complex.orthonormalBasisOneI).symm
  have hp := Measure.pi_map_pi (μ := fun _ : ι => μ) (f := fun _ => f)
    (fun _ : ι => hf.aemeasurable)
  change (Measure.pi (fun _ : ι => μ)).map (fun x i => f (x i)) =
    Measure.pi (fun _ : ι => μ.map f) at hp
  rw [hscalar] at hp
  have hmf : Measurable (fun x : ι → Fin 2 → ℝ => fun i => f (x i)) :=
    Measurable.of_eval (fun i => hf.comp (measurable_pi_apply i))
  have hmu : Measurable (fun (x : ι → Fin 2 → ℝ) (p : (i : ι) × Fin 2) => x p.1 p.2) :=
    measurable_sigmaUncurry
  rw [← hp, Measure.map_map (PiLp.continuous_toLp 2 _).measurable hmf,
    stdGaussian_eq_map_pi_orthonormalBasis b,
    ← map_pi_sigmaUncurry (fun (_ : ι) (_ : Fin 2) => gaussianReal 0 1),
    Measure.map_map (by fun_prop) hmu]
  congr 1
  funext x
  apply (WithLp.equiv 2 (ι → ℂ)).injective
  funext i
  change f (x i) = (∑ p : (j : ι) × Fin 2, x p.1 p.2 • b p) i
  simp [b, B, Pi.orthonormalBasis_apply, Pi.single_apply, Fintype.sum_sigma, f,
    Finset.sum_add_distrib]

theorem stdGaussian_complex_pi (N : ℕ) :
    (Measure.pi (fun _ : Fin N => stdGaussian ℂ)).map (toLp 2) =
      stdGaussian (EuclideanSpace ℂ (Fin N)) := stdGaussian_complex_pi_finite (Fin N)


end OV.MatrixModel

end WeylSourcePart14

/-! Source section: `OV/GaussianMatrixConjugation.lean`. -/

/-! # Isotropic Gaussian matrices under unitary conjugation

Vectorisation turns conjugation into a Kronecker unitary. This gives the
Gaussian invariance needed for the Hermitian Gaussian term in equation (8).
-/

@[expose] public section WeylSourcePart15

open Matrix MeasureTheory ProbabilityTheory WithLp Module
open scoped Kronecker ComplexInnerProductSpace

namespace OV.MatrixModel

theorem norm_unitary_mulVec_finite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitary (Matrix ι ι ℂ)) (v : EuclideanSpace ℂ ι) :
    ‖(toLp 2 ((U : Matrix ι ι ℂ) *ᵥ v) : EuclideanSpace ℂ ι)‖ = ‖v‖ := by
  have hU : star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 := Unitary.coe_star_mul_self U
  have hi : inner ℂ (toLp 2 ((U : Matrix ι ι ℂ) *ᵥ v) : EuclideanSpace ℂ ι)
      (toLp 2 ((U : Matrix ι ι ℂ) *ᵥ v) : EuclideanSpace ℂ ι) = inner ℂ v v := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, Matrix.star_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    change (star (ofLp v) ᵥ* (star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ))) ⬝ᵥ ofLp v = _
    rw [hU, Matrix.vecMul_one, dotProduct_comm]
    rfl
  simp only [inner_self_eq_norm_sq_to_K] at hi
  have hs : ‖(toLp 2 ((U : Matrix ι ι ℂ) *ᵥ v) : EuclideanSpace ℂ ι)‖ ^ 2 = ‖v‖ ^ 2 := by
    exact_mod_cast hi
  nlinarith [norm_nonneg v, norm_nonneg (toLp 2 ((U : Matrix ι ι ℂ) *ᵥ v) : EuclideanSpace ℂ ι)]

noncomputable def finiteUnitaryVectorEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitary (Matrix ι ι ℂ)) : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toLinearEquiv := (WithLp.linearEquiv 2 ℂ (ι → ℂ)).trans
    ((Matrix.UnitaryGroup.toLinearEquiv U).trans (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm)
  norm_map' := norm_unitary_mulVec_finite U

noncomputable def finiteUnitaryVectorRealEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitary (Matrix ι ι ℂ)) : EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι where
  toLinearEquiv := (finiteUnitaryVectorEquiv U).toLinearEquiv.restrictScalars ℝ
  norm_map' := (finiteUnitaryVectorEquiv U).norm_map

def conjugationKronecker {N : ℕ} (U : UnitaryMatrix N) :
    unitary (Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) :=
  ⟨(U : Matrix (Fin N) (Fin N) ℂ).map star ⊗ₖ (U : Matrix (Fin N) (Fin N) ℂ),
    Matrix.kronecker_mem_unitary
      (Matrix.map_star_mem_unitaryGroup_iff.mpr U.property) U.property⟩

def matrixOfVector {N : ℕ} (v : EuclideanSpace ℂ (Fin N × Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => v (j, i)

theorem measurable_matrixOfVector (N : ℕ) : Measurable (@matrixOfVector N) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact (PiLp.continuous_apply 2 _ (j, i)).measurable

theorem matrixOfVector_conjugation {N : ℕ} (U : UnitaryMatrix N)
    (v : EuclideanSpace ℂ (Fin N × Fin N)) :
    matrixOfVector (finiteUnitaryVectorEquiv (conjugationKronecker U) v) =
      (U : Matrix (Fin N) (Fin N) ℂ) * matrixOfVector v * star (U : Matrix (Fin N) (Fin N) ℂ) := by
  apply Matrix.vec_bijective.injective
  change ((U : Matrix (Fin N) (Fin N) ℂ).map star ⊗ₖ (U : Matrix (Fin N) (Fin N) ℂ)) *ᵥ
      Matrix.vec (matrixOfVector v) = _
  rw [Matrix.kronecker_mulVec_vec]
  rfl

noncomputable def isotropicGaussianMatrixLaw (N : ℕ) : Measure (Matrix (Fin N) (Fin N) ℂ) :=
  (stdGaussian (EuclideanSpace ℂ (Fin N × Fin N))).map matrixOfVector

instance isotropicGaussianMatrixLaw_probability (N : ℕ) :
    IsProbabilityMeasure (isotropicGaussianMatrixLaw N) := by
  unfold isotropicGaussianMatrixLaw
  infer_instance

theorem isotropicGaussianMatrixLaw_conjugation {N : ℕ} (U : UnitaryMatrix N) :
    (isotropicGaussianMatrixLaw N).map
      (fun A => (U : Matrix (Fin N) (Fin N) ℂ) * A * star (U : Matrix (Fin N) (Fin N) ℂ)) =
      isotropicGaussianMatrixLaw N := by
  have hG := stdGaussian_map (finiteUnitaryVectorRealEquiv (conjugationKronecker U))
  rw [isotropicGaussianMatrixLaw, Measure.map_map (by fun_prop) (measurable_matrixOfVector N)]
  have he : (fun A => (U : Matrix (Fin N) (Fin N) ℂ) * A * star (U : Matrix (Fin N) (Fin N) ℂ)) ∘
      matrixOfVector = matrixOfVector ∘ finiteUnitaryVectorRealEquiv (conjugationKronecker U) := by
    funext v
    exact (matrixOfVector_conjugation U v).symm
  rw [he, ← Measure.map_map (measurable_matrixOfVector N)
    (finiteUnitaryVectorRealEquiv _).continuous.measurable, hG]

noncomputable def hermitianPart {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : Hermitian N :=
  ⟨(2 : ℂ)⁻¹ • (A + star A), by
    change star ((2 : ℂ)⁻¹ • (A + star A)) = _
    rw [star_smul, star_add, star_star]
    norm_num
    rw [add_comm]⟩

theorem measurable_hermitianPart (N : ℕ) : Measurable (@hermitianPart N) := by
  apply Measurable.subtype_mk
  have hc : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => (2 : ℂ)⁻¹ • (A + star A)) := by fun_prop
  exact hc.measurable

theorem hermitianPart_conjugation {N : ℕ} (U : UnitaryMatrix N)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    hermitianPart ((U : Matrix (Fin N) (Fin N) ℂ) * A * star (U : Matrix (Fin N) (Fin N) ℂ)) =
      conjugate U (hermitianPart A) := by
  apply Subtype.ext
  change (2 : ℂ)⁻¹ • ((U : Matrix (Fin N) (Fin N) ℂ) * A * star (U : Matrix (Fin N) (Fin N) ℂ) +
    star ((U : Matrix (Fin N) (Fin N) ℂ) * A * star (U : Matrix (Fin N) (Fin N) ℂ))) =
    (U : Matrix (Fin N) (Fin N) ℂ) * ((2 : ℂ)⁻¹ • (A + star A)) * star (U : Matrix (Fin N) (Fin N) ℂ)
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul]
  simp only [star_mul, star_star, mul_assoc]

/-- The Hermitian part of a real-isotropic complex Gaussian matrix. The factor
one half gives real diagonal variance one, as required in equation (8). -/
noncomputable def gaussianHermitianLaw (N : ℕ) : Measure (Hermitian N) :=
  (isotropicGaussianMatrixLaw N).map hermitianPart

instance gaussianHermitianLaw_probability (N : ℕ) : IsProbabilityMeasure (gaussianHermitianLaw N) := by
  unfold gaussianHermitianLaw
  infer_instance

theorem gaussianHermitianLaw_invariant (N : ℕ) : UnitarilyInvariant (gaussianHermitianLaw N) := by
  intro U
  have hU : Measurable (conjugate U) :=
    ((continuous_conjugate N).comp (continuous_const.prodMk continuous_id)).measurable
  rw [gaussianHermitianLaw, Measure.map_map hU (measurable_hermitianPart N)]
  have he : conjugate U ∘ hermitianPart = hermitianPart ∘
      (fun A => (U : Matrix (Fin N) (Fin N) ℂ) * A * star (U : Matrix (Fin N) (Fin N) ℂ)) := by
    funext A
    exact (hermitianPart_conjugation U A).symm
  rw [he, ← Measure.map_map (measurable_hermitianPart N) (by fun_prop),
    isotropicGaussianMatrixLaw_conjugation]

end OV.MatrixModel


end WeylSourcePart15

/-! Source section: `OV/GaussianAverages.lean`. -/

/-! # Scalar Gaussian identities for the GUE coordinate convention -/

@[expose] public section WeylSourcePart16

open Matrix MeasureTheory ProbabilityTheory

namespace OV.MatrixModel

theorem stdGaussian_complex_star : (stdGaussian ℂ).map (star : ℂ → ℂ) = stdGaussian ℂ :=
  stdGaussian_map Complex.conjLIE

theorem stdGaussian_complex_re : (stdGaussian ℂ).map Complex.re = gaussianReal 0 1 := by
  rw [stdGaussian_complex_eq_prod, Measure.map_map (by fun_prop)
    Complex.measurableEquivRealProd.symm.measurable]
  have he : Complex.re ∘ Complex.measurableEquivRealProd.symm = Prod.fst := by
    funext p
    rfl
  rw [he]
  simp

theorem stdGaussian_complex_average :
    ((stdGaussian ℂ).prod (stdGaussian ℂ)).map
      (fun p : ℂ × ℂ => (2 : ℝ)⁻¹ • (p.1 + star p.2)) = standardComplexGaussian := by
  have hsecond : ((stdGaussian ℂ).prod (stdGaussian ℂ)).map
      (fun p : ℂ × ℂ => star p.2) = stdGaussian ℂ := by
    change Measure.map ((star : ℂ → ℂ) ∘ Prod.snd) _ = _
    rw [← Measure.map_map (by fun_prop) measurable_snd, Measure.map_snd_prod]
    simp only [measure_univ, one_smul]
    exact stdGaussian_complex_star
  have hind : IndepFun (Prod.fst : ℂ × ℂ → ℂ) (fun p => star p.2)
      ((stdGaussian ℂ).prod (stdGaussian ℂ)) :=
    indepFun_prod measurable_id (by fun_prop)
  have hsum := hind.charFun_map_fun_add_eq_mul (by fun_prop) (by fun_prop)
  have hfirst : ((stdGaussian ℂ).prod (stdGaussian ℂ)).map (Prod.fst : ℂ × ℂ → ℂ) =
      stdGaussian ℂ := by simp
  rw [hfirst, hsecond] at hsum
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_map_smul_comp (by fun_prop), hsum, Pi.mul_apply,
    standardComplexGaussian, charFun_map_smul]
  simp only [charFun_stdGaussian]
  rw [← Complex.exp_add]
  have hs : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  push_cast
  have hsc : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    have hh := congrArg Complex.ofReal hs
    push_cast at hh
    norm_num at hh
    simpa only [inv_pow, one_div] using hh
  simp only [mul_pow, hsc]
  ring

end OV.MatrixModel


end WeylSourcePart16

/-! Source section: `OV/GaussianHermitianCoordinates.lean`. -/

/-! # Entry laws for the invariant Hermitian Gaussian construction -/

@[expose] public section WeylSourcePart17

open Matrix MeasureTheory ProbabilityTheory WithLp

namespace OV.MatrixModel

theorem measurable_matrixEntry {N : ℕ} (i j : Fin N) :
    Measurable (fun A : Matrix (Fin N) (Fin N) ℂ => A i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

theorem measurable_matrixVec (N : ℕ) : Measurable (@Matrix.vec (Fin N) (Fin N) ℂ) :=
  Measurable.of_eval (fun p => measurable_matrixEntry p.2 p.1)

theorem isotropicGaussianMatrixLaw_vec (N : ℕ) :
    (isotropicGaussianMatrixLaw N).map Matrix.vec =
      Measure.pi (fun _ : Fin N × Fin N => stdGaussian ℂ) := by
  rw [isotropicGaussianMatrixLaw, ← stdGaussian_complex_pi_finite (Fin N × Fin N),
    Measure.map_map (measurable_matrixOfVector N) (by fun_prop),
    Measure.map_map (measurable_matrixVec N)
      ((measurable_matrixOfVector N).comp (PiLp.continuous_toLp 2 _).measurable)]
  have he : Matrix.vec ∘ (matrixOfVector ∘ toLp 2) =
      (id : (Fin N × Fin N → ℂ) → (Fin N × Fin N → ℂ)) := rfl
  rw [he, Measure.map_id]

theorem isotropicGaussianMatrixLaw_entry {N : ℕ} (i j : Fin N) :
    (isotropicGaussianMatrixLaw N).map (fun A => A i j) = stdGaussian ℂ := by
  have he : (fun A : Matrix (Fin N) (Fin N) ℂ => A i j) =
      (fun v : Fin N × Fin N → ℂ => v (j, i)) ∘ Matrix.vec := rfl
  rw [he, ← Measure.map_map (measurable_pi_apply (j, i)) (measurable_matrixVec N), isotropicGaussianMatrixLaw_vec]
  exact (measurePreserving_eval (fun _ : Fin N × Fin N => stdGaussian ℂ) (j, i)).map_eq

theorem isotropicGaussianMatrixLaw_entries_independent (N : ℕ) :
    iIndepFun (fun (p : Fin N × Fin N) (A : Matrix (Fin N) (Fin N) ℂ) => A p.2 p.1)
      (isotropicGaussianMatrixLaw N) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (f := fun (p : Fin N × Fin N) (A : Matrix (Fin N) (Fin N) ℂ) => A p.2 p.1)
    (fun p => (measurable_matrixEntry p.2 p.1).aemeasurable)).mpr
  simp_rw [isotropicGaussianMatrixLaw_entry]
  exact isotropicGaussianMatrixLaw_vec N

theorem gaussianHermitianLaw_diagonal {N : ℕ} (i : Fin N) :
    (gaussianHermitianLaw N).map (fun A => (A.val i i).re) = gaussianReal 0 1 := by
  have hm : Measurable (fun A : Hermitian N => (A.val i i).re) :=
    Complex.continuous_re.measurable.comp ((measurable_pi_apply i).comp
      ((measurable_pi_apply i).comp measurable_subtype_coe))
  rw [gaussianHermitianLaw, Measure.map_map hm (measurable_hermitianPart N)]
  have he : (fun A : Hermitian N => (A.val i i).re) ∘ hermitianPart =
      Complex.re ∘ (fun A : Matrix (Fin N) (Fin N) ℂ => A i i) := by
    funext A
    simp [hermitianPart, Matrix.star_apply, Complex.mul_re]
    ring
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), isotropicGaussianMatrixLaw_entry,
    stdGaussian_complex_re]

theorem gaussianHermitianLaw_offDiagonal {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    (gaussianHermitianLaw N).map (fun A => A.val i j) = standardComplexGaussian := by
  have hm : Measurable (fun A : Hermitian N => A.val i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_subtype_coe)
  rw [gaussianHermitianLaw, Measure.map_map hm (measurable_hermitianPart N)]
  have hne : (j, i) ≠ (i, j) := by
    intro h
    exact hij (congrArg Prod.snd h)
  have hind := (isotropicGaussianMatrixLaw_entries_independent N).indepFun hne
  have hp : (isotropicGaussianMatrixLaw N).map
      (fun A => (A i j, A j i)) = (stdGaussian ℂ).prod (stdGaussian ℂ) := by
    rw [hind.map_prod_eq_prod_map_map (measurable_matrixEntry i j).aemeasurable
      (measurable_matrixEntry j i).aemeasurable,
      isotropicGaussianMatrixLaw_entry, isotropicGaussianMatrixLaw_entry]
  have he : (fun A : Hermitian N => A.val i j) ∘ hermitianPart =
      (fun p : ℂ × ℂ => (2 : ℝ)⁻¹ • (p.1 + star p.2)) ∘
        (fun A : Matrix (Fin N) (Fin N) ℂ => (A i j, A j i)) := by
    funext A
    simp [hermitianPart, Matrix.star_apply, Complex.real_smul]
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), hp, stdGaussian_complex_average]

end OV.MatrixModel


end WeylSourcePart17

/-! Source section: `OV/IndependentBlocks.lean`. -/

/-! # Grouping independent coordinates into independent blocks -/

@[expose] public section WeylSourcePart18

open MeasureTheory ProbabilityTheory

namespace OV.Series

/-- The converse grouping operation to Mathlib's `iIndepFun_uncurry`.
This is used to group the (i,j) and (j,i) Gaussian entries when constructing
independent upper-triangular Hermitian coordinates. -/
theorem iIndepFun_curry {I Ω S : Type*} {J : I → Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (i : I) → J i → Ω → S) (hm : ∀ i j, Measurable (X i j))
    (hi : iIndepFun (fun (p : (i : I) × J i) s => X p.1 p.2 s) μ) :
    iIndepFun (fun i s j => X i j s) μ := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => Measurable.of_eval (hm i))).mpr
  have ht := hi.map_fun_eq_infinitePi_map (fun (p : (i : I) × J i) => hm p.1 p.2)
  have he : μ.map (fun s i j => X i j s) =
      (μ.map (fun s (p : (i : I) × J i) => X p.1 p.2 s)).map
        (MeasurableEquiv.piCurry (fun _ _ => S)) := by
    rw [Measure.map_map (MeasurableEquiv.piCurry _).measurable
      (Measurable.of_eval (fun p => hm p.1 p.2))]
    rfl
  rw [he, ht, Measure.infinitePi_map_piCurry (fun i j => μ.map (X i j))]
  congr 1
  funext i
  have hfix : iIndepFun (X i) μ :=
    hi.precomp (g := Sigma.mk i) sigma_mk_injective
  exact (hfix.map_fun_eq_infinitePi_map (hm i)).symm

end OV.Series


end WeylSourcePart18

/-! Source section: `OV/UpperGaussianIndependence.lean`. -/

/-! # Independence of upper-triangular Hermitian Gaussian entries -/

@[expose] public section WeylSourcePart19

open Matrix MeasureTheory ProbabilityTheory

namespace OV.MatrixModel

abbrev UpperIndex (N : ℕ) := {p : Fin N × Fin N // p.1 ≤ p.2}
abbrev RawBlock {N : ℕ} (p : UpperIndex N) :=
  {q : Fin N × Fin N // q = p.val ∨ q = p.val.swap}

theorem upperIndex_eq_of_swap {N : ℕ} (p q : UpperIndex N)
    (h : p.val = q.val ∨ p.val = q.val.swap) : p = q := by
  apply Subtype.ext
  rcases h with h | h
  · exact h
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have hp := p.property
    have hq := q.property
    apply Prod.ext <;> dsimp at h1 h2 ⊢ <;> omega

theorem rawBlock_injective (N : ℕ) :
    Function.Injective (fun p : (p : UpperIndex N) × RawBlock p => p.2.val) := by
  rintro ⟨p, x⟩ ⟨q, y⟩ h
  have hpq : p.val = q.val ∨ p.val = q.val.swap := by
    rcases x.property with hx | hx <;> rcases y.property with hy | hy
    · exact Or.inl (hx.symm.trans (h.trans hy))
    · exact Or.inr (hx.symm.trans (h.trans hy))
    · have hh := congrArg Prod.swap (hx.symm.trans (h.trans hy))
      exact Or.inr (by simpa using hh)
    · have hh := congrArg Prod.swap (hx.symm.trans (h.trans hy))
      exact Or.inl (by simpa using hh)
  have he := upperIndex_eq_of_swap p q hpq
  subst q
  have hxy : x = y := Subtype.ext h
  subst y
  rfl

theorem gaussianHermitian_upper_raw_independent (N : ℕ) :
    iIndepFun (fun (p : UpperIndex N) (A : Matrix (Fin N) (Fin N) ℂ) =>
      (hermitianPart A).val p.val.1 p.val.2) (isotropicGaussianMatrixLaw N) := by
  let X : (p : UpperIndex N) → RawBlock p → Matrix (Fin N) (Fin N) ℂ → ℂ :=
    fun _ q A => A q.val.2 q.val.1
  have hx : iIndepFun (fun (p : (p : UpperIndex N) × RawBlock p) A => X p.1 p.2 A)
      (isotropicGaussianMatrixLaw N) :=
    (isotropicGaussianMatrixLaw_entries_independent N).precomp (rawBlock_injective N)
  have hgroup := OV.Series.iIndepFun_curry (isotropicGaussianMatrixLaw N) X
    (fun _ q => measurable_matrixEntry q.val.2 q.val.1) hx
  let f : (p : UpperIndex N) → (RawBlock p → ℂ) → ℂ := fun p v =>
    (2 : ℝ)⁻¹ • (v ⟨p.val.swap, Or.inr rfl⟩ + star (v ⟨p.val, Or.inl rfl⟩))
  have hf (p : UpperIndex N) : Measurable (f p) := by dsimp [f]; fun_prop
  have hc := hgroup.comp f hf
  have he : (fun p => f p ∘ (fun A q => X p q A)) =
      (fun (p : UpperIndex N) (A : Matrix (Fin N) (Fin N) ℂ) =>
        (hermitianPart A).val p.val.1 p.val.2) := by
    funext p A
    simp [f, X, hermitianPart, Matrix.star_apply, Complex.real_smul]
  rw [he] at hc
  exact hc

theorem gaussianHermitian_upper_independent (N : ℕ) :
    iIndepFun (fun (p : UpperIndex N) (A : Hermitian N) => A.val p.val.1 p.val.2)
      (gaussianHermitianLaw N) := by
  let F : UpperIndex N → Hermitian N → ℂ := fun p A => A.val p.val.1 p.val.2
  have hm (p : UpperIndex N) : Measurable (F p) :=
    (measurable_matrixEntry p.val.1 p.val.2).comp measurable_subtype_coe
  apply (iIndepFun_iff_map_fun_eq_pi_map (f := F) (fun p => (hm p).aemeasurable)).mpr
  change (gaussianHermitianLaw N).map (fun A p => F p A) = _
  rw [gaussianHermitianLaw, Measure.map_map (Measurable.of_eval hm) (measurable_hermitianPart N)]
  have hi := (gaussianHermitian_upper_raw_independent N).map_fun_eq_pi_map
    (fun (p : UpperIndex N) => ((measurable_matrixEntry p.val.1 p.val.2).comp
      (measurable_subtype_coe.comp (measurable_hermitianPart N))).aemeasurable)
  change (isotropicGaussianMatrixLaw N).map
    (fun (A : Matrix (Fin N) (Fin N) ℂ) (p : UpperIndex N) =>
      (hermitianPart A).val p.val.1 p.val.2) = _ at hi
  change (isotropicGaussianMatrixLaw N).map
    (fun (A : Matrix (Fin N) (Fin N) ℂ) (p : UpperIndex N) =>
      (hermitianPart A).val p.val.1 p.val.2) =
    Measure.pi (fun p : UpperIndex N =>
      ((isotropicGaussianMatrixLaw N).map hermitianPart).map (F p))
  rw [hi]
  congr 1
  funext p
  rw [Measure.map_map (hm p) (measurable_hermitianPart N)]
  rfl

end OV.MatrixModel


end WeylSourcePart19

/-! Source section: `OV/GUEModel.lean`. -/

/-! # The Gaussian Unitary Ensemble coordinates in equation (8)

Diagonal coordinates are real N(0,1), upper triangular coordinates are standard
complex Gaussians with E|z|^2=1, and lower coordinates are their conjugates.
All coordinates used in this construction are independent.
-/

@[expose] public section WeylSourcePart20

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace OV.MatrixModel

abbrev GUECoordinates := (ℕ → ℝ) × (ℕ × ℕ → ℂ)

def gueFromCoordinates (s : GUECoordinates) : InfiniteHermitian :=
  ⟨fun i j => if i = j then (s.1 i : ℂ) else if i < j then s.2 (i, j) else star (s.2 (j, i)), by
    apply Matrix.IsHermitian.ext
    intro i j
    by_cases he : i = j
    · subst j
      simp only [ite_true]
      simp
    · rcases lt_or_gt_of_ne he with h | h
      · simp [he, Ne.symm he, h, not_lt.mpr h.le]
      · simp [he, Ne.symm he, h, not_lt.mpr h.le]⟩

theorem measurable_gueFromCoordinates : Measurable gueFromCoordinates := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  dsimp [gueFromCoordinates]
  split_ifs <;> fun_prop

noncomputable def gueCoordinatesLaw : Measure GUECoordinates :=
  (Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)).prod
    (Measure.infinitePi (fun _ : ℕ × ℕ => standardComplexGaussian))

instance gueCoordinatesLaw_probability : IsProbabilityMeasure gueCoordinatesLaw := by
  unfold gueCoordinatesLaw
  infer_instance

noncomputable def gueLaw : Measure InfiniteHermitian :=
  gueCoordinatesLaw.map gueFromCoordinates

instance gueLaw_probability : IsProbabilityMeasure gueLaw := by
  unfold gueLaw
  infer_instance

theorem gueCoordinatesLaw_diagonal_map (i : ℕ) :
    gueCoordinatesLaw.map (fun s => s.1 i) = gaussianReal 0 1 := by
  have he : (fun s : GUECoordinates => s.1 i) = (fun v : ℕ → ℝ => v i) ∘ Prod.fst := rfl
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), gueCoordinatesLaw,
    Measure.map_fst_prod]
  simp only [measure_univ, one_smul]
  exact Measure.infinitePi_map_eval _ i

theorem gueCoordinatesLaw_upper_map (i j : ℕ) :
    gueCoordinatesLaw.map (fun s => s.2 (i, j)) = standardComplexGaussian := by
  have he : (fun s : GUECoordinates => s.2 (i, j)) =
      (fun v : ℕ × ℕ → ℂ => v (i, j)) ∘ Prod.snd := rfl
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), gueCoordinatesLaw,
    Measure.map_snd_prod]
  simp only [measure_univ, one_smul]
  exact Measure.infinitePi_map_eval _ (i, j)

theorem gueLaw_diagonal_map (i : ℕ) :
    gueLaw.map (fun A => (A.val i i).re) = gaussianReal 0 1 := by
  have hm : Measurable (fun A : InfiniteHermitian => (A.val i i).re) :=
    Complex.continuous_re.measurable.comp ((measurable_pi_apply i).comp
      ((measurable_pi_apply i).comp measurable_subtype_coe))
  rw [gueLaw, Measure.map_map hm measurable_gueFromCoordinates]
  convert gueCoordinatesLaw_diagonal_map i using 1
  congr 1
  funext s
  simp [gueFromCoordinates]

theorem gueLaw_upper_map {i j : ℕ} (hij : i < j) :
    gueLaw.map (fun A => A.val i j) = standardComplexGaussian := by
  have hm : Measurable (fun A : InfiniteHermitian => A.val i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_subtype_coe)
  rw [gueLaw, Measure.map_map hm measurable_gueFromCoordinates]
  convert gueCoordinatesLaw_upper_map i j using 1
  congr 1
  funext s
  simp [gueFromCoordinates, hij, hij.ne]


end OV.MatrixModel

end WeylSourcePart20

/-! Source section: `OV/GUEIdentification.lean`. -/

/-! # Identifying Gaussian Hermitian and coordinate GUE laws -/

@[expose] public section WeylSourcePart21

open Matrix MeasureTheory ProbabilityTheory

namespace OV.MatrixModel

def upperCoordinates {N : ℕ} (A : Hermitian N) (p : UpperIndex N) : ℂ := A.val p.val.1 p.val.2

theorem measurable_upperCoordinates (N : ℕ) : Measurable (@upperCoordinates N) :=
  Measurable.of_eval (fun p => (measurable_matrixEntry p.val.1 p.val.2).comp measurable_subtype_coe)

theorem upperCoordinates_injective (N : ℕ) : Function.Injective (@upperCoordinates N) := by
  intro A B h
  apply Subtype.ext
  ext i j
  by_cases hij : i ≤ j
  · exact congrFun h ⟨(i, j), hij⟩
  · have hji : j ≤ i := le_of_not_ge hij
    have he := congrFun h ⟨(j, i), hji⟩
    change A.val j i = B.val j i at he
    rw [← A.property.apply i j, ← B.property.apply i j, he]

theorem eq_of_upper_independent {N : ℕ} (μ ν : Measure (Hermitian N))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : iIndepFun (fun p A => upperCoordinates A p) μ)
    (hν : iIndepFun (fun p A => upperCoordinates A p) ν)
    (he : ∀ p, μ.map (fun A => upperCoordinates A p) = ν.map (fun A => upperCoordinates A p)) : μ = ν := by
  apply ((measurable_upperCoordinates N).measurableEmbedding (upperCoordinates_injective N)).map_injective
  have hm (p : UpperIndex N) : Measurable (fun A : Hermitian N => upperCoordinates A p) :=
    (measurable_pi_apply p).comp (measurable_upperCoordinates N)
  change μ.map (fun A p => upperCoordinates A p) = ν.map (fun A p => upperCoordinates A p)
  rw [hμ.map_fun_eq_pi_map (fun p => (hm p).aemeasurable),
    hν.map_fun_eq_pi_map (fun p => (hm p).aemeasurable)]
  simp_rw [he]

noncomputable def diagonalSamplingIndex {N : ℕ} (p : UpperIndex N) : ℕ :=
  if p.val.1 = p.val.2 then p.val.1.val else N + (Fintype.equivFin (UpperIndex N) p).val

theorem diagonalSamplingIndex_injective (N : ℕ) : Function.Injective (@diagonalSamplingIndex N) := by
  intro p q h
  unfold diagonalSamplingIndex at h
  split_ifs at h with hp hq hq
  · apply Subtype.ext
    apply Prod.ext
    · exact Fin.ext h
    · exact hp.symm.trans ((Fin.ext h).trans hq)
  · have hlt := p.val.1.isLt
    omega
  · have hlt := q.val.1.isLt
    omega
  · exact (Fintype.equivFin (UpperIndex N)).injective (Fin.ext (Nat.add_left_cancel h))

theorem upperNatPair_injective (N : ℕ) :
    Function.Injective (fun p : UpperIndex N => (p.val.1.val, p.val.2.val)) := by
  intro p q h
  apply Subtype.ext
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

theorem infinitePi_injective_coordinates {I J S : Type*} [Fintype J] [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] (f : J → I) (hf : Function.Injective f) :
    (Measure.infinitePi (fun _ : I => μ)).map (fun s j => s (f j)) = Measure.pi (fun _ : J => μ) := by
  have hi : iIndepFun (fun j (s : I → S) => s (f j)) (Measure.infinitePi (fun _ : I => μ)) :=
    (iIndepFun_infinitePi (fun _ : I => measurable_id)).precomp (g := f) hf
  have he := hi.map_fun_eq_pi_map (fun j => (measurable_pi_apply (f j)).aemeasurable)
  simpa only [Measure.infinitePi_map_eval] using he

theorem gueCoordinatesLaw_finiteVectors (N : ℕ) :
    gueCoordinatesLaw.map (fun s =>
      ((fun p : UpperIndex N => s.1 (diagonalSamplingIndex p)),
       (fun p : UpperIndex N => s.2 (p.val.1.val, p.val.2.val)))) =
      (Measure.pi (fun _ : UpperIndex N => gaussianReal 0 1)).prod
        (Measure.pi (fun _ : UpperIndex N => standardComplexGaussian)) := by
  rw [← infinitePi_injective_coordinates (gaussianReal 0 1)
    diagonalSamplingIndex (diagonalSamplingIndex_injective N),
    ← infinitePi_injective_coordinates standardComplexGaussian
      (fun p : UpperIndex N => (p.val.1.val, p.val.2.val)) (upperNatPair_injective N)]
  have hR : Measurable (fun (s : ℕ → ℝ) (p : UpperIndex N) => s (diagonalSamplingIndex p)) := by fun_prop
  have hC : Measurable (fun (s : ℕ × ℕ → ℂ) (p : UpperIndex N) => s (p.val.1.val, p.val.2.val)) := by fun_prop
  exact (Measure.map_prod_map _ _ hR hC).symm

def selectUpperCoordinates {N : ℕ} (p : UpperIndex N) (v : ℝ × ℂ) : ℂ :=
  if p.val.1 = p.val.2 then (v.1 : ℂ) else v.2

theorem measurable_selectUpperCoordinates {N : ℕ} (p : UpperIndex N) :
    Measurable (selectUpperCoordinates p) := by
  change Measurable (fun v : ℝ × ℂ => if p.val.1 = p.val.2 then (v.1 : ℂ) else v.2)
  split_ifs <;> fun_prop

theorem gueLaw_corner_upper_joint (N : ℕ) :
    (gueLaw.map (corner N)).map upperCoordinates = Measure.pi
      (fun p : UpperIndex N => ((gaussianReal 0 1).prod standardComplexGaussian).map (selectUpperCoordinates p)) := by
  have hm := (measurable_upperCoordinates N).comp (measurable_corner N)
  rw [gueLaw, Measure.map_map (measurable_corner N) measurable_gueFromCoordinates,
    Measure.map_map (measurable_upperCoordinates N) ((measurable_corner N).comp measurable_gueFromCoordinates)]
  let V : GUECoordinates → (UpperIndex N → ℝ) × (UpperIndex N → ℂ) := fun s =>
    ((fun p => s.1 (diagonalSamplingIndex p)), (fun p => s.2 (p.val.1.val, p.val.2.val)))
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℂ (UpperIndex N)
  let g : (UpperIndex N → ℝ × ℂ) → UpperIndex N → ℂ :=
    fun s p => selectUpperCoordinates p (s p)
  have he : upperCoordinates ∘ (corner N ∘ gueFromCoordinates) = g ∘ e.symm ∘ V := by
    funext s p
    change (gueFromCoordinates s).val p.val.1.val p.val.2.val =
      selectUpperCoordinates p (s.1 (diagonalSamplingIndex p), s.2 (p.val.1.val, p.val.2.val))
    by_cases hp : p.val.1 = p.val.2
    · simp [gueFromCoordinates, selectUpperCoordinates, diagonalSamplingIndex, hp]
    · have hlt : p.val.1.val < p.val.2.val := p.property.lt_of_ne hp
      simp [gueFromCoordinates, selectUpperCoordinates, hp, hlt, hlt.ne]
  rw [he, ← Measure.map_map (by dsimp [g]; exact Measurable.of_eval (fun p => by
      dsimp [selectUpperCoordinates]; split_ifs <;> fun_prop))
    (e.symm.measurable.comp (by dsimp [V]; fun_prop)),
    ← Measure.map_map e.symm.measurable (by dsimp [V]; fun_prop),
    gueCoordinatesLaw_finiteVectors]
  rw [(measurePreserving_arrowProdEquivProdArrow ℝ ℂ (UpperIndex N)
    (fun _ => gaussianReal 0 1) (fun _ => standardComplexGaussian)).symm.map_eq]
  exact Measure.pi_map_pi
    (μ := fun _ : UpperIndex N => (gaussianReal 0 1).prod standardComplexGaussian)
    (f := fun p => selectUpperCoordinates p)
    (fun p => (measurable_selectUpperCoordinates p).aemeasurable)

theorem gaussianHermitianLaw_diagonal_complex {N : ℕ} (i : Fin N) :
    (gaussianHermitianLaw N).map (fun A => A.val i i) =
      (gaussianReal 0 1).map Complex.ofReal := by
  have he : (fun A : Hermitian N => A.val i i) =
      Complex.ofReal ∘ (fun A : Hermitian N => (A.val i i).re) := by
    funext A
    apply Complex.ext
    · rfl
    · have hh := congrArg Complex.im (A.property.apply i i)
      change -(A.val i i).im = (A.val i i).im at hh
      change (A.val i i).im = 0
      linarith
  have hm : Measurable (fun A : Hermitian N => (A.val i i).re) :=
    Complex.continuous_re.measurable.comp ((measurable_matrixEntry i i).comp measurable_subtype_coe)
  rw [he, ← Measure.map_map (by fun_prop) hm, gaussianHermitianLaw_diagonal]

theorem selectUpperCoordinates_map {N : ℕ} (p : UpperIndex N) :
    ((gaussianReal 0 1).prod standardComplexGaussian).map (selectUpperCoordinates p) =
      if p.val.1 = p.val.2 then (gaussianReal 0 1).map Complex.ofReal else standardComplexGaussian := by
  change Measure.map (fun v : ℝ × ℂ => if p.val.1 = p.val.2 then (v.1 : ℂ) else v.2) _ = _
  by_cases hp : p.val.1 = p.val.2
  · simp only [hp, ite_true]
    change Measure.map (Complex.ofReal ∘ (Prod.fst : ℝ × ℂ → ℝ)) _ = _
    rw [← Measure.map_map (by fun_prop) measurable_fst]
    simp
  · simp [hp]

theorem gaussianHermitianLaw_upper_joint (N : ℕ) :
    (gaussianHermitianLaw N).map upperCoordinates = Measure.pi
      (fun p : UpperIndex N => ((gaussianReal 0 1).prod standardComplexGaussian).map (selectUpperCoordinates p)) := by
  have hm (p : UpperIndex N) : Measurable (fun A : Hermitian N => A.val p.val.1 p.val.2) :=
    (measurable_matrixEntry p.val.1 p.val.2).comp measurable_subtype_coe
  have he := (gaussianHermitian_upper_independent N).map_fun_eq_pi_map
    (fun (p : UpperIndex N) => (hm p).aemeasurable)
  change (gaussianHermitianLaw N).map upperCoordinates = _ at he
  rw [he]
  congr 1
  funext p
  rw [selectUpperCoordinates_map]
  by_cases hp : p.val.1 = p.val.2
  · simp only [hp, ite_true]
    exact gaussianHermitianLaw_diagonal_complex p.val.2
  · simp only [hp, ite_false]
    exact gaussianHermitianLaw_offDiagonal p.val.1 p.val.2 hp

/-- The independent coordinate construction and the invariant isotropic
Gaussian construction give exactly the same finite GUE law. -/
theorem gueLaw_corner_eq_gaussianHermitianLaw (N : ℕ) :
    gueLaw.map (corner N) = gaussianHermitianLaw N := by
  apply ((measurable_upperCoordinates N).measurableEmbedding (upperCoordinates_injective N)).map_injective
  rw [gueLaw_corner_upper_joint, gaussianHermitianLaw_upper_joint]


end OV.MatrixModel

end WeylSourcePart21

/-! Source section: `OV/HermitianGaussianEntryLaw.lean`. -/

/-! # Finite GUE law in genuine independent-entry coordinates -/

@[expose] public section WeylSourcePart22

open Matrix MeasureTheory ProbabilityTheory

namespace OV.MatrixModel

noncomputable def gaussianEntryLaw (N : ℕ) : Measure (HermitianEntryCoordinates N) :=
  (Measure.pi (fun _ : Fin N => gaussianReal 0 1)).prod
    (Measure.pi (fun _ : StrictUpperIndex N => standardComplexGaussian))

instance gaussianEntryLaw_probability (N : ℕ) : IsProbabilityMeasure (gaussianEntryLaw N) := by
  unfold gaussianEntryLaw
  infer_instance

theorem strictUpperNatPair_injective (N : ℕ) :
    Function.Injective (fun p : StrictUpperIndex N => (p.val.1.val, p.val.2.val)) := by
  intro p q he
  apply Subtype.ext
  exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))

theorem gueCoordinatesLaw_entryVectors (N : ℕ) :
    gueCoordinatesLaw.map (fun s => ((fun i : Fin N => s.1 i.val),
      (fun p : StrictUpperIndex N => s.2 (p.val.1.val, p.val.2.val)))) = gaussianEntryLaw N := by
  rw [gaussianEntryLaw, ← infinitePi_injective_coordinates (gaussianReal 0 1)
    Fin.val Fin.val_injective,
    ← infinitePi_injective_coordinates standardComplexGaussian _ (strictUpperNatPair_injective N)]
  have hR : Measurable (fun (s : ℕ → ℝ) (i : Fin N) => s i.val) := by fun_prop
  have hC : Measurable (fun (s : ℕ × ℕ → ℂ) (p : StrictUpperIndex N) => s (p.val.1.val, p.val.2.val)) := by fun_prop
  exact (Measure.map_prod_map _ _ hR hC).symm

/-- The real diagonal and complex strict upper coordinates are jointly
independent with the exact variances fixed earlier for the paper. -/
theorem gaussianHermitianLaw_entryCoordinates (N : ℕ) :
    (gaussianHermitianLaw N).map entryCoordinates = gaussianEntryLaw N := by
  rw [← gueLaw_corner_eq_gaussianHermitianLaw N, gueLaw,
    Measure.map_map (measurable_corner N) measurable_gueFromCoordinates,
    Measure.map_map (continuous_entryCoordinates N).measurable
      ((measurable_corner N).comp measurable_gueFromCoordinates)]
  have he : entryCoordinates ∘ (corner N ∘ gueFromCoordinates) =
      fun s : GUECoordinates => ((fun i : Fin N => s.1 i.val),
        (fun p : StrictUpperIndex N => s.2 (p.val.1.val, p.val.2.val))) := by
    funext s
    apply Prod.ext
    · funext i
      change ((gueFromCoordinates s).val i.val i.val).re = _
      simp [gueFromCoordinates]
    · funext p
      have hlt : p.val.1.val < p.val.2.val := p.property
      change (gueFromCoordinates s).val p.val.1.val p.val.2.val = _
      simp [gueFromCoordinates, hlt, hlt.ne]
  rw [he, gueCoordinatesLaw_entryVectors]

theorem gaussianEntryLaw_map_fromEntryCoordinates (N : ℕ) :
    (gaussianEntryLaw N).map fromEntryCoordinates = gaussianHermitianLaw N := by
  rw [← gaussianHermitianLaw_entryCoordinates N,
    Measure.map_map (continuous_fromEntryCoordinates N).measurable (continuous_entryCoordinates N).measurable]
  have he : fromEntryCoordinates ∘ entryCoordinates = (id : Hermitian N → _) :=
    funext fromEntryCoordinates_entryCoordinates
  rw [he, Measure.map_id]

end OV.MatrixModel


end WeylSourcePart22

/-! Source section: `OV/FiniteProductDensity.lean`. -/

/-! # Finite products of nonnegative integrable Lebesgue densities -/

@[expose] public section WeylSourcePart23

open MeasureTheory Set Finset
open scoped ENNReal

namespace OV

theorem finiteProduct_withDensity {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ)
    (hf : ∀ i, Integrable (f i)) (hn : ∀ i x, 0 ≤ f i x) :
    Measure.pi (fun i => (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f i x))) =
      (volume : Measure (ι → ℝ)).withDensity (fun x => ENNReal.ofReal (∏ i, f i (x i))) := by
  have : ∀ i, IsFiniteMeasure ((volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f i x))) :=
    fun i => ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (hn i))).mp (hf i).hasFiniteIntegral⟩
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hr : (volume : Measure (ι → ℝ)).restrict (Set.pi univ s) =
      Measure.pi (fun i => (volume : Measure ℝ).restrict (s i)) := by
    change (Measure.pi (fun _ : ι => (volume : Measure ℝ))).restrict (Set.pi univ s) = _
    exact Measure.restrict_pi_pi (fun _ : ι => (volume : Measure ℝ)) s
  have hi : Integrable (fun x : ι → ℝ => ∏ i, f i (x i))
      ((volume : Measure (ι → ℝ)).restrict (Set.pi univ s)) := by
    rw [hr]
    exact Integrable.fintype_prod (fun i => (hf i).restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun x => Finset.prod_nonneg (fun i _ => hn i (x i)))),
    hr, integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hn i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal (hf i).restrict (Filter.Eventually.of_forall (hn i))

end OV


end WeylSourcePart23

/-! Source section: `OV/FinitePiDensity.lean`. -/

/-! # Finite products of scalar densities over general reference measures -/

@[expose] public section WeylSourcePart24

open MeasureTheory Set Finset
open scoped ENNReal

namespace OV

theorem finitePi_withDensity {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, SigmaFinite (μ i)] (f : ι → α → ℝ)
    (hf : ∀ i, Integrable (f i) (μ i)) (hn : ∀ i x, 0 ≤ f i x) :
    Measure.pi (fun i => (μ i).withDensity (fun x => ENNReal.ofReal (f i x))) =
      (Measure.pi μ).withDensity (fun x => ENNReal.ofReal (∏ i, f i (x i))) := by
  have : ∀ i, IsFiniteMeasure ((μ i).withDensity (fun x => ENNReal.ofReal (f i x))) :=
    fun i => ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (hn i))).mp (hf i).hasFiniteIntegral⟩
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi μ s]
  have hi : Integrable (fun x : ι → α => ∏ i, f i (x i))
      (Measure.pi (fun i => (μ i).restrict (s i))) :=
    Integrable.fintype_prod (fun i => (hf i).restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun x => Finset.prod_nonneg (fun i _ => hn i (x i)))),
    integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hn i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal (hf i).restrict (Filter.Eventually.of_forall (hn i))

end OV


end WeylSourcePart24

/-! Source section: `OV/StandardComplexDensity.lean`. -/

/-! # Standard complex Gaussian density with planar Lebesgue normalization -/

@[expose] public section WeylSourcePart25

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OV.MatrixModel

noncomputable def standardComplexPDFReal (z : ℂ) : ℝ := Real.pi⁻¹ * Real.exp (-‖z‖^2)

theorem standardComplexPDFReal_pos (z : ℂ) : 0 < standardComplexPDFReal z :=
  mul_pos (inv_pos.mpr Real.pi_pos) (Real.exp_pos _)

theorem measurable_standardComplexPDFReal : Measurable standardComplexPDFReal := by
  unfold standardComplexPDFReal
  fun_prop

theorem standardComplexGaussian_density : standardComplexGaussian =
    (volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (standardComplexPDFReal z)) := by
  have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  let e : ℂ ≃ᵐ ℂ := (Homeomorph.smul (isUnit_iff_ne_zero.mpr (inv_ne_zero hsq.ne')).unit).toMeasurableEquiv
  have he (z : ℂ) : e z = (Real.sqrt 2)⁻¹ • z := rfl
  have hi (z : ℂ) : e.symm z = Real.sqrt 2 • z := by
    apply e.injective
    rw [e.apply_symm_apply, he, smul_smul, inv_mul_cancel₀ hsq.ne', one_smul]
  have hv : (volume : Measure ℂ).map e = (2 : ℝ≥0∞) • volume := by
    change (volume : Measure ℂ).map (fun z => (Real.sqrt 2)⁻¹ • z) = _
    rw [Measure.map_addHaar_smul _ (inv_ne_zero hsq.ne'), Complex.finrank_real_complex]
    have hp : |((Real.sqrt 2)⁻¹)^2| = (2 : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (by norm_num), abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]
    rw [abs_inv, hp]
    norm_num
  have hf : Measurable complexGaussianPDF := by unfold complexGaussianPDF; fun_prop
  rw [standardComplexGaussian, stdGaussian_complex_density]
  change ((volume : Measure ℂ).withDensity complexGaussianPDF).map e = _
  rw [map_withDensity_equiv _ e hf, hv, withDensity_smul_measure,
    ← withDensity_smul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
  apply withDensity_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  change (2 : ℝ≥0∞) * complexGaussianPDF (e.symm z) = _
  rw [hi, complexGaussianPDF]
  have ht : ‖Real.sqrt 2 • z‖^2 = 2 * ‖z‖^2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsq, mul_pow, Real.sq_sqrt (by norm_num)]
  rw [ht]
  have htwo : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
  rw [htwo, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  unfold standardComplexPDFReal
  have hexp : -(2 * ‖z‖^2) / 2 = -‖z‖^2 := by ring
  rw [hexp]
  field_simp

theorem integrable_standardComplexPDFReal : Integrable standardComplexPDFReal := by
  have he : ∫⁻ z : ℂ, ENNReal.ofReal (standardComplexPDFReal z) = 1 := by
    rw [← Measure.restrict_univ (μ := (volume : Measure ℂ))]
    rw [← withDensity_apply _ MeasurableSet.univ, ← standardComplexGaussian_density]
    simp
  exact ⟨measurable_standardComplexPDFReal.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun z => (standardComplexPDFReal_pos z).le))).mpr
      (by rw [he]; exact ENNReal.one_lt_top)⟩

end OV.MatrixModel


end WeylSourcePart25

/-! Source section: `OV/HermitianQuadraticEnergy.lean`. -/

/-! # The coordinate quadratic form is trace(A^2)

The off-diagonal factor two is essential for both the GUE density and the
normalization of independent-entry Lebesgue measure.
-/

@[expose] public section WeylSourcePart26

open Matrix Finset

namespace OV.MatrixModel

noncomputable def hermitianEnergy {N : ℕ} (A : Hermitian N) : ℝ := (A.val * A.val).trace.re

theorem hermitianEnergy_eq_sum {N : ℕ} (A : Hermitian N) :
    hermitianEnergy A = ∑ i, ∑ j, Complex.normSq (A.val i j) := by
  unfold hermitianEnergy Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← A.property.apply j i]
  simp [Complex.mul_conj]

theorem sum_symmetric_matrix {N : ℕ} (f : Fin N → Fin N → ℝ) (hf : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = (∑ i, f i i) + 2 * ∑ p : StrictUpperIndex N, f p.val.1 p.val.2 := by
  have hs (i j : Fin N) : f i j =
      (if i = j then f i j else 0) + (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    by_cases he : i = j
    · subst j; simp
    · by_cases hij : i < j
      · simp [he, hij, not_lt_of_ge hij.le]
      · have hji : j < i := by omega
        simp [he, hij, hji]
  have hu : (∑ i : Fin N, ∑ j : Fin N, if i < j then f i j else 0) =
      ∑ p : StrictUpperIndex N, f p.val.1 p.val.2 := by
    rw [← Fintype.sum_prod_type (fun p : Fin N × Fin N => if p.1 < p.2 then f p.1 p.2 else 0)]
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by intro p; simp) (fun p : Fin N × Fin N => f p.1 p.2)
  have hl : (∑ i : Fin N, ∑ j : Fin N, if j < i then f i j else 0) =
      ∑ i : Fin N, ∑ j : Fin N, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hf j i]
  calc
    _ = ∑ i : Fin N, ∑ j : Fin N,
      ((if i = j then f i j else 0) + (if i < j then f i j else 0) + (if j < i then f i j else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_congr rfl (fun j _ => hs i j)
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [hl, hu]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring

theorem hermitianEnergy_eq_entryCoordinates {N : ℕ} (A : Hermitian N) :
    hermitianEnergy A = (∑ i, (A.val i i).re^2) +
      2 * ∑ p : StrictUpperIndex N, ‖A.val p.val.1 p.val.2‖^2 := by
  rw [hermitianEnergy_eq_sum, sum_symmetric_matrix]
  · congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [← hermitian_diagonal_real A i, Complex.normSq_ofReal]
      simp [pow_two]
    · simp only [Complex.normSq_eq_norm_sq]
  · intro i j
    have he : starRingEnd ℂ (A.val i j) = A.val j i := A.property.apply j i
    exact (Complex.normSq_conj (A.val i j)).symm.trans (congrArg Complex.normSq he)

theorem hermitianEnergy_conjugate {N : ℕ} (U : UnitaryMatrix N) (A : Hermitian N) :
    hermitianEnergy (conjugate U A) = hermitianEnergy A := by
  have hU : star (U : Matrix (Fin N) (Fin N) ℂ) * U = 1 := Unitary.coe_star_mul_self U
  have he : (conjugate U A).val * (conjugate U A).val =
      (U : Matrix (Fin N) (Fin N) ℂ) * (A.val * A.val) * star (U : Matrix (Fin N) (Fin N) ℂ) := by
    change (U.val * A.val * star U.val) * (U.val * A.val * star U.val) = _
    calc
      _ = U.val * A.val * (star U.val * U.val) * A.val * star U.val := by simp only [mul_assoc]
      _ = _ := by rw [hU]; simp [mul_assoc]
  unfold hermitianEnergy
  rw [he, Matrix.trace_mul_cycle, hU, one_mul]

end OV.MatrixModel


end WeylSourcePart26

/-! Source section: `OV/HermitianGaussianDensity.lean`. -/

/-! # Exact GUE density relative to independent-entry Hermitian Lebesgue measure -/

@[expose] public section WeylSourcePart27

open Matrix MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace OV.MatrixModel

noncomputable def gaussianEntryPDF {N : ℕ} (c : HermitianEntryCoordinates N) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (c.1 i)) *
    ENNReal.ofReal (∏ p, standardComplexPDFReal (c.2 p))

theorem measurable_gaussianEntryPDF (N : ℕ) : Measurable (@gaussianEntryPDF N) := by
  unfold gaussianEntryPDF standardComplexPDFReal
  fun_prop

theorem gaussianEntryLaw_density (N : ℕ) :
    gaussianEntryLaw N = (hermitianEntryVolume N).withDensity gaussianEntryPDF := by
  have hR : Measure.pi (fun _ : Fin N => gaussianReal 0 1) =
      (volume : Measure (Fin N → ℝ)).withDensity
        (fun c => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (c i))) := by
    calc
      _ = Measure.pi (fun _ : Fin N => (volume : Measure ℝ).withDensity
          (fun t => ENNReal.ofReal (gaussianPDFReal 0 1 t))) := by
        congr 1
        funext i
        rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0), gaussianPDF_def]
      _ = _ := OV.finitePi_withDensity (fun _ => volume) (fun _ : Fin N => gaussianPDFReal 0 1)
        (fun _ => integrable_gaussianPDFReal 0 1) (fun _ => gaussianPDFReal_nonneg 0 1)
  have hC : Measure.pi (fun _ : StrictUpperIndex N => standardComplexGaussian) =
      (volume : Measure (StrictUpperIndex N → ℂ)).withDensity
        (fun c => ENNReal.ofReal (∏ p, standardComplexPDFReal (c p))) := by
    simp_rw [standardComplexGaussian_density]
    exact OV.finitePi_withDensity (fun _ => volume) (fun _ : StrictUpperIndex N => standardComplexPDFReal)
      (fun _ => integrable_standardComplexPDFReal) (fun _ z => (standardComplexPDFReal_pos z).le)
  have hmR : Measurable (fun c : Fin N → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (c i))) := by fun_prop
  have hmC : Measurable (fun c : StrictUpperIndex N → ℂ => ENNReal.ofReal (∏ p, standardComplexPDFReal (c p))) := by
    unfold standardComplexPDFReal
    fun_prop
  rw [gaussianEntryLaw, hR, hC, prod_withDensity hmR hmC]
  rfl

noncomputable def hermitianGaussianConstant (N : ℕ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ ^ N * (Real.pi⁻¹) ^ Fintype.card (StrictUpperIndex N)

noncomputable def hermitianGaussianPDF {N : ℕ} (A : Hermitian N) : ℝ≥0∞ :=
  ENNReal.ofReal (hermitianGaussianConstant N * Real.exp (-hermitianEnergy A / 2))

theorem hermitianGaussianConstant_pos (N : ℕ) : 0 < hermitianGaussianConstant N := by
  unfold hermitianGaussianConstant
  positivity

theorem gaussianEntryPDF_eq_hermitian {N : ℕ} (A : Hermitian N) :
    gaussianEntryPDF (entryCoordinates A) = hermitianGaussianPDF A := by
  rw [gaussianEntryPDF, ← ENNReal.ofReal_mul
    (Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg 0 1 ((entryCoordinates A).1 i)))]
  congr 1
  simp only [entryCoordinates, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
    standardComplexPDFReal, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum]
  rw [mul_mul_mul_comm, ← Real.exp_add]
  change _ = hermitianGaussianConstant N * Real.exp (-hermitianEnergy A / 2)
  rw [hermitianEnergy_eq_entryCoordinates, hermitianGaussianConstant]
  simp only [← Finset.sum_div, Finset.sum_neg_distrib]
  have he : -(∑ i, (A.val i i).re^2) / 2 + -(∑ p : StrictUpperIndex N, ‖A.val p.val.1 p.val.2‖^2) =
      -((∑ i, (A.val i i).re^2) + 2 * ∑ p : StrictUpperIndex N, ‖A.val p.val.1 p.val.2‖^2) / 2 := by ring
  rw [he]

theorem gaussianHermitianLaw_density (N : ℕ) :
    gaussianHermitianLaw N = (hermitianLebesgue N).withDensity hermitianGaussianPDF := by
  rw [← gaussianEntryLaw_map_fromEntryCoordinates N, gaussianEntryLaw_density]
  change ((hermitianEntryVolume N).withDensity gaussianEntryPDF).map
    (entryCoordinatesMeasurableEquiv N).symm = _
  rw [map_withDensity_equiv _ _ (measurable_gaussianEntryPDF N)]
  change (hermitianLebesgue N).withDensity (fun A => gaussianEntryPDF (entryCoordinates A)) = _
  simp_rw [gaussianEntryPDF_eq_hermitian]

theorem hermitianGaussianPDF_pos {N : ℕ} (A : Hermitian N) : 0 < hermitianGaussianPDF A :=
  ENNReal.ofReal_pos.mpr (mul_pos (hermitianGaussianConstant_pos N) (Real.exp_pos _))

theorem measurable_hermitianGaussianPDF (N : ℕ) : Measurable (@hermitianGaussianPDF N) := by
  have he : @hermitianGaussianPDF N = gaussianEntryPDF ∘ entryCoordinates := by
    funext A; exact (gaussianEntryPDF_eq_hermitian A).symm
  rw [he]
  exact (measurable_gaussianEntryPDF N).comp (continuous_entryCoordinates N).measurable

end OV.MatrixModel


end WeylSourcePart27

/-! Source section: `OV/HermitianLebesgueInvariance.lean`. -/

/-! # Unitary invariance of the actual independent-entry Lebesgue measure

The positive finite GUE density is an invariant function of trace(A^2).
Undoing that density transfers the previously proved GUE invariance to the
specified Lebesgue reference measure, without choosing an abstract Haar scale.
-/

@[expose] public section WeylSourcePart28

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OV.MatrixModel

noncomputable def conjugationMeasurableEquiv {N : ℕ} (U : UnitaryMatrix N) : Hermitian N ≃ᵐ Hermitian N where
  toFun := conjugate U
  invFun := conjugate (star U)
  left_inv A := by rw [← conjugate_mul]; simp
  right_inv A := by rw [← conjugate_mul]; simp
  measurable_toFun := ((continuous_conjugate N).comp (continuous_const.prodMk continuous_id)).measurable
  measurable_invFun := ((continuous_conjugate N).comp (continuous_const.prodMk continuous_id)).measurable

theorem hermitianGaussianPDF_conjugate {N : ℕ} (U : UnitaryMatrix N) (A : Hermitian N) :
    hermitianGaussianPDF (conjugate U A) = hermitianGaussianPDF A := by
  unfold hermitianGaussianPDF
  rw [hermitianEnergy_conjugate]

/-- Exact recovery of the entry Lebesgue measure by removing the GUE density. -/
theorem hermitianLebesgue_eq_unweighted_gaussian (N : ℕ) :
    hermitianLebesgue N = (gaussianHermitianLaw N).withDensity (fun A => (hermitianGaussianPDF A)⁻¹) := by
  rw [gaussianHermitianLaw_density]
  exact (withDensity_inv_same₀ (measurable_hermitianGaussianPDF N).aemeasurable
    (Filter.Eventually.of_forall (fun A => (hermitianGaussianPDF_pos A).ne'))
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_ne_top))).symm

theorem hermitianLebesgue_invariant (N : ℕ) : UnitarilyInvariant (hermitianLebesgue N) := by
  intro U
  let e := conjugationMeasurableEquiv U
  change (hermitianLebesgue N).map e = _
  have hm : Measurable (fun A : Hermitian N => (hermitianGaussianPDF A)⁻¹) :=
    (measurable_hermitianGaussianPDF N).inv
  rw [hermitianLebesgue_eq_unweighted_gaussian N, map_withDensity_equiv _ e hm]
  have hg : (gaussianHermitianLaw N).map e = gaussianHermitianLaw N := gaussianHermitianLaw_invariant N U
  rw [hg]
  apply withDensity_congr_ae
  apply Filter.Eventually.of_forall
  intro A
  change (hermitianGaussianPDF (conjugate (star U) A))⁻¹ = (hermitianGaussianPDF A)⁻¹
  rw [hermitianGaussianPDF_conjugate]

end OV.MatrixModel


end WeylSourcePart28
