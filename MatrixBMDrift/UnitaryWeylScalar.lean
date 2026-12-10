module
public import MatrixBMDrift.UnitaryWeylTorus
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Scalar Cayley transport to actual Haar probability -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace MatrixBMDrift.UnitaryWeyl
open CauchyMoments

/-- The scalar entry of a one-dimensional unitary matrix. -/
def scalarEntryHom : Matrix.unitaryGroup (Fin 1) ℂ →* unitary ℂ where
  toFun U := ⟨U.val 0 0, by
    constructor
    · have h := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) U.property.1
      simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose] using h
    · have h := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) U.property.2
      simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose] using h⟩
  map_one' := by apply Subtype.ext; rfl
  map_mul' U V := by apply Subtype.ext; simp [Matrix.mul_apply]

lemma continuous_scalarEntryHom : Continuous scalarEntryHom := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.matrix_elem 0 0)

lemma scalarEntryHom_surjective : Function.Surjective scalarEntryHom := by
  intro z
  refine ⟨diagonalUnitaryHom 1 (fun _ => z), ?_⟩
  apply Subtype.ext
  simp [scalarEntryHom, diagonalUnitaryHom]

/-- Extraction of the scalar entry preserves the independently normalized Haar probabilities. -/
theorem measurePreserving_scalarEntry :
    MeasurePreserving scalarEntryHom (unitaryHaar 1) scalarHaar := by
  refine ⟨continuous_scalarEntryHom.measurable, ?_⟩
  let : ((unitaryHaar 1).map scalarEntryHom).IsHaarMeasure :=
    Measure.isHaarMeasure_map_of_isFiniteMeasure (unitaryHaar 1) scalarEntryHom
      continuous_scalarEntryHom scalarEntryHom_surjective
  let : IsProbabilityMeasure ((unitaryHaar 1).map scalarEntryHom) :=
    (Measure.isProbabilityMeasure_map_iff continuous_scalarEntryHom.measurable.aemeasurable).mpr
      inferInstance
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- Scalar Cayley parameter as an actual unitary scalar. -/
def scalarCayleyUnitary (x : ℝ) : unitary ℂ :=
  scalarUnitaryOfNormSq (scalarCayley x) (scalarCayley_normSq x)

lemma continuous_scalarCayleyUnitary : Continuous scalarCayleyUnitary := by
  apply Continuous.subtype_mk
  exact (continuous_const.sub Complex.continuous_ofReal).div
    (continuous_const.add Complex.continuous_ofReal) scalarCayley_denominator_ne_zero

/-- The normalized real scalar endpoint density. -/
def scalarCayleyDensity (x : ℝ) : ℝ :=
  hermitianCauchyBaseDensity 1 (hermitianDiagonal (fun _ => x))

def scalarCayleyMeasure : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (scalarCayleyDensity x))

lemma continuous_scalarCayleyDensity : Continuous scalarCayleyDensity :=
  (continuous_hermitianCauchyBaseDensity 1).comp
    ((continuous_hermitianDiagonal 1).comp (continuous_pi (fun _ => continuous_id)))

lemma map_scalarCayleyMeasure_diagonal :
    scalarCayleyMeasure.map (fun x : ℝ => hermitianDiagonal (fun _ : Fin 1 => x)) =
      hermitianCauchyBaseMeasure 1 := by
  let e := hermitianOneRealMeasurableEquiv.symm
  change scalarCayleyMeasure.map e = _
  ext S hS
  rw [Measure.map_apply e.measurable hS, scalarCayleyMeasure, withDensity_apply _ (e.measurable hS),
    hermitianCauchyBaseMeasure, withDensity_apply _ hS,
    hermitianEntryMeasure_one_eq_map_real]
  change _ = ∫⁻ H in S, ENNReal.ofReal (hermitianCauchyBaseDensity 1 H) ∂(volume.map e)
  rw [setLIntegral_map hS (continuous_hermitianCauchyBaseDensity 1).measurable.ennreal_ofReal
    e.measurable]
  rfl

/-- The literal scalar endpoint Cauchy density pushes forward to scalar Haar. -/
theorem measurePreserving_scalarCayley :
    MeasurePreserving scalarCayleyUnitary scalarCayleyMeasure scalarHaar := by
  have h := measurePreserving_scalarEntry.comp (measurePreserving_cayley 1)
  have hd : MeasurePreserving (fun x : ℝ => hermitianDiagonal (fun _ : Fin 1 => x))
      scalarCayleyMeasure (hermitianCauchyBaseMeasure 1) :=
    ⟨((continuous_hermitianDiagonal 1).comp
      (continuous_pi (fun _ => continuous_id))).measurable, map_scalarCayleyMeasure_diagonal⟩
  convert h.comp hd using 1
  funext x
  apply Subtype.ext
  change scalarCayley x = hermitianCayleyMatrix (hermitianDiagonal (fun _ : Fin 1 => x)) 0 0
  rw [hermitianCayleyMatrix_diagonal, Matrix.diagonal_apply_eq]

end MatrixBMDrift.UnitaryWeyl
