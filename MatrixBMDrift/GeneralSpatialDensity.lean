module
public import MatrixBMDrift.GeneralSpatialDiffusionData
public import MatrixBMDrift.GeneralSpatialFactorialCarrier
/-! Actual strict-start general Gibbs densities with explicitly chosen
measurable terminal tests; transfer integrability is not used here. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal Classical
namespace MatrixBMDrift.AppendixB

def generalSpatialEigenfunction (D : DiffusionFamily) (r : ℝ) : ℝ → ℝ :=
  spatialPropagation_positiveExtension (D.eigenfunction r)
def generalSpatialTerminalDet {j : ℕ} (D : DiffusionFamily) (rate : Row (j+1))
    (t : Time) (start : Chamber (j+1)) (y : Row (j+1)) : ℝ :=
  (Matrix.of fun i k => generalSpatialTerminalTest D rate t start i (y k)).det
def generalSpatialTopDensity {j : ℕ} (D : DiffusionFamily) (rate : Row (j+1))
    (t : Time) (start : Chamber (j+1)) (y : Row (j+1)) : ℝ :=
  Real.exp (-(∑ i,rate i)*(t:ℝ)) *
    (determinantH (generalSpatialEigenfunction D) rate y / determinantH D.eigenfunction rate start.val) *
    generalSpatialTerminalDet D rate t start y /
      ∏ k, generalSpatialEigenfunction D (rate (Fin.last j)) (y k)
def generalSpatialTopLaw {j : ℕ} (D : DiffusionFamily) (rate : Row (j+1))
    (t : Time) (start : Chamber (j+1)) : Measure (Row (j+1)) :=
  densityOn volume (positiveChamber (j+1)) (generalSpatialTopDensity D rate t start)
def generalSpatialArrayConstant {j : ℕ} (D : DiffusionFamily) (rate : Row (j+1))
    (t : Time) (start : Chamber (j+1)) : ℝ :=
  Real.exp (-(∑ i,rate i)*(t:ℝ)) * crossBlockVandermonde rate /
    determinantH D.eigenfunction rate start.val
def generalSpatialArrayDensity {j : ℕ} (D : DiffusionFamily) (rate : Row (j+1))
    (t : Time) (start : Chamber (j+1)) (x : HalfArray (j+1)) : ℝ :=
  generalSpatialArrayConstant D rate t start *
    generalSpatialTerminalDet D rate t start (topRow (by omega) x) *
    ∏ k ∈ Finset.range j, arrayLayerDeterminant D.a D.b D.eigenfunction (gibbsParameter rate) x k
def generalSpatialArrayLaw {j : ℕ} (D : DiffusionFamily) (rate : Row (j+1))
    (t : Time) (start : Chamber (j+1)) : Measure (HalfArray (j+1)) :=
  gibbsLaw (by omega) D.a D.b D.eigenfunction rate (generalSpatialTopLaw D rate t start)

namespace GeneralSpatialDiffusionData
variable {j : ℕ} {D : DiffusionFamily} {rate : Row (j+1)} (H : GeneralSpatialDiffusionData D rate)
include H

theorem eigenfunction_measurable (i : Fin (j+1)) : Measurable (generalSpatialEigenfunction D (rate i)) :=
  spatialPropagation_positiveExtension_measurable
    (H.eigenfunction_continuousOn (H.nonnegative i) (H.admissible i))

theorem topDensity_measurable (t : Time) (start : Chamber (j+1))
    (hg : ∀ k, Measurable (generalSpatialTerminalTest D rate t start k)) :
    Measurable (generalSpatialTopDensity D rate t start) := by
  have hA : Measurable (fun y : Row (j+1) => Matrix.of fun i k : Fin (j+1) =>
      generalSpatialEigenfunction D (rate i) (y k)) :=
    Measurable.of_eval fun i => Measurable.of_eval fun k => (H.eigenfunction_measurable i).comp (measurable_pi_apply k)
  have hG : Measurable (fun y : Row (j+1) => Matrix.of fun i k : Fin (j+1) =>
      generalSpatialTerminalTest D rate t start i (y k)) :=
    Measurable.of_eval fun i => Measurable.of_eval fun k => (hg i).comp (measurable_pi_apply k)
  have hd : Measurable (Matrix.det : Matrix (Fin (j+1)) (Fin (j+1)) ℝ → ℝ) := continuous_id.matrix_det.measurable
  exact ((measurable_const.mul ((hd.comp hA).div_const _)).mul (hd.comp hG)).div
    (Finset.measurable_prod _ fun k _ => (H.eigenfunction_measurable (Fin.last j)).comp (measurable_pi_apply k))

theorem topDensity_eq_general (t : Time) (start : Chamber (j+1)) {y : Row (j+1)}
    (hy : y ∈ positiveChamber (j+1)) :
    generalSpatialTopDensity D rate t start y = generalConditionedDensity D.eigenfunction D.p rate t start.val y := by
  have hA : determinantH (generalSpatialEigenfunction D) rate y = determinantH D.eigenfunction rate y := by
    unfold determinantH
    apply congrArg Matrix.det
    ext i k
    exact spatialPropagation_positiveExtension_of_pos _ (hy.1 k)
  have hG : generalSpatialTerminalDet D rate t start y =
      (∏ k, D.eigenfunction (rate (Fin.last j)) (y k)) *
      (Matrix.of fun i k : Fin (j+1) => D.p t (start.val i) (y k)).det := by
    unfold generalSpatialTerminalDet
    have he : (Matrix.of fun i k : Fin (j+1) => generalSpatialTerminalTest D rate t start i (y k)) =
        Matrix.of fun i k : Fin (j+1) => D.p t (start.val i) (y k) * D.eigenfunction (rate (Fin.last j)) (y k) := by
      ext i k
      change generalSpatialTerminalTest D rate t start i (y k) = _
      exact spatialPropagation_positiveExtension_of_pos _ (hy.1 k)
    rw [he]
    simpa only [Matrix.of_apply,mul_comm] using Matrix.det_mul_row
      (fun k => D.eigenfunction (rate (Fin.last j)) (y k))
      (Matrix.of fun i k : Fin (j+1) => D.p t (start.val i) (y k))
  have hP : (∏ k, generalSpatialEigenfunction D (rate (Fin.last j)) (y k)) =
      ∏ k, D.eigenfunction (rate (Fin.last j)) (y k) :=
    Finset.prod_congr rfl fun k _ => spatialPropagation_positiveExtension_of_pos _ (hy.1 k)
  have hp : (∏ k, D.eigenfunction (rate (Fin.last j)) (y k)) ≠ 0 :=
    (Finset.prod_pos fun k _ => H.eigenfunction_positive (H.admissible (Fin.last j)) (hy.1 k)).ne'
  unfold generalSpatialTopDensity generalConditionedDensity
  rw [hA,hG,hP]
  field_simp

theorem topLaw_eq_kernel (t : Time) (ht : 0 < t) (start : Chamber (j+1))
    (Q : MarkovSemigroup (Row (j+1)))
    (hQ : HasInteriorDensity Q (generalConditionedDensity D.eigenfunction D.p rate)) :
    generalSpatialTopLaw D rate t start = Q.kernel t start.val := by
  symm
  exact ((hQ start.val start.property t ht).congr_ae
    ((ae_restrict_mem (measurableSet_positiveChamber (j+1))).mono fun y hy =>
      (H.topDensity_eq_general t start hy).symm)).2.2

theorem arrayConstant_pos (t : Time) (start : Chamber (j+1)) :
    0 < generalSpatialArrayConstant D rate t start :=
  div_pos (mul_pos (Real.exp_pos _) (crossBlockVandermonde_pos H.strict))
    (determinantH_pos H.interval H.smooth H.zero H.entrance H.strict H.nonnegative H.admissible start.property)

theorem arrayDensity_eq_product (t : Time) (start : Chamber (j+1)) {x : HalfArray (j+1)}
    (hx : InHalfArray x) (hsep : ArrayAdjacentSeparated x) :
    generalSpatialTopDensity D rate t start (topRow (by omega) x) *
      gibbsDensity (by omega) D.a D.b D.eigenfunction rate x = generalSpatialArrayDensity D rate t start x := by
  have htop := topRow_mem_positiveChamber (by omega : 0 < j+1) hx.1
  have hH := (determinantH_pos H.interval H.smooth H.zero H.entrance H.strict
    H.nonnegative H.admissible htop).ne'
  have hA : determinantH (generalSpatialEigenfunction D) rate (topRow (by omega) x) =
      determinantH D.eigenfunction rate (topRow (by omega) x) := by
    unfold determinantH
    apply congrArg Matrix.det
    ext i k
    exact spatialPropagation_positiveExtension_of_pos _ (htop.1 k)
  have hP : (∏ k, generalSpatialEigenfunction D (rate (Fin.last j)) (topRow (by omega) x k)) =
      ∏ k, D.eigenfunction (rate (Fin.last j)) (topRow (by omega) x k) :=
    Finset.prod_congr rfl fun k _ => spatialPropagation_positiveExtension_of_pos _ (htop.1 k)
  have hp : (∏ k, D.eigenfunction (rate (Fin.last j)) (topRow (by omega) x k)) ≠ 0 :=
    (Finset.prod_pos fun k _ => H.eigenfunction_positive (H.admissible (Fin.last j)) (htop.1 k)).ne'
  rw [generalSpatialTopDensity,hA,hP,gibbsDensity_eq_product,
    gibbsInteractionProduct_eq_arrayLayerDeterminants _ _ _ _ hx hsep]
  unfold generalSpatialArrayDensity generalSpatialArrayConstant
  simp only [Nat.add_sub_cancel]
  generalize hd : determinantH D.eigenfunction rate (topRow (by omega) x) = HH at *
  simp only [Fin.last] at *
  generalize hpdef : (∏ k, D.eigenfunction (rate (⟨j,by omega⟩ : Fin (j+1))) (topRow (by omega) x k)) = PP at *
  field_simp [hH,hp]
  <;> ring

end GeneralSpatialDiffusionData
end MatrixBMDrift.AppendixB
