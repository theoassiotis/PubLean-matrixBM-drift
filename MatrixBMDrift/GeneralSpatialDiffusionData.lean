module

public import MatrixBMDrift.GeneralSpatialKernel
public import MatrixBMDrift.Section4GeneralSuppliedLaws

/-! Literal Section-4 diffusion weights and strict-start terminal tests.
The ordinary Section-4 hypotheses are retained explicitly. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Matrix
open scoped BigOperators Classical
namespace MatrixBMDrift.AppendixB

/-- Exactly the ordinary finite-rate Section-4 analytic hypotheses. -/
structure GeneralSpatialDiffusionData {n : ℕ} (D : DiffusionFamily) (rate : Row n) : Prop where
  interval : D.interval = Ioi 0
  smooth : D.HasSmoothCoefficients
  zero : D.IsAdmissibleAt 0
  entrance : EntranceZeroNaturalInfinity D.a D.b
  strict : StrictMono rate
  nonnegative : ∀ i, 0 ≤ rate i
  admissible : ∀ i, D.IsAdmissibleAt (rate i)

namespace GeneralSpatialDiffusionData
variable {n : ℕ} {D : DiffusionFamily} {rate : Row n} (H : GeneralSpatialDiffusionData D rate)
include H

theorem parameter_nonnegative (k : ℕ) : 0 ≤ gibbsParameter rate k := by
  unfold gibbsParameter
  split_ifs with hk
  · exact H.nonnegative _
  · exact le_rfl

theorem parameter_admissible (k : ℕ) : D.IsAdmissibleAt (gibbsParameter rate k) := by
  unfold gibbsParameter
  split_ifs with hk
  · exact H.admissible _
  · exact H.zero

theorem eigenfunction_continuousOn {r : ℝ} (hr : 0 ≤ r) (hrD : D.IsAdmissibleAt r) :
    ContinuousOn (D.eigenfunction r) (Ioi (0:ℝ)) :=
  (hrD.eigenfunction_smooth_generator_on hr isOpen_Ioi H.interval.ge).1.continuousOn

theorem eigenfunction_positive {r x : ℝ} (hrD : D.IsAdmissibleAt r) (hx : 0 < x) :
    0 < D.eigenfunction r x := hrD.2.2.1 x (H.interval ▸ hx)

end GeneralSpatialDiffusionData

def generalSpatialEqualWeight {n : ℕ} (D : DiffusionFamily) (rate : Row n) (k : ℕ) (x : ℝ) : ℝ :=
  D.eigenfunction (gibbsParameter rate (k+1)) x * D.eigenfunction (gibbsParameter rate k) x *
    speedDensity D.a D.b x

def generalSpatialScaleWeight {n : ℕ} (D : DiffusionFamily) (rate : Row n) (k : ℕ) (x : ℝ) : ℝ :=
  (D.eigenfunction (gibbsParameter rate (k+1)) x)⁻¹ ^ 2 * scaleDensity D.a D.b x

def generalSpatialWeights {n : ℕ} (D : DiffusionFamily) (rate : Row n) (l : ℕ) : ℝ → ℝ :=
  spatialPropagation_positiveExtension (if l%2=0 then generalSpatialEqualWeight D rate (l/2)
    else generalSpatialScaleWeight D rate (l/2))

namespace GeneralSpatialDiffusionData
variable {n : ℕ} {D : DiffusionFamily} {rate : Row n} (H : GeneralSpatialDiffusionData D rate)
include H

theorem equalWeight_continuousOn (k : ℕ) :
    ContinuousOn (generalSpatialEqualWeight D rate k) (Ioi (0:ℝ)) := by
  apply ContinuousOn.mul
  · exact (H.eigenfunction_continuousOn (H.parameter_nonnegative (k+1))
      (H.parameter_admissible (k+1))).mul
        (H.eigenfunction_continuousOn (H.parameter_nonnegative k) (H.parameter_admissible k))
  · exact speedDensity_continuousOn isOpen_Ioi ordConnected_Ioi (by norm_num)
      (H.interval ▸ H.smooth.2.1.continuousOn) (H.interval ▸ H.smooth.2.2.1.continuousOn)
      (fun x hx => (H.smooth.2.2.2 x (H.interval ▸ hx)).ne')

theorem scaleWeight_continuousOn (k : ℕ) :
    ContinuousOn (generalSpatialScaleWeight D rate k) (Ioi (0:ℝ)) := by
  apply ContinuousOn.mul
  · exact ((H.eigenfunction_continuousOn (H.parameter_nonnegative (k+1))
      (H.parameter_admissible (k+1))).inv₀
        (fun x hx => (H.eigenfunction_positive (H.parameter_admissible (k+1)) hx).ne')).pow 2
  · exact scaleDensity_continuousOn isOpen_Ioi ordConnected_Ioi (by norm_num)
      (H.interval ▸ H.smooth.2.1.continuousOn) (H.interval ▸ H.smooth.2.2.1.continuousOn)
      (fun x hx => (H.smooth.2.2.2 x (H.interval ▸ hx)).ne')

theorem weights_measurable (l : ℕ) : Measurable (generalSpatialWeights D rate l) := by
  apply spatialPropagation_positiveExtension_measurable
  split_ifs
  · exact H.equalWeight_continuousOn _
  · exact H.scaleWeight_continuousOn _

theorem weights_continuousOn (l : ℕ) :
    ContinuousOn (generalSpatialWeights D rate l) (Ioi (0:ℝ)) := by
  unfold generalSpatialWeights
  split_ifs
  · exact (H.equalWeight_continuousOn _).congr
      (fun x hx => spatialPropagation_positiveExtension_of_pos _ hx)
  · exact (H.scaleWeight_continuousOn _).congr
      (fun x hx => spatialPropagation_positiveExtension_of_pos _ hx)

theorem weights_positive (l : ℕ) (x : ℝ) (hx : 0 < x) :
    0 < generalSpatialWeights D rate l x := by
  unfold generalSpatialWeights
  rw [spatialPropagation_positiveExtension_of_pos _ hx]
  split_ifs
  · exact mul_pos (mul_pos (H.eigenfunction_positive (H.parameter_admissible _) hx)
      (H.eigenfunction_positive (H.parameter_admissible _) hx))
      (inv_pos.mpr (mul_pos (H.smooth.2.2.2 x (H.interval ▸ hx)) (scaleDensity_pos _ _ _)))
  · exact mul_pos (sq_pos_of_pos (inv_pos.mpr
      (H.eigenfunction_positive (H.parameter_admissible _) hx))) (scaleDensity_pos _ _ _)

end GeneralSpatialDiffusionData

theorem generalSpatialWeights_even {n : ℕ} (D : DiffusionFamily) (rate : Row n)
    (k : ℕ) {x : ℝ} (hx : 0 < x) :
    generalSpatialWeights D rate (2*k) x = generalSpatialEqualWeight D rate k x := by
  have hm : (2*k)%2=0 := by omega
  have hd : (2*k)/2=k := by omega
  simp only [generalSpatialWeights,hm,hd,ite_true,spatialPropagation_positiveExtension_of_pos _ hx]

theorem generalSpatialWeights_odd {n : ℕ} (D : DiffusionFamily) (rate : Row n)
    (k : ℕ) {x : ℝ} (hx : 0 < x) :
    generalSpatialWeights D rate (2*k+1) x = generalSpatialScaleWeight D rate k x := by
  have hm : (2*k+1)%2=1 := by omega
  have hd : (2*k+1)/2=k := by omega
  simp only [generalSpatialWeights,hm,hd,one_ne_zero,ite_false,spatialPropagation_positiveExtension_of_pos _ hx]

/-- The literal positive-carrier terminal test for a strict top start. -/
def generalSpatialTerminalTest {j : ℕ} (D : DiffusionFamily) (rate : Row (j+1))
    (t : Time) (start : Chamber (j+1)) (k : Fin (j+1)) : ℝ → ℝ :=
  spatialPropagation_positiveExtension (fun y => D.p t (start.val k) y * D.eigenfunction (rate (Fin.last j)) y)

/-- Scalar strict-start moments use the existing checked eigenfunction
integral; no matrix or terminal moment assumption is needed. -/
theorem generalSpatial_ratio_terminal_pair {j : ℕ} {D : DiffusionFamily} {rate : Row (j+1)}
    (H : GeneralSpatialDiffusionData D rate) (t : Time) (ht : 0 < t) (start : Chamber (j+1))
    (i k : Fin (j+1)) :
    Integrable (fun y => (D.eigenfunction (rate i) y / D.eigenfunction (rate (Fin.last j)) y) *
      generalSpatialTerminalTest D rate t start k y) besqSpatialVolume ∧
    (∫ y, (D.eigenfunction (rate i) y / D.eigenfunction (rate (Fin.last j)) y) *
      generalSpatialTerminalTest D rate t start k y ∂besqSpatialVolume) =
        Real.exp (rate i*(t:ℝ)) * D.eigenfunction (rate i) (start.val k) := by
  have hs := (H.admissible i).scalar_spectral_integral
    (x := start.val k) (H.interval ▸ start.property.1 k) ht
  rw [H.interval] at hs
  have he (y : ℝ) (hy : 0 < y) :
      (D.eigenfunction (rate i) y / D.eigenfunction (rate (Fin.last j)) y) *
        generalSpatialTerminalTest D rate t start k y = D.p t (start.val k) y * D.eigenfunction (rate i) y := by
    rw [generalSpatialTerminalTest,spatialPropagation_positiveExtension_of_pos _ hy]
    field_simp [(H.eigenfunction_positive (H.admissible (Fin.last j)) hy).ne']
  refine ⟨hs.1.congr ?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact (he y hy).symm
  · exact (integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => he y hy)).trans hs.2

theorem generalSpatial_spectralMoment_det_pos {j : ℕ} {D : DiffusionFamily} {rate : Row (j+1)}
    (H : GeneralSpatialDiffusionData D rate) (t : Time) (start : Chamber (j+1)) :
    0 < (Matrix.of fun i k : Fin (j+1) => Real.exp (rate i*(t:ℝ)) *
      D.eigenfunction (rate i) (start.val k)).det := by
  change 0 < (Matrix.of fun i k : Fin (j+1) => Real.exp (rate i*(t:ℝ)) *
    (Matrix.of fun i k : Fin (j+1) => D.eigenfunction (rate i) (start.val k)) i k).det
  rw [Matrix.det_mul_column]
  exact mul_pos (Finset.prod_pos fun _ _ => Real.exp_pos _)
    (determinantH_pos H.interval H.smooth H.zero H.entrance H.strict H.nonnegative H.admissible start.property)

end MatrixBMDrift.AppendixB
