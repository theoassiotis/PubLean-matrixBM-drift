module

public import MatrixBMDrift.BesqSection4Equal
public import MatrixBMDrift.BesqSection4UnequalDensity
public import MatrixBMDrift.YamadaWatanabeCompatibility
public import InterlacingDiffusions.Stochastic.RandomInitialEqualContinuousCoupling

/-! Actual equal-width lower Doob laws and the transition family extracted
from the pinned fixed-upper continuous reflected reference. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory ProbabilityTheory Function TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift

/-- The actual primal lower kernel in the equal-width orientation. -/
def wideBesqEqualLowerKernel {m : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν) (hθ : 0 ≤ θ)
    (rate : Row m) (t : Time) :=
  actualFellerKMDoobKernel (wideBesqPrimalAsDualFamily hν hθ)
    (wideBesqDual_regularOn hν hθ).dual constructedScalarFiltration_null_initial zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / ((2*1)*(1/2)))
    t (fellerDoobEigenvalue (∑ i, (rate i - θ)) t)
    (fun x => ENNReal.ofReal (relativeDeterminantH (besselPhi ν) rate θ x.val))

theorem wideBesqEqualLowerKernel_semigroup {m : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row m) (hRate : orderedParametersBelow rate θ) :
    wideBesqEqualLowerKernel hν hRate.1 rate 0 = Kernel.id ∧
      (∀ t, IsMarkovKernel (wideBesqEqualLowerKernel hν hRate.1 rate t)) ∧
      ∀ s t, wideBesqEqualLowerKernel hν hRate.1 rate (s+t) =
        wideBesqEqualLowerKernel hν hRate.1 rate t ∘ₖ wideBesqEqualLowerKernel hν hRate.1 rate s := by
  obtain ⟨hh,hPos,hNorm⟩ := wideBesqEqual_static_inputs hν hRate
  exact actualFellerKMDoobKernel_semigroup (wideBesqPrimalAsDualFamily hν hRate.1)
    (wideBesqDual_regularOn hν hRate.1).dual constructedScalarFiltration_null_initial zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / ((2*1)*(1/2))) (fellerDoobEigenvalue (∑ i, (rate i - θ)))
    (fun x => ENNReal.ofReal (relativeDeterminantH (besselPhi ν) rate θ x.val)) hh hPos
    (fellerDoobEigenvalue_pos_finite _) (fellerDoobEigenvalue_zero _)
    (fellerDoobEigenvalue_add _) (wideBesqEqual_lower_eigen hν hRate)

def wideBesqEqualLowerSemigroup {m : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row m) (hRate : orderedParametersBelow rate θ) :
    MarkovSemigroup (interiorStrictChamber (Ioi 0) m) where
  kernel := wideBesqEqualLowerKernel hν hRate.1 rate
  isMarkov := (wideBesqEqualLowerKernel_semigroup hν rate hRate).2.1
  zero := (wideBesqEqualLowerKernel_semigroup hν rate hRate).1
  add := (wideBesqEqualLowerKernel_semigroup hν rate hRate).2.2

/-- The exact equal lower density before cancellation of the scalar wide
factors; it uses the actual canonical primal lifetime family. -/
theorem wideBesqEqualLowerKernel_hasWideDensityOn {m : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row m) (hRate : orderedParametersBelow rate θ) {t : Time} (ht : 0 < t)
    (x : interiorStrictChamber (Ioi 0) m) :
    HasDensityOn ((wideBesqEqualLowerKernel hν hRate.1 rate t x).map
      (Subtype.val : interiorStrictChamber (Ioi 0) m → Row m)) volume (positiveChamber m)
      (fun y => (Matrix.of fun i j : Fin m => wideBesqDensity ν θ t (x.val i) (y j)).det *
        (Real.exp (-(∑ i, (rate i - θ))*(t : ℝ)) *
          (relativeDeterminantH (besselPhi ν) rate θ y /
            relativeDeterminantH (besselPhi ν) rate θ x.val))) := by
  obtain ⟨hh,hPos,hNorm⟩ := wideBesqEqual_static_inputs hν hRate
  let H := relativeDeterminantH (besselPhi ν) rate θ
  have hPosR (y : interiorStrictChamber (Ioi 0) m) : 0 < H y.val :=
    ENNReal.ofReal_pos.mp (hPos y).1
  have hReal : Measurable (fun y : interiorStrictChamber (Ioi 0) m => H y.val) := by
    convert hh.ennreal_toReal using 1
    funext y
    exact (ENNReal.toReal_ofReal (hPosR y).le).symm
  have hCm : MeasurableSet (interiorStrictChamber (Ioi (0 : ℝ)) m) :=
    (isOpen_interiorStrictChamber isOpen_Ioi m).measurableSet
  obtain ⟨G,hG,hEq⟩ := (MeasurableEmbedding.subtype_coe hCm).exists_measurable_extend hReal
    (fun _ => ⟨(0 : ℝ)⟩)
  have heq (y : interiorStrictChamber (Ioi 0) m) : G y.val = H y.val := congrFun hEq y
  have hGpos (y : Row m) (hy : y ∈ positiveChamber m) : 0 < G y := by
    let Y : interiorStrictChamber (Ioi 0) m := ⟨y,by
      rw [← positiveChamber_eq_interiorStrictChamber]
      exact hy⟩
    rw [heq Y]
    exact hPosR Y
  have hD := actualFellerKMDoobKernel_hasDensityOn (eigenRate := ∑ i, (rate i - θ))
    (wideBesqPrimalAsDualFamily hν hRate.1) (wideBesqDual_regularOn hν hRate.1).dual zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / ((2*1)*(1/2))) G hG hGpos
    (fun y => ENNReal.ofReal (H y.val)) (fun y => by rw [heq y]) ht x
  apply hD.congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_positiveChamber m)] with y hy
  let Y : interiorStrictChamber (Ioi 0) m := ⟨y,by
    rw [← positiveChamber_eq_interiorStrictChamber]
    exact hy⟩
  rw [heq x,heq Y]
  congr 2
  ext i j
  exact wideBesqPrimalAsDualFamily_density hν hRate.1 ⟨x.val i,x.property.2 i⟩ ⟨y j,hy.1 j⟩ ht

/-- The scalar wide factors cancel against the lower relative determinant,
leaving the paper's ordinary BESQ determinant transform. -/
theorem wideBesqEqual_lower_density_algebra {m : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν) (hθ : 0 ≤ θ)
    (rate : Row m) (t : Time) (x y : Row m)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hHx : relativeDeterminantH (besselPhi ν) rate θ x ≠ 0) :
    (Matrix.of fun i j : Fin m => wideBesqDensity ν θ t (x i) (y j)).det *
        (Real.exp (-(∑ i, (rate i - θ))*(t : ℝ)) *
          (relativeDeterminantH (besselPhi ν) rate θ y /
            relativeDeterminantH (besselPhi ν) rate θ x)) =
      generalConditionedDensity (besselPhi ν) (besqDensity ν) rate t x y := by
  have hX : (∏ i, besselPhi ν θ (x i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (besselPhi_pos hν hθ (hx i).le).ne'
  have hY : (∏ i, besselPhi ν θ (y i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (besselPhi_pos hν hθ (hy i).le).ne'
  have hDet : determinantH (besselPhi ν) rate x ≠ 0 := by
    intro hh
    apply hHx
    simp only [relativeDeterminantH,hh,zero_div]
  have hExp : Real.exp (-θ*(t : ℝ))^m *
      Real.exp (-(∑ i, (rate i - θ))*(t : ℝ)) =
        Real.exp (-(∑ i, rate i)*(t : ℝ)) := by
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    push_cast
    ring
  calc
    _ = (Real.exp (-θ*(t : ℝ))^m * Real.exp (-(∑ i, (rate i - θ))*(t : ℝ))) *
        (determinantH (besselPhi ν) rate y / determinantH (besselPhi ν) rate x) *
        (Matrix.of fun i j : Fin m => besqDensity ν t (x i) (y j)).det := by
      rw [det_wideBesqDensity]
      simp only [relativeDeterminantH]
      field_simp [hX,hY,hDet]
    _ = _ := by rw [hExp]; rfl

/-- The actual equal lower Doob kernel has exactly the lower transition
specified by the ordinary BESQ conditioned density at arbitrary width. -/
theorem wideBesqEqualLowerKernel_hasDensityOn {m : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row m) (hRate : orderedParametersBelow rate θ) {t : Time} (ht : 0 < t)
    (x : interiorStrictChamber (Ioi 0) m) :
    HasDensityOn ((wideBesqEqualLowerKernel hν hRate.1 rate t x).map
      (Subtype.val : interiorStrictChamber (Ioi 0) m → Row m)) volume (positiveChamber m)
      (generalConditionedDensity (besselPhi ν) (besqDensity ν) rate t x.val) := by
  have hPos := (wideBesqEqual_static_inputs hν hRate).2.1 x
  have hHx : relativeDeterminantH (besselPhi ν) rate θ x.val ≠ 0 :=
    (ENNReal.ofReal_pos.mp hPos.1).ne'
  apply (wideBesqEqualLowerKernel_hasWideDensityOn hν rate hRate ht x).congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_positiveChamber m)] with y hy
  exact wideBesqEqual_lower_density_algebra hν hRate.1 rate t x.val y x.property.2 hy.1 hHx

/-- A fixed-upper authentic continuous reference supplies the actual equal
pair transition family. -/
theorem exists_wideBesqEqualPairTransitionFamily {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row (n+1)) (hRate : orderedParametersBelow rate θ)
    (x₀ : interiorStrictChamber (Ioi 0) (n+1)) :
    ∃ J : MarkovTransitionFamily (BesqEqualLive (n+1)),
      ∀ s t, J.kernel s t = wideBesqEqualPairKernel hν hRate.1 rate (t-s) := by
  obtain ⟨ρ,Lb,hρm,hρ0,hρ,hb,hNoise⟩ :=
    (yamadaWatanabe_wideBessel hν hRate.1).1.pinnedCompatibility
  obtain ⟨ρd,Ly,hρdm,hρd0,hρd,hyb,hNoiseD⟩ :=
    (yamadaWatanabe_wideBessel hν hRate.1).2.pinnedCompatibility
  obtain ⟨hh,hPos,hNorm⟩ := wideBesqEqual_static_inputs hν hRate
  have hDouble : LipschitzOnWith Lb
      (fun z => deriv (fun y : ℝ => 2*y) z - wideBesqDualDrift ν θ z) (Ioi 0) := by
    rw [← wideBesq_doubleDual_drift]
    exact hb
  let ι := Fin (n+1) ⊕ Fin (n+1)
  let P := Measure.pi (fun _ : ι => constructedScalarMeasure)
  let D : ι → Time → (ι → ConstructedScalarSample) → ℝ := finiteBrownianCopy constructedScalarBrownian
  have hBm (t : Time) : Measurable (constructedScalarBrownian t) :=
    ((constructedScalarBrownian_adapted t).mono (constructedScalarFiltration.le t)).measurable
  have hD (i : ι) : IsBrownianReal (D i) P :=
    finiteBrownianCopy_isBrownianReal constructedScalarMeasure constructedScalarBrownian
      constructedScalarBrownian_isBrownianReal i
  have hDm (i : ι) (t : Time) : Measurable (D i t) := (hBm t).comp (measurable_pi_apply i)
  have hDi : iIndepFun (fun i ω t => D i t ω) P :=
    finiteBrownianCopy_iIndepFun_paths constructedScalarMeasure constructedScalarBrownian hBm
  let : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  obtain ⟨z₀,C,μ,F,hμ,hSDER,_,hInd,hFresh,hRank,_,_,_,hXPhys,hYJPhys,hXInit,_,hJInit,
      ⟨J,hJm,hJK,hJM⟩,hXM,hYM⟩ :=
    actualFellerEqualContinuousCoupling_nonregular_BC (wideBesqDualFamily hν hRate.1)
      (wideBesqPrimalAsDualFamily hν hRate.1) (wideBesqDual_regularOn hν hRate.1)
      constructedScalarFiltration_null_initial zero_lt_one (by norm_num : (0 : ℝ) < 1/2)
      P D hD hDm hDi x₀ (∑ i, (rate i - θ))
      (fun x => ENNReal.ofReal (relativeDeterminantH (besselPhi ν) rate θ x.val))
      zero_lt_one (wideBesqDual_lower_nonentrance hν hRate.1) (wideBesqDual_upper_nonarrival hν hRate.1)
      Ly Lb 2 hyb hDouble hρ (fun s hs r hr _ => hNoise s hs r hr)
      hh hPos (wideBesqEqual_lower_eigen hν hRate) hNorm
  exact ⟨J,hJK⟩

def wideBesqEqualPairTransitionFamily {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row (n+1)) (hRate : orderedParametersBelow rate θ)
    (x₀ : interiorStrictChamber (Ioi 0) (n+1)) : MarkovTransitionFamily (BesqEqualLive (n+1)) :=
  (exists_wideBesqEqualPairTransitionFamily hν rate hRate x₀).choose

theorem wideBesqEqualPairTransitionFamily_kernel {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row (n+1)) (hRate : orderedParametersBelow rate θ)
    (x₀ : interiorStrictChamber (Ioi 0) (n+1)) (s t : Time) :
    (wideBesqEqualPairTransitionFamily hν rate hRate x₀).kernel s t =
      wideBesqEqualPairKernel hν hRate.1 rate (t-s) :=
  (exists_wideBesqEqualPairTransitionFamily hν rate hRate x₀).choose_spec s t

end MatrixBMDrift
