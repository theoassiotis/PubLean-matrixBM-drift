module

public import MatrixBMDrift.BesqSection4UnequalPaths
public import MatrixBMDrift.Section4InitialReadout

/-! The actual lower dual Doob density and retained-label ambient-to-typed
Markov readout used by the arbitrary-upper-start unequal adapter. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Filter MeasureTheory ProbabilityTheory Function TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift

/-- The actual lower dual Doob kernel has the literal killed-dual
conditioned density, with no measurability assumption outside the chamber. -/
theorem wideBesqUnequalLowerKernel_hasDensityOn {m : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row m) (hrate : orderedParametersBelow rate θ) {t : Time} (ht : 0 < t)
    (x : interiorStrictChamber (Ioi 0) m) :
    HasDensityOn ((wideBesqUnequalLowerKernel hν hrate.1 rate t x).map
      (Subtype.val : interiorStrictChamber (Ioi 0) m → Row m)) volume (positiveChamber m)
      (fun y => Real.exp (-(∑ i, (rate i - θ))*(t : ℝ)) *
        (wideBesqUnequalWeight ν rate θ y / wideBesqUnequalWeight ν rate θ x.val) *
        (Matrix.of fun i j : Fin m => wideBesqKilledDualDensity hν hrate.1 t (x.val i) (y j)).det) := by
  obtain ⟨hh,hPos,hNorm⟩ := wideBesqUnequal_static_inputs hν rate hrate
  let H := wideBesqUnequalWeight ν rate θ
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
    (wideBesqDualFamily hν hrate.1) (wideBesqDual_regularOn hν hrate.1) zero_lt_one
    (by norm_num : (0 : ℝ) < 1/2) G hG hGpos
    (fun y => ENNReal.ofReal (H y.val)) (fun y => by rw [heq y]) ht x
  apply hD.congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_positiveChamber m)] with y hy
  let Y : interiorStrictChamber (Ioi 0) m := ⟨y,by
    rw [← positiveChamber_eq_interiorStrictChamber]
    exact hy⟩
  rw [heq x,heq Y]
  change (Matrix.of fun i j : Fin m => wideBesqKilledDualDensity hν hrate.1 t (x.val i) (y j)).det *
    (Real.exp (-(∑ i, (rate i - θ))*(t : ℝ)) *
      (wideBesqUnequalWeight ν rate θ y / wideBesqUnequalWeight ν rate θ x.val)) = _
  ring

/-- Equality of the ambient density identifies the mapped actual lower
transition on each positive state, including time zero. -/
theorem wideBesqUnequal_lower_kernel_readout {m : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row m) (hrate : orderedParametersBelow rate θ)
    (Q : MarkovSemigroup (Row m))
    (hDensity : ∀ x ∈ positiveChamber m, ∀ t : Time, 0 < t →
      HasDensityOn (Q.kernel t x) volume (positiveChamber m)
        (fun y => Real.exp (-(∑ i, (rate i - θ))*(t : ℝ)) *
          (wideBesqUnequalWeight ν rate θ y / wideBesqUnequalWeight ν rate θ x) *
          (Matrix.of fun i j : Fin m => wideBesqKilledDualDensity hν hrate.1 t (x i) (y j)).det))
    (y₀ : interiorStrictChamber (Ioi 0) m) (t : Time) (x : Row m) (hx : x ∈ positiveChamber m) :
    (Q.kernel t x).map (observationIn y₀ id) =
      (wideBesqUnequalLowerSemigroup hν rate hrate).kernel t (observationIn y₀ id x) := by
  exact chamberKernel_readout_of_common_density Q (wideBesqUnequalLowerSemigroup hν rate hrate) _
    hDensity (fun x _ ht => wideBesqUnequalLowerKernel_hasDensityOn hν rate hrate ht x) y₀ t x hx

/-- The paper's autonomous ambient lower law feeds the exact typed lower
Doob process, while retaining observation of the upper initial label. -/
theorem wideBesqUnequal_autonomous_lower_readout
    {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B] {m : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row m) (hrate : orderedParametersBelow rate θ)
    {P : Measure Ω} (X : Time → Ω → Row m) (label : Ω → B) (Q : MarkovSemigroup (Row m))
    (hAut : HasMarkovLawIn P X Q (fun s => naturalPast X s ⊔ MeasurableSpace.comap label inferInstance))
    (hStay : ∀ t, ∀ᵐ ω ∂P, X t ω ∈ positiveChamber m)
    (hDensity : ∀ x ∈ positiveChamber m, ∀ t : Time, 0 < t →
      HasDensityOn (Q.kernel t x) volume (positiveChamber m)
        (fun y => Real.exp (-(∑ i, (rate i - θ))*(t : ℝ)) *
          (wideBesqUnequalWeight ν rate θ y / wideBesqUnequalWeight ν rate θ x) *
          (Matrix.of fun i j : Fin m => wideBesqKilledDualDensity hν hrate.1 t (x i) (y j)).det))
    (y₀ : interiorStrictChamber (Ioi 0) m) :
    HasMarkovLawIn P (fun t ω => observationIn y₀ id (X t ω))
      (wideBesqUnequalLowerSemigroup hν rate hrate)
      (fun s => naturalPast (fun t ω => observationIn y₀ id (X t ω)) s ⊔
        MeasurableSpace.comap label inferInstance) := by
  exact HasMarkovLawIn.map_observation_retaining_label label hAut (observationIn y₀ id)
    (measurable_observationIn (isOpen_interiorStrictChamber isOpen_Ioi m).measurableSet y₀ measurable_id)
    (wideBesqUnequalLowerSemigroup hν rate hrate) (fun x => x ∈ positiveChamber m) hStay
    (wideBesqUnequal_lower_kernel_readout hν rate hrate Q hDensity y₀)

end MatrixBMDrift
