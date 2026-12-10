module

public import MatrixBMDrift.Section4LocalTimeMeasurability
public import InterlacingDiffusions.Reflection.WeightedStieltjesRegulator
public import LaguerreEvolution.Internal.UniformTimeWeightSum
public import InterlacingDiffusions.Analysis.VandermondeContactCurvature

/-! Genuine Stieltjes primitives of nonnegative continuous time densities.
The normalization is linked to ordinary real-time integration by equality of
the actual uniform sums, not by declaring a regulator to be local time. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal ENNReal Topology
open InterlacingDiffusions.Reflection LaguerreGeneral.Internal

namespace MatrixBMDrift

/-- The ordinary nonnegative time clock, as an actual Stieltjes function. -/
def positiveTimeClock : StieltjesFunction ℝ≥0 where
  toFun t := (t : ℝ)
  mono' := fun _s _t hst => NNReal.coe_le_coe.mpr hst
  right_continuous' _ := continuous_subtype_val.continuousAt.continuousWithinAt

@[simp] theorem positiveTimeClock_apply (t : ℝ≥0) : positiveTimeClock t = (t : ℝ) := rfl

theorem continuous_positiveTimeClock : Continuous positiveTimeClock := continuous_subtype_val

/-- Integrating against the actual time-clock Stieltjes measure is ordinary
real-time integration, with the source convention for `toNNReal`. -/
theorem integral_positiveTimeClock (f : ℝ≥0 → ℝ) (hf : Continuous f) (T : ℝ≥0) :
    (∫ t in Icc 0 T, f t ∂positiveTimeClock.measure) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), f r.toNNReal := by
  have htime (n i : ℕ) : uniformTime T (n+1) i = uniformItoTime T n i := by
    simp only [uniformTime,uniformItoTime,Nat.cast_add,Nat.cast_one]
    ring
  have hmesh (n : ℕ) : uniformStieltjesSum positiveTimeClock f T (n+1) =
      uniformTimeWeightSum (fun t (_ : Unit) => f t) T n () := by
    simp only [uniformStieltjesSum,uniformTimeWeightSum,positiveTimeClock_apply,htime]
  have hS := (tendsto_uniformStieltjesSum positiveTimeClock continuous_positiveTimeClock
    hf.continuousOn (T := T)).comp (tendsto_add_atTop_nat 1)
  have hR := uniformTimeWeightSum_tendsto (fun t (_ : Unit) => f t) T () hf
  exact tendsto_nhds_unique (by simpa only [Function.comp_def,hmesh] using hS) hR

/-- Actual cumulative integral of a continuous nonnegative time density. -/
def timeDensityPrimitive (f : ℝ≥0 → ℝ) (hf : Continuous f) (hfpos : ∀ t, 0 ≤ f t) :
    StieltjesFunction ℝ≥0 :=
  weightedStieltjesRegulator positiveTimeClock continuous_positiveTimeClock f hf hfpos

theorem timeDensityPrimitive_apply (f : ℝ≥0 → ℝ) (hf : Continuous f)
    (hfpos : ∀ t, 0 ≤ f t) (T : ℝ≥0) :
    timeDensityPrimitive f hf hfpos T = ∫ r in Ioc (0 : ℝ) (T : ℝ), f r.toNNReal :=
  integral_positiveTimeClock f hf T

theorem continuous_timeDensityPrimitive (f : ℝ≥0 → ℝ) (hf : Continuous f)
    (hfpos : ∀ t, 0 ≤ f t) : Continuous (timeDensityPrimitive f hf hfpos) :=
  continuous_weightedStieltjesRegulator positiveTimeClock continuous_positiveTimeClock f hf hfpos

/-- Continuous cutoffs of the primitive integrate to the literal weighted
time density, including curvature times its Brownian bracket coefficient. -/
theorem integral_timeDensityPrimitive (f : ℝ≥0 → ℝ) (hf : Continuous f)
    (hfpos : ∀ t, 0 ≤ f t) (g : ℝ≥0 → ℝ) (hg : Continuous g) (T : ℝ≥0) :
    (∫ t in Icc 0 T, g t ∂(timeDensityPrimitive f hf hfpos).measure) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), f r.toNNReal*g r.toNNReal := by
  rw [timeDensityPrimitive,weightedStieltjesRegulator_measure]
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    hf.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun t => ENNReal.ofReal_lt_top) _ measurableSet_Icc]
  simp only [ENNReal.toReal_ofReal (hfpos _),smul_eq_mul]
  exact integral_positiveTimeClock (fun t => f t*g t) (hf.mul hg) T

end MatrixBMDrift
