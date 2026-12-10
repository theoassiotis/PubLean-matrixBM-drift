module

public import MatrixBMDrift.Section5DegenerateProjectionsSupplied
public import InterlacingDiffusions.Stochastic.RandomInitialEqualContinuousCoupling
public import InterlacingDiffusions.Stochastic.RandomInitialUnequalContinuousCoupling

/-! Authentic fixed-start reflected references for the degenerate pair transitions. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon
attribute [local instance] constructedScalarMeasure_probability
namespace MatrixBMDrift
variable {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))

include R hE hYW hYWD

theorem exists_degenerateEqualPairTransitionFamily {n : ℕ}
    (x : interiorStrictChamber (Ioi 0) (n+1)) :
    ∃ J : MarkovTransitionFamily (DegenerateEqualPair n),
      ∀ s t, J.kernel s t = degenerateEqualPairKernel R hE n (t-s) := by
  obtain ⟨ρ,Lb,_,_,hρ,hb,hNoise⟩ := hYW.pinnedCompatibility
  obtain ⟨ρd,Ly,_,_,hρd,hyb,hNoiseD⟩ := hYWD.pinnedCompatibility
  have hbnd := hE.interlacing_nonregular_bounds R
  have hDouble : LipschitzOnWith Lb (fun z => deriv a z-(deriv a z-b z)) (Ioi 0) := by
    rw [← degenerate_doubleDual]
    exact hb
  let ι := Fin (n+1) ⊕ Fin (n+1)
  let P := Measure.pi (fun _ : ι => constructedScalarMeasure)
  let driver : ι → Time → (ι → ConstructedScalarSample) → ℝ := finiteBrownianCopy constructedScalarBrownian
  have hBm (t : Time) : Measurable (constructedScalarBrownian t) :=
    ((constructedScalarBrownian_adapted t).mono (constructedScalarFiltration.le t)).measurable
  have hD (i : ι) : IsBrownianReal (driver i) P :=
    finiteBrownianCopy_isBrownianReal constructedScalarMeasure constructedScalarBrownian
      constructedScalarBrownian_isBrownianReal i
  have hDm (i : ι) (t : Time) : Measurable (driver i t) := (hBm t).comp (measurable_pi_apply i)
  have hDi : iIndepFun (fun i ω t => driver i t ω) P :=
    finiteBrownianCopy_iIndepFun_paths constructedScalarMeasure constructedScalarBrownian hBm
  let : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨J,_,hJK,_⟩,_,_⟩ :=
    actualFellerEqualContinuousCoupling_nonregular_BC
      (degenerateDualFamily R) (degeneratePrimalAsDualFamily R) R.dual
      constructedScalarFiltration_null_initial (by norm_num) (degenerate_dualScale_pos R)
      P driver hD hDm hDi x 0 (degeneratePrimalWeight a b n)
      (by norm_num) hbnd.2.2.1 hbnd.2.2.2 Ly Lb 2 hyb hDouble hρ
      (fun s hs r hr _ => hNoise s hs r hr)
      (measurable_degeneratePrimalWeight a b n) (degeneratePrimalWeight_pos_finite R hE n)
      (degenerate_equal_lower_eigen R hE n)
      (by rw [degenerate_equal_normalizer R]; exact degenerateDualWeight_pos_finite R hE n)
  refine ⟨J, fun s t => ?_⟩
  simpa only [degenerateEqualPairKernel, actualEqualFellerYDoobKernel, fellerDoobEigenvalue_zero_rate] using hJK s t

def degenerateEqualPairTransitionFamily {n : ℕ} (x : interiorStrictChamber (Ioi 0) (n+1)) :
    MarkovTransitionFamily (DegenerateEqualPair n) :=
  (exists_degenerateEqualPairTransitionFamily R hE hYW hYWD x).choose

theorem degenerateEqualPairTransitionFamily_kernel {n : ℕ}
    (x : interiorStrictChamber (Ioi 0) (n+1)) (s t : Time) :
    (degenerateEqualPairTransitionFamily R hE hYW hYWD x).kernel s t =
      degenerateEqualPairKernel R hE n (t-s) :=
  (exists_degenerateEqualPairTransitionFamily R hE hYW hYWD x).choose_spec s t

theorem exists_degenerateUnequalPairTransitionFamily {n : ℕ}
    (x : interiorStrictChamber (Ioi 0) (n+2)) :
    ∃ J : MarkovTransitionFamily (DegenerateUnequalPair n),
      ∀ s t, J.kernel s t = degenerateUnequalPairKernel R hE n (t-s) := by
  obtain ⟨ρ,Lb,_,_,hρ,hb,hNoise⟩ := hYW.pinnedCompatibility
  obtain ⟨ρd,Ly,_,_,hρd,hyb,hNoiseD⟩ := hYWD.pinnedCompatibility
  have hbnd := hE.interlacing_nonregular_bounds R
  let ι := Fin (n+2) ⊕ Fin (n+1)
  let P := Measure.pi (fun _ : ι => constructedScalarMeasure)
  let driver : ι → Time → (ι → ConstructedScalarSample) → ℝ := finiteBrownianCopy constructedScalarBrownian
  have hBm (t : Time) : Measurable (constructedScalarBrownian t) :=
    ((constructedScalarBrownian_adapted t).mono (constructedScalarFiltration.le t)).measurable
  have hD (i : ι) : IsBrownianReal (driver i) P :=
    finiteBrownianCopy_isBrownianReal constructedScalarMeasure constructedScalarBrownian
      constructedScalarBrownian_isBrownianReal i
  have hDm (i : ι) (t : Time) : Measurable (driver i t) := (hBm t).comp (measurable_pi_apply i)
  have hDi : iIndepFun (fun i ω t => driver i t ω) P :=
    finiteBrownianCopy_iIndepFun_paths constructedScalarMeasure constructedScalarBrownian hBm
  let : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨J,_,hJK,_⟩,_,_⟩ :=
    actualFellerUnequalContinuousCoupling_nonregular_BC
      (degeneratePrimalFamily R) (degenerateDualFamily R) R
      constructedScalarFiltration_null_initial (by norm_num) (by norm_num)
      P driver hD hDm hDi x 0 (degenerateDualWeight a b n)
      (by norm_num) hbnd.1 hbnd.2.1 Lb Ly 2 hb hyb hρ
      (fun s hs r hr _ => hNoise s hs r hr)
      (measurable_degenerateDualWeight a b n) (degenerateDualWeight_pos_finite R hE n)
      (degenerate_unequal_lower_eigen R hE n)
      (by rw [degenerate_unequal_normalizer R]; exact degeneratePrimalWeight_pos_finite R hE (n+1))
  refine ⟨J, fun s t => ?_⟩
  simpa only [degenerateUnequalPairKernel, actualUnequalFellerYDoobKernel, fellerDoobEigenvalue_zero_rate] using hJK s t

def degenerateUnequalPairTransitionFamily {n : ℕ} (x : interiorStrictChamber (Ioi 0) (n+2)) :
    MarkovTransitionFamily (DegenerateUnequalPair n) :=
  (exists_degenerateUnequalPairTransitionFamily R hE hYW hYWD x).choose

theorem degenerateUnequalPairTransitionFamily_kernel {n : ℕ}
    (x : interiorStrictChamber (Ioi 0) (n+2)) (s t : Time) :
    (degenerateUnequalPairTransitionFamily R hE hYW hYWD x).kernel s t =
      degenerateUnequalPairKernel R hE n (t-s) :=
  (exists_degenerateUnequalPairTransitionFamily R hE hYW hYWD x).choose_spec s t

end MatrixBMDrift
