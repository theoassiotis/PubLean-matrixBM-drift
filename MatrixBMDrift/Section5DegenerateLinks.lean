module

public import MatrixBMDrift.Section5DegenerateSemigroups

/-! Normalized live-pair and projected lower links for the unperturbed
array; these are (44) and (45) with the literal speed and scale densities. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace MatrixBMDrift

abbrev DegenerateEqualPair (n : ℕ) :=
  interlacingLiveSet {z : Row (n+1) × Row (n+1) |
    InterlacingDiffusions.equalInterlaces z.1 z.2} (Ioi 0) (Ioi 0)

abbrev DegenerateUnequalPair (n : ℕ) :=
  interlacingLiveSet {z : Row (n+2) × Row (n+1) |
    InterlacingDiffusions.unequalInterlaces z.1 z.2} (Ioi 0) (Ioi 0)

def degenerateEqualFibreKernel (a b : ℝ → ℝ) (n : ℕ) :
    Kernel (interiorStrictChamber (Ioi 0) (n+1)) (DegenerateEqualPair n) :=
  physicalWeightedFibreKernel isOpen_Ioi (isClosed_equalInterlacing (n+1)) (degenerateSpeed a b)

def degenerateUnequalFibreKernel (a b : ℝ → ℝ) (n : ℕ) :
    Kernel (interiorStrictChamber (Ioi 0) (n+2)) (DegenerateUnequalPair n) :=
  physicalWeightedFibreKernel isOpen_Ioi (isClosed_unequalInterlacing (n+1)) (degenerateScale a b)

instance degenerateEqualFibreKernel_isSFinite (a b : ℝ → ℝ) (n : ℕ) :
    IsSFiniteKernel (degenerateEqualFibreKernel a b n) :=
  physicalWeightedFibreKernel_isSFinite isOpen_Ioi (isClosed_equalInterlacing (n+1))
    (fun _ => ENNReal.ofReal_ne_top)

instance degenerateUnequalFibreKernel_isSFinite (a b : ℝ → ℝ) (n : ℕ) :
    IsSFiniteKernel (degenerateUnequalFibreKernel a b n) :=
  physicalWeightedFibreKernel_isSFinite isOpen_Ioi (isClosed_unequalInterlacing (n+1))
    (fun _ => ENNReal.ofReal_ne_top)

def degenerateEqualLink (a b : ℝ → ℝ) (n : ℕ) :
    Kernel (interiorStrictChamber (Ioi 0) (n+1)) (DegenerateEqualPair n) :=
  normalizedLink (degenerateEqualFibreKernel a b n) (degeneratePrimalWeight a b n ∘ liveYProjection)

def degenerateUnequalLink (a b : ℝ → ℝ) (n : ℕ) :
    Kernel (interiorStrictChamber (Ioi 0) (n+2)) (DegenerateUnequalPair n) :=
  normalizedLink (degenerateUnequalFibreKernel a b n) (degenerateDualWeight a b n ∘ liveYProjection)

theorem degenerateEqualLink_markov {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b) (n : ℕ) :
    IsMarkovKernel (degenerateEqualLink a b n) :=
  isMarkovKernel_normalizedLink _ ((measurable_degeneratePrimalWeight a b n).comp measurable_liveYProjection)
    (degenerateDualWeight_pos_finite R hE n)

theorem degenerateUnequalLink_markov {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b) (n : ℕ) :
    IsMarkovKernel (degenerateUnequalLink a b n) :=
  isMarkovKernel_normalizedLink _ ((measurable_degenerateDualWeight a b n).comp measurable_liveYProjection)
    (degeneratePrimalWeight_pos_finite R hE (n+1))

theorem degenerateEqualLink_eq_actual {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (n : ℕ) :
    let L := physicalWeightedFibreKernel R.dual.isOpen (isClosed_equalInterlacing (n+1))
      (actualPhysicalDualSpeed (Ioi 0) a (fun z => deriv a z-b z) 1 (1/(a 1*1)))
    letI : IsSFiniteKernel L := physicalWeightedFibreKernel_isSFinite R.dual.isOpen
      (isClosed_equalInterlacing (n+1)) actualPhysicalDualSpeed_ne_top
    degenerateEqualLink a b n = normalizedLink L (degeneratePrimalWeight a b n ∘ liveYProjection) := by
  dsimp only
  letI := physicalWeightedFibreKernel_isSFinite R.dual.isOpen (isClosed_equalInterlacing (n+1))
    (actualPhysicalDualSpeed_ne_top (I := Ioi 0) (a := a) (b := fun z => deriv a z-b z) (c := 1) (k := 1/(a 1*1)))
  ext x : 1
  rw [show degenerateEqualLink a b n x =
      ((degenerateEqualFibreKernel a b n) x).withDensity
        (fun z => (degeneratePrimalWeight a b n ∘ liveYProjection) z /
          kernelNormalizer (degenerateEqualFibreKernel a b n)
            (degeneratePrimalWeight a b n ∘ liveYProjection) x) from
      normalizedLink_apply _ ((measurable_degeneratePrimalWeight a b n).comp measurable_liveYProjection) x,
    normalizedLink_apply _ ((measurable_degeneratePrimalWeight a b n).comp measurable_liveYProjection)]
  simp only [degenerateEqualFibreKernel, degenerateSpeed_eq_actual R]

theorem degenerateUnequalLink_eq_actual (a b : ℝ → ℝ) (n : ℕ) :
    let L := physicalWeightedFibreKernel isOpen_Ioi (isClosed_unequalInterlacing (n+1))
      (actualPhysicalDualSpeed (Ioi 0) a b 1 1)
    letI : IsSFiniteKernel L := physicalWeightedFibreKernel_isSFinite isOpen_Ioi
      (isClosed_unequalInterlacing (n+1)) actualPhysicalDualSpeed_ne_top
    degenerateUnequalLink a b n = normalizedLink L (degenerateDualWeight a b n ∘ liveYProjection) := by
  dsimp only
  letI := physicalWeightedFibreKernel_isSFinite (isOpen_Ioi (a := (0 : ℝ))) (isClosed_unequalInterlacing (n+1))
    (actualPhysicalDualSpeed_ne_top (I := Ioi 0) (a := a) (b := b) (c := 1) (k := 1))
  ext x : 1
  rw [show degenerateUnequalLink a b n x =
      ((degenerateUnequalFibreKernel a b n) x).withDensity
        (fun z => (degenerateDualWeight a b n ∘ liveYProjection) z /
          kernelNormalizer (degenerateUnequalFibreKernel a b n)
            (degenerateDualWeight a b n ∘ liveYProjection) x) from
      normalizedLink_apply _ ((measurable_degenerateDualWeight a b n).comp measurable_liveYProjection) x,
    normalizedLink_apply _ ((measurable_degenerateDualWeight a b n).comp measurable_liveYProjection)]
  simp only [degenerateUnequalFibreKernel, degenerateScale_eq_actual]

end MatrixBMDrift
