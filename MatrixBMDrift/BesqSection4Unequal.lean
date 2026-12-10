module

public import MatrixBMDrift.BesqSection4UnequalSpectral
public import MatrixBMDrift.BesqPrimalLifetime

/-! Actual unequal Section 4 normalized kernel intertwining and upper
semigroup for wide BESQ. These consume the pinned nonregular Feller results.
An arbitrary initial upper law still requires its stochastic mixture adapter. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift

abbrev BesqUnequalLive (n : ℕ) := interlacingLiveSet
  {z : Row (n+1) × Row n | InterlacingDiffusions.unequalInterlaces z.1 z.2} (Ioi 0) (Ioi 0)

def wideBesqUnequalPhysicalKernel (ν θ : ℝ) (n : ℕ) :
    Kernel (interiorStrictChamber (Ioi 0) (n+1)) (BesqUnequalLive n) :=
  physicalWeightedFibreKernel isOpen_Ioi (isClosed_unequalInterlacing n)
    (actualPhysicalDualSpeed (Ioi 0) (fun x => 2*x)
      (wideDrift (fun x => 2*x) (fun _ => 2*(ν+1)) (besselPhi ν θ)) 1 1)


instance wideBesqUnequalPhysicalKernel_isSFinite (ν θ : ℝ) (n : ℕ) :
    IsSFiniteKernel (wideBesqUnequalPhysicalKernel ν θ n) :=
  physicalWeightedFibreKernel_isSFinite isOpen_Ioi (isClosed_unequalInterlacing n)
    (actualPhysicalDualSpeed_ne_top (I := Ioi 0) (a := fun x => 2*x)
      (b := wideDrift (fun x => 2*x) (fun _ => 2*(ν+1)) (besselPhi ν θ)) (c := 1) (k := 1))

def wideBesqUnequalNormalizer {n : ℕ} (ν : ℝ) (rate : Row n) (θ : ℝ) :=
  kernelNormalizer (wideBesqUnequalPhysicalKernel ν θ n)
    ((fun x : interiorStrictChamber (Ioi 0) n => ENNReal.ofReal (wideBesqUnequalWeight ν rate θ x.val))
      ∘ liveYProjection)

def wideBesqUnequalLink {n : ℕ} (ν : ℝ) (rate : Row n) (θ : ℝ) :
    Kernel (interiorStrictChamber (Ioi 0) (n+1)) (BesqUnequalLive n) :=
  normalizedLink (wideBesqUnequalPhysicalKernel ν θ n)
    ((fun x : interiorStrictChamber (Ioi 0) n => ENNReal.ofReal (wideBesqUnequalWeight ν rate θ x.val))
      ∘ liveYProjection)

theorem wideBesqUnequal_lowerSigma {ν θ : ℝ} (hν : 0 ≤ ν) (hθ : 0 ≤ θ) :
    scalarFellerLowerSigma (fun x => 2*x)
      (wideDrift (fun x => 2*x) (fun _ => 2*(ν+1)) (besselPhi ν θ)) (Ioi 0) 1 1 1 = ⊤ :=
  ((entranceZeroNaturalInfinity_wideBessel hν hθ).interlacing_nonregular_bounds
    (wideBesq_regularOn hν hθ)).1

theorem wideBesqUnequal_upperSigma {ν θ : ℝ} (hν : 0 ≤ ν) (hθ : 0 ≤ θ) :
    scalarFellerUpperSigma (fun x => 2*x)
      (wideDrift (fun x => 2*x) (fun _ => 2*(ν+1)) (besselPhi ν θ)) (Ioi 0) 1 1 1 = ⊤ :=
  ((entranceZeroNaturalInfinity_wideBessel hν hθ).interlacing_nonregular_bounds
    (wideBesq_regularOn hν hθ)).2.1

/-- The genuine primal KM kernel transformed by the exact fibre normalizer. -/
def wideBesqUnequalUpperKernel {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν) (hθ : 0 ≤ θ)
    (rate : Row n) (t : Time) :
    Kernel (interiorStrictChamber (Ioi 0) (n+1)) (interiorStrictChamber (Ioi 0) (n+1)) :=
  actualFellerKMDoobKernel (wideBesqPrimalLifetimeFamily hν hθ) (wideBesq_regularOn hν hθ)
    constructedScalarFiltration_null_initial zero_lt_one (show (0 : ℝ) < 1 from zero_lt_one)
    t (fellerDoobEigenvalue (∑ i, (rate i - θ)) t) (wideBesqUnequalNormalizer ν rate θ)

/-- The actual nonregular unequal block kernel transformed only in its
lower row, with all scalar families and endpoint premises constructed. -/
def wideBesqUnequalPairKernel {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν) (hθ : 0 ≤ θ)
    (rate : Row n) (t : Time) : Kernel (BesqUnequalLive n) (BesqUnequalLive n) :=
  actualUnequalFellerYDoobKernel (wideBesqPrimalLifetimeFamily hν hθ) (wideBesqDualFamily hν hθ)
    (wideBesq_regularOn hν hθ) constructedScalarFiltration_null_initial zero_lt_one
    (show (0 : ℝ) < 1 from zero_lt_one) zero_lt_one
    (wideBesqUnequal_lowerSigma hν hθ) (wideBesqUnequal_upperSigma hν hθ)
    t (fellerDoobEigenvalue (∑ i, (rate i - θ)) t)
    (fun x => ENNReal.ofReal (wideBesqUnequalWeight ν rate θ x.val))

/-- The pinned normalized unequal intertwining (27), now for the actual
wide-BESQ families with their proved spectral identity and static inputs. -/
theorem wideBesqUnequal_weightedDoob_intertwining {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row n) (hrate : orderedParametersBelow rate θ) (t : Time) :
    IsMarkovKernel (wideBesqUnequalLink ν rate θ) ∧
      IsMarkovKernel (wideBesqUnequalUpperKernel hν hrate.1 rate t) ∧
      IsMarkovKernel (wideBesqUnequalPairKernel hν hrate.1 rate t) ∧
      wideBesqUnequalLink ν rate θ ∘ₖ wideBesqUnequalUpperKernel hν hrate.1 rate t =
        wideBesqUnequalPairKernel hν hrate.1 rate t ∘ₖ wideBesqUnequalLink ν rate θ := by
  obtain ⟨hh,hPos,hNorm⟩ := wideBesqUnequal_static_inputs hν rate hrate
  have hEigen : ∀ x, ∫⁻ y, ENNReal.ofReal (wideBesqUnequalWeight ν rate θ y.val)
      ∂actualFellerKMKernel (wideBesqDualFamily hν hrate.1) (wideBesq_regularOn hν hrate.1).dual
        constructedScalarFiltration_null_initial zero_lt_one
        (one_div_pos.mpr (mul_pos ((wideBesq_regularOn hν hrate.1).positive 1 zero_lt_one)
          (show (0 : ℝ) < 1 from zero_lt_one))) t x =
        fellerDoobEigenvalue (∑ i, (rate i - θ)) t * ENNReal.ofReal (wideBesqUnequalWeight ν rate θ x.val) := by
    intro x
    simpa only [show (1 : ℝ)/((2*1)*1) = 1/2 by norm_num] using
      wideBesqUnequal_KM_eigenintegral hν rate hrate t x
  exact actualFellerUnequalWeightedDoob_intertwining (wideBesqPrimalLifetimeFamily hν hrate.1)
    (wideBesqDualFamily hν hrate.1) (wideBesq_regularOn hν hrate.1)
    constructedScalarFiltration_null_initial zero_lt_one (show (0 : ℝ) < 1 from zero_lt_one)
    zero_lt_one (wideBesqUnequal_lowerSigma hν hrate.1) (wideBesqUnequal_upperSigma hν hrate.1)
    t (∑ i, (rate i - θ)) _ hh hPos hEigen hNorm

/-- The pinned upper-normalizer theorem supplies the actual upper Markov
semigroup and its exact all-time eigenintegral. -/
theorem wideBesqUnequal_upperNormalizer_semigroup {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row n) (hrate : orderedParametersBelow rate θ) :
    (∀ t x, ∫⁻ y, wideBesqUnequalNormalizer ν rate θ y
      ∂actualFellerKMKernel (wideBesqPrimalLifetimeFamily hν hrate.1) (wideBesq_regularOn hν hrate.1)
        constructedScalarFiltration_null_initial zero_lt_one (show (0 : ℝ) < 1 from zero_lt_one) t x =
        fellerDoobEigenvalue (∑ i, (rate i - θ)) t * wideBesqUnequalNormalizer ν rate θ x) ∧
      wideBesqUnequalUpperKernel hν hrate.1 rate 0 = Kernel.id ∧
      (∀ t, IsMarkovKernel (wideBesqUnequalUpperKernel hν hrate.1 rate t)) ∧
      ∀ s t, wideBesqUnequalUpperKernel hν hrate.1 rate (s+t) =
        wideBesqUnequalUpperKernel hν hrate.1 rate t ∘ₖ wideBesqUnequalUpperKernel hν hrate.1 rate s := by
  obtain ⟨hh,hPos,hNorm⟩ := wideBesqUnequal_static_inputs hν rate hrate
  have hEigen : ∀ t x, ∫⁻ y, ENNReal.ofReal (wideBesqUnequalWeight ν rate θ y.val)
      ∂actualFellerKMKernel (wideBesqDualFamily hν hrate.1) (wideBesq_regularOn hν hrate.1).dual
        constructedScalarFiltration_null_initial zero_lt_one
        (one_div_pos.mpr (mul_pos ((wideBesq_regularOn hν hrate.1).positive 1 zero_lt_one)
          (show (0 : ℝ) < 1 from zero_lt_one))) t x =
        fellerDoobEigenvalue (∑ i, (rate i - θ)) t * ENNReal.ofReal (wideBesqUnequalWeight ν rate θ x.val) := by
    intro t x
    simpa only [show (1 : ℝ)/((2*1)*1) = 1/2 by norm_num] using
      wideBesqUnequal_KM_eigenintegral hν rate hrate t x
  exact actualFellerUnequalUpperNormalizer_semigroup (wideBesqPrimalLifetimeFamily hν hrate.1)
    (wideBesqDualFamily hν hrate.1) (wideBesq_regularOn hν hrate.1)
    constructedScalarFiltration_null_initial zero_lt_one (show (0 : ℝ) < 1 from zero_lt_one)
    zero_lt_one (wideBesqUnequal_lowerSigma hν hrate.1) (wideBesqUnequal_upperSigma hν hrate.1)
    (∑ i, (rate i - θ)) _ hh hEigen hNorm


/-- The actual upstream fibre normalizer is the literal upper determinant
ratio from Proposition 4.8, without an undetermined scale factor. -/
theorem wideBesqUnequalNormalizer_eq {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row n) (hrate : orderedParametersBelow rate θ)
    (y : interiorStrictChamber (Ioi 0) (n+1)) :
    wideBesqUnequalNormalizer ν rate θ y = ENNReal.ofReal
      (relativeDeterminantH (besselPhi ν) (appendParameter rate θ) θ y.val) := by
  obtain ⟨D,hI,ha,hb,hp,hψ,hD⟩ := exists_besq_admissibleInteriorDiffusionFamily
    (2*(ν+1)) (by linarith)
  have hνeq : (2*(ν+1))/2-1 = ν := by ring
  rw [hνeq] at hp hψ
  have hE : EntranceZeroNaturalInfinity D.a D.b := by
    rw [ha,hb]
    exact entranceZeroNaturalInfinity_bessel hν
  have hs := upstreamUnequal_kernelNormalizer hI hD.1 (hD.2 0 le_rfl) hE hrate
    (fun i => hD.2 (rate i) (hrate.2.2 i).1) (hD.2 θ hrate.1) y
  simpa only [ha,hb,hψ,wideBesqUnequalNormalizer,wideBesqUnequalPhysicalKernel,
    wideBesqUnequalWeight,unequalLinkNormalizer] using hs

/-- The actual normalized physical link has exactly the paper's lower
fibre density after the lower-coordinate readout. -/
theorem wideBesqUnequalLink_map_lower {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row n) (hrate : orderedParametersBelow rate θ)
    (y : interiorStrictChamber (Ioi 0) (n+1)) :
    (wideBesqUnequalLink ν rate θ y).map (fun z : BesqUnequalLive n => z.val.2) =
      densityOn volume {x : Row n | x ∈ positiveChamber n ∧ unequalInterlaces x y.val}
        (fun x => wideBesqUnequalWeight ν rate θ x *
          (∏ i, scaleDensity (fun z => 2*z)
            (wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν θ)) (x i)) /
          relativeDeterminantH (besselPhi ν) (appendParameter rate θ) θ y.val) := by
  obtain ⟨D,hI,ha,hb,hp,hψ,hD⟩ := exists_besq_admissibleInteriorDiffusionFamily
    (2*(ν+1)) (by linarith)
  have hνeq : (2*(ν+1))/2-1 = ν := by ring
  rw [hνeq] at hp hψ
  have hE : EntranceZeroNaturalInfinity D.a D.b := by
    rw [ha,hb]
    exact entranceZeroNaturalInfinity_bessel hν
  have hs := upstreamUnequal_normalizedLink_map_lower hI hD.1 (hD.2 0 le_rfl) hE hrate
    (fun i => hD.2 (rate i) (hrate.2.2 i).1) (hD.2 θ hrate.1) y
  simpa only [ha,hb,hψ,wideBesqUnequalLink,wideBesqUnequalPhysicalKernel,
    wideBesqUnequalWeight,unequalLevelLink,unequalLinkWeight,unequalLinkNormalizer] using hs

/-- The constructed upper Doob kernels form an actual Markov semigroup. -/
def wideBesqUnequalUpperSemigroup {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row n) (hrate : orderedParametersBelow rate θ) :
    MarkovSemigroup (interiorStrictChamber (Ioi 0) (n+1)) where
  kernel := wideBesqUnequalUpperKernel hν hrate.1 rate
  isMarkov := (wideBesqUnequal_upperNormalizer_semigroup hν rate hrate).2.2.1
  zero := (wideBesqUnequal_upperNormalizer_semigroup hν rate hrate).2.1
  add := (wideBesqUnequal_upperNormalizer_semigroup hν rate hrate).2.2.2

end MatrixBMDrift
