module

public import MatrixBMDrift.BesqReversedPrimalLifetime
public import MatrixBMDrift.BesqSection4KMDensity
public import MatrixBMDrift.BesqInteriorConditioning
public import MatrixBMDrift.TwoLevelDensities
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerWeightedDoobIntertwining

/-! The equal-width two-level transition for wide BESQ uses the actual
killed dual upper process and the conservative primal lower process. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift

/-- The physical equal-width weight and fibre normalizer are measurable
and strictly positive and finite on their source chamber. -/
theorem wideBesqEqual_static_inputs {ν θ : ℝ} (hν : 0 ≤ ν)
    {n : ℕ} {rate : Row n} (hRate : orderedParametersBelow rate θ) :
    let a : ℝ → ℝ := fun x => 2*x
    let d := wideBesqDualDrift ν θ
    let speed := actualPhysicalDualSpeed (Ioi 0) a d 1 (1/2)
    let L := physicalWeightedFibreKernel isOpen_Ioi (isClosed_equalInterlacing n) speed
    let h := fun x : interiorStrictChamber (Ioi 0) n =>
      ENNReal.ofReal (relativeDeterminantH (besselPhi ν) rate θ x.val)
    Measurable h ∧ (∀ x, 0 < h x ∧ h x < ∞) ∧
      ∀ y, 0 < kernelNormalizer L (h ∘ liveYProjection) y ∧
        kernelNormalizer L (h ∘ liveYProjection) y < ∞ := by
  let δ := 2*(ν+1)
  have hδ : 2 ≤ δ := by dsimp [δ]; linarith
  have hνδ : δ / 2 - 1 = ν := by dsimp [δ]; ring
  obtain ⟨D, hI, ha, hb, _, hψ, hD⟩ := exists_besq_admissibleInteriorDiffusionFamily δ hδ
  rw [hνδ] at hψ
  have he : EntranceZeroNaturalInfinity D.a D.b := by
    rw [ha, hb]
    exact entranceZeroNaturalInfinity_bessel hν
  have hS := upstreamEqual_static_inputs hI hD.1 (hD.2 0 le_rfl) he hRate
    (fun i => hD.2 (rate i) (hRate.2.2 i).1) (hD.2 θ hRate.1)
  intro a d speed L h
  dsimp only [L, speed, a, d, h]
  unfold wideBesqDualDrift
  simpa only [ha, hb, hψ, δ,
    show (1 : ℝ) / ((2*1)*1) = 1/2 by norm_num] using hS

/-- The lower relative determinant has the exact eigenvalue for the
actual equal-width lower killed kernel, at every time and chamber start. -/
theorem wideBesqEqual_lower_eigen {ν θ : ℝ} (hν : 0 ≤ ν)
    {n : ℕ} {rate : Row n} (hRate : orderedParametersBelow rate θ) :
    let R := (wideBesqDual_regularOn hν hRate.1).dual
    let G := wideBesqPrimalAsDualFamily hν hRate.1
    let kpos : (0 : ℝ) < 1 / ((2*1)*(1/2)) := by norm_num
    let H := relativeDeterminantH (besselPhi ν) rate θ
    ∀ t (x : interiorStrictChamber (Ioi 0) n),
      (∫⁻ y, ENNReal.ofReal (H y.val)
        ∂actualFellerKMKernel G R constructedScalarFiltration_null_initial zero_lt_one kpos t x) =
        fellerDoobEigenvalue (∑ i, (rate i - θ)) t * ENNReal.ofReal (H x.val) := by
  intro R G kpos H t x
  have hS := wideBesqEqual_static_inputs (θ := θ) hν hRate
  have hMeas : Measurable (fun y : interiorStrictChamber (Ioi 0) n => ENNReal.ofReal (H y.val)) := hS.1
  have h0 (y : Row n) (hy : y ∈ positiveChamber n) : 0 ≤ H y := by
    have hy' : y ∈ interiorStrictChamber (Ioi 0) n := positiveChamber_eq_interiorStrictChamber n ▸ hy
    exact (ENNReal.ofReal_pos.mp (hS.2.1 ⟨y, hy'⟩).1).le
  by_cases ht : t = 0
  · subst t
    rw [actualFellerKMKernel_zero, Kernel.id_apply, lintegral_dirac' _ hMeas,
      fellerDoobEigenvalue_zero, one_mul]
  have hPos := pos_iff_ne_zero.mpr ht
  let δ := 2*(ν+1)
  have hδ : 2 ≤ δ := by dsimp [δ]; linarith
  have hνδ : δ / 2 - 1 = ν := by dsimp [δ]; ring
  obtain ⟨D, hI, _, _, hp, hψ, hD⟩ := exists_besq_admissibleInteriorDiffusionFamily δ hδ
  rw [hνδ] at hp hψ
  have hx : ∀ i, x.val i ∈ D.interval := by rw [hI]; exact x.property.2
  have hRel := relativeDeterminantH_ordered_spectral_integral D rate θ (hD.2 θ hRate.1)
    (fun i => hD.2 (rate i) (hRate.2.2 i).1) x.val hx hPos
  have hs :
      IntegrableOn (fun y => (Matrix.of fun i j : Fin n => wideBesqDensity ν θ t (x.val i) (y j)).det * H y)
        (positiveChamber n) ∧
      (∫ y in positiveChamber n, (Matrix.of fun i j : Fin n => wideBesqDensity ν θ t (x.val i) (y j)).det * H y) =
        Real.exp ((∑ i, (rate i - θ)) * (t : ℝ)) * H x.val := by
    simpa only [tiltedScalarDensity, wideBesqDensity, hp, hψ, hI, H, positiveChamber] using hRel
  let p := actualLifetimeRegularDensity G R constructedScalarFiltration_null_initial zero_lt_one kpos
  have hEq (y : Row n) (hy : y ∈ positiveChamber n) :
      (Matrix.of fun i j : Fin n => wideBesqDensity ν θ t (x.val i) (y j)).det * H y =
        (Matrix.of fun i j : Fin n => p t (x.val i) (y j)).det * H y := by
    congr 2
    ext i j
    exact (wideBesqPrimalAsDualFamily_density hν hRate.1 ⟨x.val i, x.property.2 i⟩
      ⟨y j, hy.1 j⟩ hPos).symm
  have hEqAE : (fun y => (Matrix.of fun i j : Fin n => wideBesqDensity ν θ t (x.val i) (y j)).det * H y)
      =ᵐ[volume.restrict (positiveChamber n)]
        (fun y => (Matrix.of fun i j : Fin n => p t (x.val i) (y j)).det * H y) :=
    (ae_restrict_mem (measurableSet_positiveChamber n)).mono (fun y hy => hEq y hy)
  exact actualFellerKMKernel_lintegral_of_ordered_spectral G R zero_lt_one kpos hPos x H hMeas h0
    _ (Real.exp_pos _).le
    ⟨hs.1.congr hEqAE, (integral_congr_ae hEqAE.symm).trans hs.2⟩

abbrev BesqEqualLive (n : ℕ) := interlacingLiveSet
  {z : Row n × Row n | InterlacingDiffusions.equalInterlaces z.1 z.2} (Ioi 0) (Ioi 0)

def wideBesqEqualPhysicalKernel (ν θ : ℝ) (n : ℕ) :
    Kernel (interiorStrictChamber (Ioi 0) n) (BesqEqualLive n) :=
  physicalWeightedFibreKernel isOpen_Ioi (isClosed_equalInterlacing n)
    (actualPhysicalDualSpeed (Ioi 0) (fun x => 2*x) (wideBesqDualDrift ν θ) 1 (1/2))

instance wideBesqEqualPhysicalKernel_isSFinite (ν θ : ℝ) (n : ℕ) :
    IsSFiniteKernel (wideBesqEqualPhysicalKernel ν θ n) :=
  physicalWeightedFibreKernel_isSFinite isOpen_Ioi (isClosed_equalInterlacing n)
    (actualPhysicalDualSpeed_ne_top (I := Ioi 0) (a := fun x => 2*x)
      (b := wideBesqDualDrift ν θ) (c := 1) (k := 1/2))

def wideBesqEqualNormalizer {n : ℕ} (ν : ℝ) (rate : Row n) (θ : ℝ) :=
  kernelNormalizer (wideBesqEqualPhysicalKernel ν θ n)
    ((fun x : interiorStrictChamber (Ioi 0) n =>
      ENNReal.ofReal (relativeDeterminantH (besselPhi ν) rate θ x.val)) ∘ liveYProjection)

def wideBesqEqualLink {n : ℕ} (ν : ℝ) (rate : Row n) (θ : ℝ) :
    Kernel (interiorStrictChamber (Ioi 0) n) (BesqEqualLive n) :=
  normalizedLink (wideBesqEqualPhysicalKernel ν θ n)
    ((fun x : interiorStrictChamber (Ioi 0) n =>
      ENNReal.ofReal (relativeDeterminantH (besselPhi ν) rate θ x.val)) ∘ liveYProjection)

/-- The killed upper semigroup tilted by the literal equal-width fibre normalizer. -/
def wideBesqEqualUpperKernel {ν θ : ℝ} (hν : 0 ≤ ν) (hθ : 0 ≤ θ) {n : ℕ}
    (rate : Row n) (t : Time) :
    Kernel (interiorStrictChamber (Ioi 0) n) (interiorStrictChamber (Ioi 0) n) :=
  actualFellerKMDoobKernel (wideBesqDualFamily hν hθ) (wideBesqDual_regularOn hν hθ)
    constructedScalarFiltration_null_initial zero_lt_one (by norm_num : (0 : ℝ) < 1/2)
    t (fellerDoobEigenvalue (∑ i, (rate i - θ)) t) (wideBesqEqualNormalizer ν rate θ)

/-- The actual equal-width block transformed in its lower row. -/
def wideBesqEqualPairKernel {ν θ : ℝ} (hν : 0 ≤ ν) (hθ : 0 ≤ θ) {n : ℕ}
    (rate : Row (n+1)) (t : Time) : Kernel (BesqEqualLive (n+1)) (BesqEqualLive (n+1)) :=
  actualEqualFellerYDoobKernel (wideBesqDualFamily hν hθ) (wideBesqPrimalAsDualFamily hν hθ)
    (wideBesqDual_regularOn hν hθ) constructedScalarFiltration_null_initial zero_lt_one
    (by norm_num : (0 : ℝ) < 1/2) zero_lt_one
    (wideBesqDual_lower_nonentrance hν hθ) (wideBesqDual_upper_nonarrival hν hθ)
    t (fellerDoobEigenvalue (∑ i, (rate i - θ)) t)
    (fun x => ENNReal.ofReal (relativeDeterminantH (besselPhi ν) rate θ x.val))

/-- The actual normalized equal-width intertwining, with canonical scalar
inputs and the relative determinant of the paper. -/
theorem wideBesqEqual_weightedDoob_intertwining {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row (n+1)) (hRate : orderedParametersBelow rate θ) (t : Time) :
    IsMarkovKernel (wideBesqEqualLink ν rate θ) ∧
      IsMarkovKernel (wideBesqEqualUpperKernel hν hRate.1 rate t) ∧
      IsMarkovKernel (wideBesqEqualPairKernel hν hRate.1 rate t) ∧
      wideBesqEqualLink ν rate θ ∘ₖ wideBesqEqualUpperKernel hν hRate.1 rate t =
        wideBesqEqualPairKernel hν hRate.1 rate t ∘ₖ wideBesqEqualLink ν rate θ := by
  obtain ⟨hh, hPos, hNorm⟩ := wideBesqEqual_static_inputs hν hRate
  exact actualFellerEqualWeightedDoob_intertwining (wideBesqDualFamily hν hRate.1)
    (wideBesqPrimalAsDualFamily hν hRate.1) (wideBesqDual_regularOn hν hRate.1)
    constructedScalarFiltration_null_initial zero_lt_one (by norm_num : (0 : ℝ) < 1/2)
    zero_lt_one (wideBesqDual_lower_nonentrance hν hRate.1) (wideBesqDual_upper_nonarrival hν hRate.1)
    t (∑ i, (rate i - θ)) _ hh hPos (wideBesqEqual_lower_eigen hν hRate t) hNorm

/-- The actual upper equal-width normalizer is an eigenfunction at every
time, and its Doob transform is a conservative Markov semigroup. -/
theorem wideBesqEqual_upperNormalizer_semigroup {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row (n+1)) (hRate : orderedParametersBelow rate θ) :
    (∀ t x, ∫⁻ y, wideBesqEqualNormalizer ν rate θ y
      ∂actualFellerKMKernel (wideBesqDualFamily hν hRate.1) (wideBesqDual_regularOn hν hRate.1)
        constructedScalarFiltration_null_initial zero_lt_one (by norm_num : (0 : ℝ) < 1/2) t x =
        fellerDoobEigenvalue (∑ i, (rate i - θ)) t * wideBesqEqualNormalizer ν rate θ x) ∧
      wideBesqEqualUpperKernel hν hRate.1 rate 0 = Kernel.id ∧
      (∀ t, IsMarkovKernel (wideBesqEqualUpperKernel hν hRate.1 rate t)) ∧
      ∀ s t, wideBesqEqualUpperKernel hν hRate.1 rate (s+t) =
        wideBesqEqualUpperKernel hν hRate.1 rate t ∘ₖ wideBesqEqualUpperKernel hν hRate.1 rate s := by
  obtain ⟨hh, hPos, hNorm⟩ := wideBesqEqual_static_inputs hν hRate
  exact actualFellerEqualUpperNormalizer_semigroup (wideBesqDualFamily hν hRate.1)
    (wideBesqPrimalAsDualFamily hν hRate.1) (wideBesqDual_regularOn hν hRate.1)
    constructedScalarFiltration_null_initial zero_lt_one (by norm_num : (0 : ℝ) < 1/2)
    zero_lt_one (wideBesqDual_lower_nonentrance hν hRate.1) (wideBesqDual_upper_nonarrival hν hRate.1)
    (∑ i, (rate i - θ)) _ hh (wideBesqEqual_lower_eigen hν hRate) hNorm

/-- The upper equal-width Markov semigroup on the strict positive chamber. -/
def wideBesqEqualUpperSemigroup {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row (n+1)) (hRate : orderedParametersBelow rate θ) :
    MarkovSemigroup (interiorStrictChamber (Ioi 0) (n+1)) where
  kernel := wideBesqEqualUpperKernel hν hRate.1 rate
  isMarkov := (wideBesqEqual_upperNormalizer_semigroup hν rate hRate).2.2.1
  zero := (wideBesqEqual_upperNormalizer_semigroup hν rate hRate).2.1
  add := (wideBesqEqual_upperNormalizer_semigroup hν rate hRate).2.2.2

/-- The equal upper fibre normalizer is the paper's dual determinant
divided by the product of the positive spectral differences. -/
theorem wideBesqEqualNormalizer_eq {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row n) (hRate : orderedParametersBelow rate θ)
    (y : interiorStrictChamber (Ioi 0) n) :
    wideBesqEqualNormalizer ν rate θ y = ENNReal.ofReal
      (dualWeight (fun x => 2*x) (fun _ => 2*(ν+1)) (besselPhi ν) rate θ y.val /
        ∏ i, (θ - rate i)) := by
  obtain ⟨D, hI, ha, hb, _, hψ, hD⟩ := exists_besq_admissibleInteriorDiffusionFamily
    (2*(ν+1)) (by linarith)
  have hνeq : (2*(ν+1))/2-1 = ν := by ring
  rw [hνeq] at hψ
  have he : EntranceZeroNaturalInfinity D.a D.b := by
    rw [ha, hb]
    exact entranceZeroNaturalInfinity_bessel hν
  have hs := upstreamEqual_kernelNormalizer hI hD.1 (hD.2 0 le_rfl) he hRate
    (fun i => hD.2 (rate i) (hRate.2.2 i).1) (hD.2 θ hRate.1) y
  unfold wideBesqEqualNormalizer wideBesqEqualPhysicalKernel wideBesqDualDrift
  simpa only [ha, hb, hψ, equalLinkNormalizer,
    show (1 : ℝ) / ((2*1)*1) = 1/2 by norm_num] using hs

/-- The lower-coordinate pushforward of the actual normalized link gives
the literal equal-width BESQ Gibbs density. -/
theorem wideBesqEqualLink_map_lower {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row n) (hRate : orderedParametersBelow rate θ)
    (y : interiorStrictChamber (Ioi 0) n) :
    (wideBesqEqualLink ν rate θ y).map (fun z : BesqEqualLive n => z.val.2) =
      densityOn volume {x : Row n | x ∈ positiveChamber n ∧ equalInterlaces x y.val}
        (fun x => relativeDeterminantH (besselPhi ν) rate θ x *
          (∏ i, speedDensity (fun z => 2*z)
            (wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν θ)) (x i)) /
          (dualWeight (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) rate θ y.val /
            ∏ i, (θ - rate i))) := by
  obtain ⟨D, hI, ha, hb, _, hψ, hD⟩ := exists_besq_admissibleInteriorDiffusionFamily
    (2*(ν+1)) (by linarith)
  have hνeq : (2*(ν+1))/2-1 = ν := by ring
  rw [hνeq] at hψ
  have he : EntranceZeroNaturalInfinity D.a D.b := by
    rw [ha, hb]
    exact entranceZeroNaturalInfinity_bessel hν
  have hs := upstreamEqual_normalizedLink_map_lower hI hD.1 (hD.2 0 le_rfl) he hRate
    (fun i => hD.2 (rate i) (hRate.2.2 i).1) (hD.2 θ hRate.1) y
  unfold wideBesqEqualLink wideBesqEqualPhysicalKernel wideBesqDualDrift
  simpa only [ha, hb, hψ, equalLevelLink, equalLinkWeight, equalLinkNormalizer,
    show (1 : ℝ) / ((2*1)*1) = 1/2 by norm_num] using hs

end MatrixBMDrift
