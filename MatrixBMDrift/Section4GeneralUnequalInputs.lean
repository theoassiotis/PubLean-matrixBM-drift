module

public import MatrixBMDrift.Section4GeneralEqualInputs
public import MatrixBMDrift.Section4GeneralFluxSpectral

/-! Actual scalar and static fibre inputs for the general unequal construction. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
attribute [local instance] constructedScalarMeasure_probability
namespace MatrixBMDrift

abbrev GeneralUnequalLive (n : ℕ) := interlacingLiveSet
  {z : Row (n+1) × Row n | InterlacingDiffusions.unequalInterlaces z.1 z.2} (Ioi 0) (Ioi 0)

def generalUnequalPhysicalKernel (D : DiffusionFamily) (θ : ℝ) (n : ℕ) :
    Kernel (interiorStrictChamber (Ioi 0) (n+1)) (GeneralUnequalLive n) :=
  physicalWeightedFibreKernel isOpen_Ioi (isClosed_unequalInterlacing n)
    (actualPhysicalDualSpeed (Ioi 0) D.a (wideDrift D.a D.b (D.eigenfunction θ)) 1 1)

instance generalUnequalPhysicalKernel_isSFinite (D : DiffusionFamily) (θ : ℝ) (n : ℕ) :
    IsSFiniteKernel (generalUnequalPhysicalKernel D θ n) :=
  physicalWeightedFibreKernel_isSFinite isOpen_Ioi (isClosed_unequalInterlacing n)
    actualPhysicalDualSpeed_ne_top

def generalUnequalNormalizer {n : ℕ} (D : DiffusionFamily) (rate : Row n) (θ : ℝ) :=
  kernelNormalizer (generalUnequalPhysicalKernel D θ n)
    ((fun x : interiorStrictChamber (Ioi 0) n =>
      ENNReal.ofReal (dualWeight D.a D.b D.eigenfunction rate θ x.val)) ∘ liveYProjection)

def generalUnequalLink {n : ℕ} (D : DiffusionFamily) (rate : Row n) (θ : ℝ) :
    Kernel (interiorStrictChamber (Ioi 0) (n+1)) (GeneralUnequalLive n) :=
  normalizedLink (generalUnequalPhysicalKernel D θ n)
    ((fun x : interiorStrictChamber (Ioi 0) n =>
      ENNReal.ofReal (dualWeight D.a D.b D.eigenfunction rate θ x.val)) ∘ liveYProjection)

namespace commonTwoLevelAssumptions
variable {n : ℕ} {D : DiffusionFamily} {rate : Row n} {θ : ℝ}
  {dualP : Time → ℝ → ℝ → ℝ} (h : commonTwoLevelAssumptions D rate θ dualP)
include h

theorem unequal_static_inputs :
    let H := fun x : interiorStrictChamber (Ioi 0) n =>
      ENNReal.ofReal (dualWeight D.a D.b D.eigenfunction rate θ x.val)
    Measurable H ∧ (∀ x, 0 < H x ∧ H x < ∞) ∧
      ∀ y, 0 < generalUnequalNormalizer D rate θ y ∧ generalUnequalNormalizer D rate θ y < ∞ :=
  upstreamUnequal_static_inputs h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1

theorem unequalNormalizer_eq (x : interiorStrictChamber (Ioi 0) (n+1)) :
    generalUnequalNormalizer D rate θ x = ENNReal.ofReal (unequalLinkNormalizer D rate θ x.val) :=
  upstreamUnequal_kernelNormalizer h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 x

theorem unequalLink_map_lower (x : interiorStrictChamber (Ioi 0) (n+1)) :
    (generalUnequalLink D rate θ x).map (fun z : GeneralUnequalLive n => z.val.2) =
      unequalLevelLink D rate θ x.val :=
  upstreamUnequal_normalizedLink_map_lower h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 x

theorem unequalLink_map_pair (x : interiorStrictChamber (Ioi 0) (n+1)) :
    (generalUnequalLink D rate θ x).map (fun z : GeneralUnequalLive n => (z.val.2,z.val.1)) =
      (unequalLevelLink D rate θ x.val).map (fun y => (y,x.val)) := by
  have he := upstreamUnequal_normalizedLink_map_pair h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 x
  have hs := congrArg (fun μ : Measure (Row (n+1) × Row n) => μ.map Prod.swap) he
  rw [Measure.map_map measurable_swap measurable_subtype_coe,
    Measure.map_map measurable_swap (show Measurable (Prod.mk x.val) from measurable_const.prodMk measurable_id)] at hs
  exact hs

theorem unequal_lower_nonarrival :
    scalarFellerLowerSigma D.a (wideDrift D.a D.b (D.eigenfunction θ)) (Ioi 0) 1 1 1 = ⊤ :=
  (h.primal_boundary.interlacing_nonregular_bounds h.primal_regularOn).1

theorem unequal_upper_nonarrival :
    scalarFellerUpperSigma D.a (wideDrift D.a D.b (D.eigenfunction θ)) (Ioi 0) 1 1 1 = ⊤ :=
  (h.primal_boundary.interlacing_nonregular_bounds h.primal_regularOn).2.1

/-- The actual dual KM transition has the exact general determinant eigenintegral. -/
theorem unequal_lower_eigen (t : Time) (x : interiorStrictChamber (Ioi 0) n) :
    (∫⁻ y, ENNReal.ofReal (dualWeight D.a D.b D.eigenfunction rate θ y.val)
      ∂actualFellerKMKernel h.scalarDualFamily h.primal_regularOn.dual
        constructedScalarFiltration_null_initial zero_lt_one h.dualScaleFactor_pos t x) =
      fellerDoobEigenvalue (∑ i, (rate i-θ)) t *
        ENNReal.ofReal (dualWeight D.a D.b D.eigenfunction rate θ x.val) := by
  let H := dualWeight D.a D.b D.eigenfunction rate θ
  obtain ⟨hh,hPos,_⟩ := h.unequal_static_inputs
  have hH0 (y : Row n) (hy : y ∈ positiveChamber n) : 0 ≤ H y :=
    (ENNReal.ofReal_pos.mp (hPos ⟨y,positiveChamber_eq_interiorStrictChamber n ▸ hy⟩).1).le
  by_cases ht : t = 0
  · subst t
    rw [actualFellerKMKernel_zero, Kernel.id_apply, lintegral_dirac' _ hh,
      fellerDoobEigenvalue_zero,one_mul]
  have ht' : 0 < t := pos_iff_ne_zero.mpr ht
  let p := actualLifetimeRegularDensity h.scalarDualFamily h.primal_regularOn.dual
    constructedScalarFiltration_null_initial zero_lt_one h.dualScaleFactor_pos
  have hp (i : Fin n) : p t (x.val i) =ᵐ[volume.restrict (Ioi 0)] dualP t (x.val i) :=
    (actualLifetimeRegularDensity_hasDensityOn h.scalarDualFamily h.primal_regularOn.dual
      zero_lt_one h.dualScaleFactor_pos ⟨x.val i,x.property.2 i⟩ ht').ae_eq
      (h.scalarDualFamily_hasDensity ⟨x.val i,x.property.2 i⟩ ht')
  have hd := determinant_ae_eq_of_scalar_ae hp
  change (fun y : Row n => (Matrix.of fun i j => p t (x.val i) (y j)).det)
    =ᵐ[volume.restrict (positiveChamber n)]
      (fun y : Row n => (Matrix.of fun i j => dualP t (x.val i) (y j)).det) at hd
  have hs := h.dualWeight_spectral_integral x.val x.property.2 ht'
  have he := hd.mul (Filter.EventuallyEq.rfl (f := H))
  exact actualFellerKMKernel_lintegral_of_ordered_spectral h.scalarDualFamily
    h.primal_regularOn.dual zero_lt_one h.dualScaleFactor_pos ht' x H hh hH0
    _ (Real.exp_pos _).le ⟨hs.1.congr he.symm,(integral_congr_ae he).trans hs.2⟩

end commonTwoLevelAssumptions
end MatrixBMDrift
