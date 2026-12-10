module

public import MatrixBMDrift.Section4GeneralEqualInputs
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerWeightedDoobIntertwining

/-! The general equal-width actual weighted intertwining and its Markov
upper and lower Doob semigroups. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift
namespace commonTwoLevelAssumptions

variable {m : ℕ} {D : DiffusionFamily} {rate : Row m} {θ : ℝ}
  {dualP : Time → ℝ → ℝ → ℝ} (h : commonTwoLevelAssumptions D rate θ dualP)

include h

/-- The actual equal lower kernel has the exact relative-determinant eigenrelation. -/
theorem equal_lower_eigen (t : Time) (x : interiorStrictChamber (Ioi 0) m) :
    (∫⁻ y, ENNReal.ofReal (relativeDeterminantH D.eigenfunction rate θ y.val)
      ∂actualFellerKMKernel h.equalPrimalAsDualFamily h.dual_regularOn.dual
        constructedScalarFiltration_null_initial zero_lt_one h.equalPrimalAsDual_scale_pos t x) =
      fellerDoobEigenvalue (∑ i, (rate i-θ)) t *
        ENNReal.ofReal (relativeDeterminantH D.eigenfunction rate θ x.val) := by
  let H := relativeDeterminantH D.eigenfunction rate θ
  obtain ⟨hh,hPos,_⟩ := h.equal_static_inputs
  have hH0 (y : Row m) (hy : y ∈ positiveChamber m) : 0 ≤ H y :=
    (ENNReal.ofReal_pos.mp (hPos ⟨y,positiveChamber_eq_interiorStrictChamber m ▸ hy⟩).1).le
  by_cases ht : t = 0
  · subst t
    rw [actualFellerKMKernel_zero, Kernel.id_apply, lintegral_dirac' _ hh,
      fellerDoobEigenvalue_zero,one_mul]
  have ht' : 0 < t := pos_iff_ne_zero.mpr ht
  let p := actualLifetimeRegularDensity h.equalPrimalAsDualFamily h.dual_regularOn.dual
    constructedScalarFiltration_null_initial zero_lt_one h.equalPrimalAsDual_scale_pos
  have hp (i : Fin m) : p t (x.val i) =ᵐ[volume.restrict (Ioi 0)]
      tiltedScalarDensity D θ t (x.val i) :=
    (actualLifetimeRegularDensity_hasDensityOn h.equalPrimalAsDualFamily h.dual_regularOn.dual
      zero_lt_one h.equalPrimalAsDual_scale_pos ⟨x.val i,x.property.2 i⟩ ht').ae_eq
      (h.equalPrimalAsDualFamily_hasDensity ⟨x.val i,x.property.2 i⟩ ht')
  have hd := determinant_ae_eq_of_scalar_ae hp
  change (fun y : Row m => (Matrix.of fun i j => p t (x.val i) (y j)).det)
    =ᵐ[volume.restrict (positiveChamber m)]
      (fun y : Row m => (Matrix.of fun i j => tiltedScalarDensity D θ t (x.val i) (y j)).det) at hd
  have hs := relativeDeterminantH_ordered_spectral_integral D rate θ h.2.2.2.2.2.2.1
    h.2.2.2.2.2.1 x.val (fun i => h.1.ge (x.property.2 i)) ht'
  rw [h.1] at hs
  have he := hd.mul (Filter.EventuallyEq.rfl (f := H))
  exact actualFellerKMKernel_lintegral_of_ordered_spectral h.equalPrimalAsDualFamily
    h.dual_regularOn.dual zero_lt_one h.equalPrimalAsDual_scale_pos ht' x H hh hH0
    _ (Real.exp_pos _).le ⟨hs.1.congr he.symm,(integral_congr_ae he).trans hs.2⟩

def equalLowerKernel (t : Time) :
    Kernel (interiorStrictChamber (Ioi 0) m) (interiorStrictChamber (Ioi 0) m) :=
  actualFellerKMDoobKernel h.equalPrimalAsDualFamily h.dual_regularOn.dual
    constructedScalarFiltration_null_initial zero_lt_one h.equalPrimalAsDual_scale_pos
    t (fellerDoobEigenvalue (∑ i, (rate i-θ)) t)
    (fun x => ENNReal.ofReal (relativeDeterminantH D.eigenfunction rate θ x.val))

theorem equalLowerKernel_semigroup :
    h.equalLowerKernel 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (h.equalLowerKernel t)) ∧
      ∀ s t, h.equalLowerKernel (s+t) = h.equalLowerKernel t ∘ₖ h.equalLowerKernel s := by
  obtain ⟨hh,hPos,_⟩ := h.equal_static_inputs
  exact actualFellerKMDoobKernel_semigroup h.equalPrimalAsDualFamily h.dual_regularOn.dual
    constructedScalarFiltration_null_initial zero_lt_one h.equalPrimalAsDual_scale_pos
    (fellerDoobEigenvalue (∑ i, (rate i-θ))) _ hh hPos
    (fellerDoobEigenvalue_pos_finite _) (fellerDoobEigenvalue_zero _)
    (fellerDoobEigenvalue_add _) h.equal_lower_eigen

def equalLowerSemigroup : MarkovSemigroup (interiorStrictChamber (Ioi 0) m) where
  kernel := h.equalLowerKernel
  isMarkov := h.equalLowerKernel_semigroup.2.1
  zero := h.equalLowerKernel_semigroup.1
  add := h.equalLowerKernel_semigroup.2.2

def equalUpperKernel (t : Time) :
    Kernel (interiorStrictChamber (Ioi 0) m) (interiorStrictChamber (Ioi 0) m) :=
  actualFellerKMDoobKernel h.scalarDualFamily h.dual_regularOn
    constructedScalarFiltration_null_initial zero_lt_one h.dualScaleFactor_pos
    t (fellerDoobEigenvalue (∑ i, (rate i-θ)) t) (generalEqualNormalizer D rate θ)

def equalPairKernel (t : Time) : Kernel (GeneralEqualLive m) (GeneralEqualLive m) :=
  actualEqualFellerYDoobKernel h.scalarDualFamily h.equalPrimalAsDualFamily h.dual_regularOn
    constructedScalarFiltration_null_initial zero_lt_one h.dualScaleFactor_pos zero_lt_one
    h.equal_dual_lower_nonentrance h.scalarDualFamily_upper_nonarrival
    t (fellerDoobEigenvalue (∑ i, (rate i-θ)) t)
    (fun x => ENNReal.ofReal (relativeDeterminantH D.eigenfunction rate θ x.val))

end commonTwoLevelAssumptions
namespace commonTwoLevelAssumptions

variable {n : ℕ} {D : DiffusionFamily} {rate : Row (n+1)} {θ : ℝ}
  {dualP : Time → ℝ → ℝ → ℝ} (h : commonTwoLevelAssumptions D rate θ dualP)

include h

/-- The exact actual equal-width weighted Doob intertwining in the second
boundary regime of the paper. -/
theorem equal_weightedDoob_intertwining (t : Time) :
    IsMarkovKernel (generalEqualLink D rate θ) ∧ IsMarkovKernel (h.equalUpperKernel t) ∧
      IsMarkovKernel (h.equalPairKernel t) ∧
      generalEqualLink D rate θ ∘ₖ h.equalUpperKernel t =
        h.equalPairKernel t ∘ₖ generalEqualLink D rate θ := by
  obtain ⟨hh,hPos,hNorm⟩ := h.equal_static_inputs
  exact actualFellerEqualWeightedDoob_intertwining h.scalarDualFamily h.equalPrimalAsDualFamily
    h.dual_regularOn constructedScalarFiltration_null_initial zero_lt_one h.dualScaleFactor_pos
    zero_lt_one h.equal_dual_lower_nonentrance h.scalarDualFamily_upper_nonarrival
    t (∑ i, (rate i-θ)) _ hh hPos (h.equal_lower_eigen t) hNorm

theorem equal_upperNormalizer_semigroup :
    (∀ t x, ∫⁻ y, generalEqualNormalizer D rate θ y
      ∂actualFellerKMKernel h.scalarDualFamily h.dual_regularOn
        constructedScalarFiltration_null_initial zero_lt_one h.dualScaleFactor_pos t x =
        fellerDoobEigenvalue (∑ i, (rate i-θ)) t * generalEqualNormalizer D rate θ x) ∧
      h.equalUpperKernel 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (h.equalUpperKernel t)) ∧
      ∀ s t, h.equalUpperKernel (s+t) = h.equalUpperKernel t ∘ₖ h.equalUpperKernel s := by
  obtain ⟨hh,_,hNorm⟩ := h.equal_static_inputs
  exact actualFellerEqualUpperNormalizer_semigroup h.scalarDualFamily h.equalPrimalAsDualFamily
    h.dual_regularOn constructedScalarFiltration_null_initial zero_lt_one h.dualScaleFactor_pos
    zero_lt_one h.equal_dual_lower_nonentrance h.scalarDualFamily_upper_nonarrival
    (∑ i, (rate i-θ)) _ hh h.equal_lower_eigen hNorm

def equalUpperSemigroup : MarkovSemigroup (interiorStrictChamber (Ioi 0) (n+1)) where
  kernel := h.equalUpperKernel
  isMarkov := h.equal_upperNormalizer_semigroup.2.2.1
  zero := h.equal_upperNormalizer_semigroup.2.1
  add := h.equal_upperNormalizer_semigroup.2.2.2

end commonTwoLevelAssumptions
end MatrixBMDrift
