module

public import MatrixBMDrift.Section5DegenerateArrayLinks

/-! Literal ratio-of-harmonic-weight determinant densities on native rows. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
attribute [local instance] constructedScalarMeasure_probability
namespace MatrixBMDrift

/-- The actual unperturbed primal determinant density. -/
def degenerateArrayPrimalDensity {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (m : ℕ)
    (t : Time) (x y : Row (m+1)) : ℝ :=
  let H := degenerateRealWeight (degeneratePrimalWeight a b m)
  let p := actualLifetimeRegularDensity (degeneratePrimalFamily R) R
    constructedScalarFiltration_null_initial zero_lt_one zero_lt_one
  (H y / H x) * (Matrix.of fun i j => p t (x i) (y j)).det

theorem degenerateArrayPrimalSemigroup_hasInteriorDensity {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b) (m : ℕ) :
    HasInteriorDensity (degenerateArrayPrimalSemigroup R hE m)
      (degenerateArrayPrimalDensity R m) := by
  intro x hx t ht
  let z : interiorStrictChamber (Ioi 0) (m+1) :=
    ⟨x,positiveChamber_eq_interiorStrictChamber (m+1) ▸ hx⟩
  change HasDensityOn
    (((degeneratePrimalSemigroup R hE m).extendThrough Subtype.val
      (degenerateArrayRetraction (m+1)) measurable_subtype_coe
      (measurable_degenerateArrayRetraction (m+1)) (fun _ => degenerateArrayRetraction_coe _)).kernel t z.val)
    volume (positiveChamber (m+1)) (degenerateArrayPrimalDensity R m t z.val)
  rw [MarkovSemigroup.extendThrough_apply _ _ _ _ _ _ ht,degenerateArrayRetraction_coe]
  exact degeneratePrimalSemigroup_hasDensityOn R hE m ht z

/-- The actual unperturbed killed-dual determinant density. -/
def degenerateArrayDualDensity {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (m : ℕ)
    (t : Time) (x y : Row (m+1)) : ℝ :=
  let H := degenerateRealWeight (degenerateDualWeight a b m)
  let p := actualLifetimeRegularDensity (degenerateDualFamily R) R.dual
    constructedScalarFiltration_null_initial zero_lt_one (degenerate_dualScale_pos R)
  (H y / H x) * (Matrix.of fun i j => p t (x i) (y j)).det

theorem degenerateArrayDualSemigroup_hasInteriorDensity {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b) (m : ℕ) :
    HasInteriorDensity (degenerateArrayDualSemigroup R hE m)
      (degenerateArrayDualDensity R m) := by
  intro x hx t ht
  let z : interiorStrictChamber (Ioi 0) (m+1) :=
    ⟨x,positiveChamber_eq_interiorStrictChamber (m+1) ▸ hx⟩
  change HasDensityOn
    (((degenerateDualSemigroup R hE m).extendThrough Subtype.val
      (degenerateArrayRetraction (m+1)) measurable_subtype_coe
      (measurable_degenerateArrayRetraction (m+1)) (fun _ => degenerateArrayRetraction_coe _)).kernel t z.val)
    volume (positiveChamber (m+1)) (degenerateArrayDualDensity R m t z.val)
  rw [MarkovSemigroup.extendThrough_apply _ _ _ _ _ _ ht,degenerateArrayRetraction_coe]
  exact degenerateDualSemigroup_hasDensityOn R hE m ht z

end MatrixBMDrift
