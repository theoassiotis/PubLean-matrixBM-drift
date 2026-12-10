module

public import MatrixBMDrift.Section5DegenerateSemigroups
public import MatrixBMDrift.BesqSection4KMDensity

/-! The real transition densities of the two unperturbed harmonic
semigroups, with the exact scalar lifetime density versions. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift

/-- The real version of a finite chamber weight, extended by zero. -/
def degenerateRealWeight {n : ℕ} (H : interiorStrictChamber (Ioi 0) n → ℝ≥0∞) : Row n → ℝ :=
  Function.extend Subtype.val (fun y => (H y).toReal) (fun _ => 0)

@[simp] theorem degenerateRealWeight_coe {n : ℕ} (H : interiorStrictChamber (Ioi 0) n → ℝ≥0∞)
    (x : interiorStrictChamber (Ioi 0) n) : degenerateRealWeight H x.val = (H x).toReal :=
  Subtype.val_injective.extend_apply _ _ _

private theorem measurable_degenerateRealWeight {n : ℕ}
    {H : interiorStrictChamber (Ioi 0) n → ℝ≥0∞} (hH : Measurable H) :
    Measurable (degenerateRealWeight H) :=
  (MeasurableEmbedding.subtype_coe
    (isOpen_interiorStrictChamber (isOpen_Ioi (a := (0 : ℝ))) n).measurableSet).measurable_extend
      hH.ennreal_toReal measurable_const

private theorem degenerateDoob_hasDensityOn {a b : ℝ → ℝ} {k : ℝ} {n : ℕ}
    {E : ScalarInteriorExhaustion (Ioi 0) (1 : ℝ)}
    (F : ConstructedBesqLifetimeKernelFamily a b E)
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hk : 0 < k)
    (H : interiorStrictChamber (Ioi 0) n → ℝ≥0∞)
    (hH : Measurable H) (hpos : ∀ y, 0 < H y ∧ H y < ∞)
    {t : Time} (ht : 0 < t) (x : interiorStrictChamber (Ioi 0) n) :
    let p := actualLifetimeRegularDensity F R constructedScalarFiltration_null_initial zero_lt_one hk
    HasDensityOn
      ((actualFellerKMDoobKernel F R constructedScalarFiltration_null_initial zero_lt_one hk
        t 1 H x).map Subtype.val) volume (positiveChamber n)
      (fun y => (degenerateRealWeight H y / degenerateRealWeight H x.val) *
        (Matrix.of fun i j => p t (x.val i) (y j)).det) := by
  have hHpos (y : Row n) (hy : y ∈ positiveChamber n) : 0 < degenerateRealWeight H y := by
    let z : interiorStrictChamber (Ioi 0) n := ⟨y, positiveChamber_eq_interiorStrictChamber n ▸ hy⟩
    change 0 < degenerateRealWeight H z.val
    rw [degenerateRealWeight_coe]
    exact ENNReal.toReal_pos (hpos z).1.ne' (hpos z).2.ne
  have he (y : interiorStrictChamber (Ioi 0) n) :
      H y = ENNReal.ofReal (degenerateRealWeight H y.val) := by
    rw [degenerateRealWeight_coe, ENNReal.ofReal_toReal (hpos y).2.ne]
  have hd := actualFellerKMDoobKernel_hasDensityOn (eigenRate := 0) F R zero_lt_one hk
    (degenerateRealWeight H) (measurable_degenerateRealWeight hH) hHpos H he ht x
  simpa only [fellerDoobEigenvalue_zero_rate, neg_zero, zero_mul, Real.exp_zero, one_mul,
    mul_comm (degenerateRealWeight H _ / degenerateRealWeight H _)] using hd

/-- The primal transition has the paper's ratio of harmonic weights
multiplying the ordinary collision-killed determinant. -/
theorem degeneratePrimalSemigroup_hasDensityOn {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    (n : ℕ) {t : Time} (ht : 0 < t) (x : interiorStrictChamber (Ioi 0) (n+1)) :
    let H := degenerateRealWeight (degeneratePrimalWeight a b n)
    let p := actualLifetimeRegularDensity (degeneratePrimalFamily R) R
      constructedScalarFiltration_null_initial zero_lt_one zero_lt_one
    HasDensityOn (((degeneratePrimalSemigroup R hE n).kernel t x).map Subtype.val)
      volume (positiveChamber (n+1))
      (fun y => (H y / H x.val) * (Matrix.of fun i j => p t (x.val i) (y j)).det) :=
  degenerateDoob_hasDensityOn (degeneratePrimalFamily R) R zero_lt_one
    (degeneratePrimalWeight a b n) (measurable_degeneratePrimalWeight a b n)
    (degeneratePrimalWeight_pos_finite R hE n) ht x

/-- The dual transition has the analogous ratio multiplying the
collision- and endpoint-killed determinant. -/
theorem degenerateDualSemigroup_hasDensityOn {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    (n : ℕ) {t : Time} (ht : 0 < t) (x : interiorStrictChamber (Ioi 0) (n+1)) :
    let H := degenerateRealWeight (degenerateDualWeight a b n)
    let p := actualLifetimeRegularDensity (degenerateDualFamily R) R.dual
      constructedScalarFiltration_null_initial zero_lt_one (degenerate_dualScale_pos R)
    HasDensityOn (((degenerateDualSemigroup R hE n).kernel t x).map Subtype.val)
      volume (positiveChamber (n+1))
      (fun y => (H y / H x.val) * (Matrix.of fun i j => p t (x.val i) (y j)).det) :=
  degenerateDoob_hasDensityOn (degenerateDualFamily R) R.dual (degenerate_dualScale_pos R)
    (degenerateDualWeight a b n) (measurable_degenerateDualWeight a b n)
    (degenerateDualWeight_pos_finite R hE n) ht x

end MatrixBMDrift
