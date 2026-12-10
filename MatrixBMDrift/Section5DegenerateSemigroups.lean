module

public import MatrixBMDrift.Section5DegenerateWeights
public import MatrixBMDrift.Section4GeneralScalarFamilies
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerWeightedDoobIntertwining
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomRankOneKernel

/-! The actual collision-killed primal and dual laws, with the recursively
induced harmonic functions and conservative Doob semigroups of Section 5.1. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift

variable {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))

/-- The base-point normalization of the dual scale density. -/
theorem degenerate_dualScale_pos (R : ScalarDiffusionRegularOn a b (Ioi 0)) :
    0 < 1 / (a 1 * 1) :=
  one_div_pos.mpr (mul_pos (R.positive 1 zero_lt_one) zero_lt_one)

def degenerateScalarExhaustion : ScalarInteriorExhaustion (Ioi 0) (1 : ℝ) :=
  (exists_constructed_lifetimeScalarKernelFamily_of_regular R.dual zero_lt_one).choose

/-- The actual primal and dual scalar families share their positive exhaustion. -/
def degeneratePrimalFamily : ConstructedBesqLifetimeKernelFamily a b (degenerateScalarExhaustion R) :=
  Classical.choice (exists_lifetimeScalarKernelFamily_of_regular
    constructedScalarBrownian_isBrownianReal constructedScalarFiltration
    constructedScalarBrownian_adapted constructedScalarBrownian_indep_past
    (fun N _ hN => constructedScalarFiltration_null_initial N hN)
    R zero_lt_one (degenerateScalarExhaustion R))

def degenerateDualFamily :
    ConstructedBesqLifetimeKernelFamily a (fun z => deriv a z-b z) (degenerateScalarExhaustion R) :=
  (exists_constructed_lifetimeScalarKernelFamily_of_regular R.dual zero_lt_one).choose_spec.some

theorem degenerate_doubleDual (a b : ℝ → ℝ) :
    b = (fun z => deriv a z-(deriv a z-b z)) := by
  funext z
  ring

def degeneratePrimalAsDualFamily :
    ConstructedBesqLifetimeKernelFamily a (fun z => deriv a z-(deriv a z-b z))
      (degenerateScalarExhaustion R) :=
  degenerate_doubleDual a b ▸ degeneratePrimalFamily R

def degeneratePrimalKM (n : ℕ) (t : Time) :
    Kernel (interiorStrictChamber (Ioi 0) n) (interiorStrictChamber (Ioi 0) n) :=
  actualFellerKMKernel (degeneratePrimalFamily R) R constructedScalarFiltration_null_initial
    zero_lt_one zero_lt_one t

def degenerateDualKM (n : ℕ) (t : Time) :
    Kernel (interiorStrictChamber (Ioi 0) n) (interiorStrictChamber (Ioi 0) n) :=
  actualFellerKMKernel (degenerateDualFamily R) R.dual constructedScalarFiltration_null_initial
    zero_lt_one (degenerate_dualScale_pos R) t

private theorem cast_actualFellerKMKernel {b' : ℝ → ℝ}
    (e : b = b') (R' : ScalarDiffusionRegularOn a b' (Ioi 0))
    (F : ConstructedBesqLifetimeKernelFamily a b (degenerateScalarExhaustion R))
    {k : ℝ} (hk : 0 < k) (n : ℕ) (t : Time) :
    actualFellerKMKernel (n := n)
      (e ▸ F : ConstructedBesqLifetimeKernelFamily a b' (degenerateScalarExhaustion R))
      R' constructedScalarFiltration_null_initial zero_lt_one hk t =
    actualFellerKMKernel F R constructedScalarFiltration_null_initial zero_lt_one hk t := by
  subst b'
  rfl

theorem degenerate_primalAsDualKM_eq (n : ℕ) (t : Time)
    (hk : 0 < 1 / (a 1 * (1 / (a 1 * 1)))) :
    actualFellerKMKernel (n := n) (degeneratePrimalAsDualFamily R) R.dual.dual
      constructedScalarFiltration_null_initial zero_lt_one hk t = degeneratePrimalKM R n t := by
  rw [degeneratePrimalAsDualFamily, cast_actualFellerKMKernel R]
  have h : (1 : ℝ) / (a 1 * (1 / (a 1 * 1))) = 1 := by
    have ha := (R.positive 1 (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one)).ne'
    field_simp
  unfold degeneratePrimalKM
  congr

theorem degenerateScale_eq_actual (a b : ℝ → ℝ) :
    degenerateScale a b = actualPhysicalDualSpeed (Ioi 0) a b 1 1 := by
  classical
  funext x
  by_cases hx : 0 < x
  · rw [degenerateScale_of_pos a b hx, actualPhysicalDualSpeed,
      Set.indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx), scalarScaleDensity_one_one]
  · simp only [degenerateScale, Set.piecewise, mem_Ioi, ite_eq_right hx, ENNReal.ofReal_zero]
    exact (Set.indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx) _).symm

theorem degenerateSpeed_eq_actual (R : ScalarDiffusionRegularOn a b (Ioi 0)) :
    degenerateSpeed a b =
      actualPhysicalDualSpeed (Ioi 0) a (fun z => deriv a z-b z) 1 (1/(a 1*1)) := by
  classical
  funext x
  by_cases hx : 0 < x
  · rw [degenerateSpeed_of_pos a b hx, actualPhysicalDualSpeed,
      Set.indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx),
      R.dual_scaleDensity zero_lt_one hx zero_lt_one, scalarSpeedDensity_one_one]
  · simp only [degenerateSpeed, Set.piecewise, mem_Ioi, ite_eq_right hx, ENNReal.ofReal_zero]
    exact (Set.indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx) _).symm

private theorem degenerate_primal_bottom_probability (hE : EntranceZeroNaturalInfinity a b)
    (t : Time) (x : interiorStrictChamber (Ioi 0) 1) :
    (degeneratePrimalKM R 1 t) x univ = 1 := by
  let F := degeneratePrimalFamily R
  let e := scalarBottomRowEquiv (Ioi (0 : ℝ))
  let z := e.symm x
  rw [degeneratePrimalKM, actualFellerKMKernel_rankOne]
  change (scalarBottomRowKernel (F.interiorTransition R t)) x univ = _
  rw [scalarBottomRowKernel, Kernel.map_apply _ e.measurable, Measure.map_apply e.measurable
    MeasurableSet.univ, preimage_univ, Kernel.comap_apply]
  change (F.interiorTransition R t) z univ = _
  have hmass := congrArg (fun μ : Measure ℝ => μ univ) (F.interiorTransition_map R z t)
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ] at hmass
  rw [hmass, F.kernel_apply, ScalarInteriorFamily.killedLaw_mass]
  have hb := hE.interlacing_nonregular_bounds R
  have h := (F.interior z).lifetime_eq_top_ae_of_both_fellerSigma_eq_top
    R zero_lt_one (show (0 : ℝ) < 1 from zero_lt_one) zero_lt_one hb.1 hb.2.1
  have hsurv : {ω | (t : WithTop Time) < (F.interior z).lifetime ω} =ᵐ[constructedScalarMeasure] univ := by
    apply eventuallyEqSet_univ.mpr
    filter_upwards [h] with ω hω
    change (t : WithTop Time) < (F.interior z).lifetime ω
    rw [hω]
    exact WithTop.coe_lt_top t
  exact (measure_congr hsurv).trans (measure_univ (μ := constructedScalarMeasure))

@[simp] theorem fellerDoobEigenvalue_zero_rate (t : Time) : fellerDoobEigenvalue 0 t = 1 := by
  simp [fellerDoobEigenvalue]

/-- The alternating pair of actual killed semigroups and speed-weighted
fibre links propagates harmonicity from the scalar mass-one bottom. -/
theorem degenerateWeights_harmonic (hE : EntranceZeroNaturalInfinity a b) (n : ℕ) :
    (∀ t x, ∫⁻ y, degeneratePrimalWeight a b n y ∂degeneratePrimalKM R (n+1) t x =
        degeneratePrimalWeight a b n x) ∧
    (∀ t x, ∫⁻ y, degenerateDualWeight a b n y ∂degenerateDualKM R (n+1) t x =
        degenerateDualWeight a b n x) := by
  have hb := hE.interlacing_nonregular_bounds R
  have hEqual (q : ℕ)
      (hP : ∀ t x, ∫⁻ y, degeneratePrimalWeight a b q y ∂degeneratePrimalKM R (q+1) t x =
        degeneratePrimalWeight a b q x) :
      ∀ t x, ∫⁻ y, degenerateDualWeight a b q y ∂degenerateDualKM R (q+1) t x =
        degenerateDualWeight a b q x := by
    let F := degenerateDualFamily R
    let G := degeneratePrimalAsDualFamily R
    have hk := degenerate_dualScale_pos R
    have hL (x : interiorStrictChamber (Ioi 0) (q+1)) :
        0 < degenerateEqualPush a b (degeneratePrimalWeight a b q) x ∧
        degenerateEqualPush a b (degeneratePrimalWeight a b q) x < ∞ :=
      degenerateDualWeight_pos_finite R hE q x
    have hn := actualFellerEqualUpperNormalizer_semigroup F G R.dual
      constructedScalarFiltration_null_initial zero_lt_one hk zero_lt_one hb.2.2.1 hb.2.2.2
      0 (degeneratePrimalWeight a b q) (measurable_degeneratePrimalWeight a b q)
      (fun t x => by
        rw [show actualFellerKMKernel G R.dual.dual constructedScalarFiltration_null_initial
            zero_lt_one (one_div_pos.mpr (mul_pos (R.dual.positive 1 zero_lt_one) hk)) t =
          degeneratePrimalKM R (q+1) t from degenerate_primalAsDualKM_eq R (q+1) t _,
          fellerDoobEigenvalue_zero_rate, one_mul]
        exact hP t x)
      (by simpa only [degenerateEqualPush, degenerateSpeed_eq_actual R] using hL)
    simpa only [degenerateDualWeight, degenerateDualKM, F, degenerateEqualPush, degenerateSpeed_eq_actual R,
      fellerDoobEigenvalue_zero_rate, one_mul] using hn.1
  have hUnequal (q : ℕ)
      (hQ : ∀ t x, ∫⁻ y, degenerateDualWeight a b q y ∂degenerateDualKM R (q+1) t x =
        degenerateDualWeight a b q x) :
      ∀ t x, ∫⁻ y, degeneratePrimalWeight a b (q+1) y ∂degeneratePrimalKM R (q+2) t x =
        degeneratePrimalWeight a b (q+1) x := by
    have hL (x : interiorStrictChamber (Ioi 0) (q+2)) :
        0 < degenerateUnequalPush a b (degenerateDualWeight a b q) x ∧
        degenerateUnequalPush a b (degenerateDualWeight a b q) x < ∞ :=
      degeneratePrimalWeight_pos_finite R hE (q+1) x
    have hn := actualFellerUnequalUpperNormalizer_semigroup
      (degeneratePrimalFamily R) (degenerateDualFamily R) R
      constructedScalarFiltration_null_initial zero_lt_one zero_lt_one zero_lt_one hb.1 hb.2.1
      0 (degenerateDualWeight a b q) (measurable_degenerateDualWeight a b q)
      (by simpa only [degenerateDualKM, fellerDoobEigenvalue_zero_rate, one_mul] using hQ)
      (by simpa only [degenerateUnequalPush, degenerateScale_eq_actual] using hL)
    simpa only [degeneratePrimalWeight, degeneratePrimalKM, degenerateDualWeight,
      degenerateUnequalPush, degenerateScale_eq_actual, fellerDoobEigenvalue_zero_rate, one_mul] using hn.1
  induction n with
  | zero =>
    have hP : ∀ t x, ∫⁻ y, degeneratePrimalWeight a b 0 y ∂degeneratePrimalKM R 1 t x =
        degeneratePrimalWeight a b 0 x := by
      intro t x
      exact (lintegral_one (μ := degeneratePrimalKM R 1 t x)).trans
        (degenerate_primal_bottom_probability R hE t x)
    exact ⟨hP,hEqual 0 hP⟩
  | succ n ih =>
    exact ⟨hUnequal n ih.2, hEqual (n+1) (hUnequal n ih.2)⟩

def degeneratePrimalDoobKernel (n : ℕ) (t : Time) :
    Kernel (interiorStrictChamber (Ioi 0) (n+1)) (interiorStrictChamber (Ioi 0) (n+1)) :=
  actualFellerKMDoobKernel (degeneratePrimalFamily R) R constructedScalarFiltration_null_initial
    zero_lt_one zero_lt_one t 1 (degeneratePrimalWeight a b n)

def degenerateDualDoobKernel (n : ℕ) (t : Time) :
    Kernel (interiorStrictChamber (Ioi 0) (n+1)) (interiorStrictChamber (Ioi 0) (n+1)) :=
  actualFellerKMDoobKernel (degenerateDualFamily R) R.dual constructedScalarFiltration_null_initial
    zero_lt_one (degenerate_dualScale_pos R) t 1 (degenerateDualWeight a b n)

theorem degeneratePrimalDoobKernel_semigroup (hE : EntranceZeroNaturalInfinity a b) (n : ℕ) :
    degeneratePrimalDoobKernel R n 0 = Kernel.id ∧
    (∀ t, IsMarkovKernel (degeneratePrimalDoobKernel R n t)) ∧
    (∀ s t, degeneratePrimalDoobKernel R n (s+t) =
      degeneratePrimalDoobKernel R n t ∘ₖ degeneratePrimalDoobKernel R n s) := by
  apply actualFellerKMDoobKernel_semigroup (degeneratePrimalFamily R) R
    constructedScalarFiltration_null_initial zero_lt_one zero_lt_one (fun _ => 1)
    (degeneratePrimalWeight a b n) (measurable_degeneratePrimalWeight a b n)
    (degeneratePrimalWeight_pos_finite R hE n) (fun _ => ⟨zero_lt_one,ENNReal.one_lt_top⟩)
    rfl (fun _ _ => one_mul 1 |>.symm)
  simpa only [one_mul, degeneratePrimalKM] using (degenerateWeights_harmonic R hE n).1

theorem degenerateDualDoobKernel_semigroup (hE : EntranceZeroNaturalInfinity a b) (n : ℕ) :
    degenerateDualDoobKernel R n 0 = Kernel.id ∧
    (∀ t, IsMarkovKernel (degenerateDualDoobKernel R n t)) ∧
    (∀ s t, degenerateDualDoobKernel R n (s+t) =
      degenerateDualDoobKernel R n t ∘ₖ degenerateDualDoobKernel R n s) := by
  apply actualFellerKMDoobKernel_semigroup (degenerateDualFamily R) R.dual
    constructedScalarFiltration_null_initial zero_lt_one (degenerate_dualScale_pos R) (fun _ => 1)
    (degenerateDualWeight a b n) (measurable_degenerateDualWeight a b n)
    (degenerateDualWeight_pos_finite R hE n) (fun _ => ⟨zero_lt_one,ENNReal.one_lt_top⟩)
    rfl (fun _ _ => one_mul 1 |>.symm)
  simpa only [one_mul, degenerateDualKM] using (degenerateWeights_harmonic R hE n).2

/-- The odd-row unperturbed Doob semigroup at width n+1. -/
def degeneratePrimalSemigroup (hE : EntranceZeroNaturalInfinity a b) (n : ℕ) :
    MarkovSemigroup (interiorStrictChamber (Ioi 0) (n+1)) where
  kernel := degeneratePrimalDoobKernel R n
  zero := (degeneratePrimalDoobKernel_semigroup R hE n).1
  isMarkov := (degeneratePrimalDoobKernel_semigroup R hE n).2.1
  add := (degeneratePrimalDoobKernel_semigroup R hE n).2.2

/-- The even-row unperturbed Doob semigroup at width n+1. -/
def degenerateDualSemigroup (hE : EntranceZeroNaturalInfinity a b) (n : ℕ) :
    MarkovSemigroup (interiorStrictChamber (Ioi 0) (n+1)) where
  kernel := degenerateDualDoobKernel R n
  zero := (degenerateDualDoobKernel_semigroup R hE n).1
  isMarkov := (degenerateDualDoobKernel_semigroup R hE n).2.1
  add := (degenerateDualDoobKernel_semigroup R hE n).2.2

end MatrixBMDrift
