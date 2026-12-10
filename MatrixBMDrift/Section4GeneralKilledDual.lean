module

public import MatrixBMDrift.Section4GeneralEqualInputs
public import MatrixBMDrift.BesqKilledDualLaw

/-! Actual killed dual witnesses from the ordinary scalar entrance data.
The lifetime family, its zero-absorbed continuous law and its density are
constructed here; no killed-dual law is supplied as a hypothesis. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift

def section4GeneralKilledDualExhaustion {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) :
    ScalarInteriorExhaustion (Ioi 0) (1 : ℝ) :=
  (exists_constructed_lifetimeScalarKernelFamily_of_regular R.dual zero_lt_one).choose

def section4GeneralKilledDualFamily {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) :
    ConstructedBesqLifetimeKernelFamily a (fun z => deriv a z-b z)
      (section4GeneralKilledDualExhaustion R) :=
  (exists_constructed_lifetimeScalarKernelFamily_of_regular R.dual zero_lt_one).choose_spec.some

/-- The density is that of the actual lifetime-killed dual family. -/
def section4GeneralKilledDualDensity {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) : Time → ℝ → ℝ → ℝ :=
  actualLifetimeRegularDensity (section4GeneralKilledDualFamily R) R.dual
    constructedScalarFiltration_null_initial zero_lt_one (by norm_num : (0 : ℝ)<1/2)

/-- Upper nonarrival of the dual forces its finite boundary trace to zero. -/
theorem section4GeneralKilledDual_finite_endpoint {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (he : EntranceZeroNaturalInfinity a b)
    (x : Ioi (0 : ℝ)) :
    ∀ᵐ ω ∂constructedScalarMeasure, ∀ L : Time,
      ((section4GeneralKilledDualFamily R).interior x).lifetime ω = (L : WithTop Time) →
        ((section4GeneralKilledDualFamily R).interior x).endpoint ω = 0 := by
  have hk : 0 < 1 / (a 1*1) := one_div_pos.mpr (mul_pos (R.positive 1 zero_lt_one) zero_lt_one)
  exact finite_lifetime_endpoint_eq_zero_of_upper_nonarrival
    ((section4GeneralKilledDualFamily R).interior x) R.dual zero_lt_one hk zero_lt_one
    (he.interlacing_nonregular_bounds R).2.2.2

/-- The actual dual, absorbed at its only finite endpoint, supplies the
complete Section-4 law interface with the canonical interior density. -/
theorem section4General_isKilledDualDensity {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (he : EntranceZeroNaturalInfinity a b) :
    IsKilledDualDensity a b (section4GeneralKilledDualDensity R) := by
  let F := section4GeneralKilledDualFamily R
  have hExists (x : Ioi (0 : ℝ)) := exists_constructed_absorbed_canonical_diffusion F R.dual x
    (section4GeneralKilledDual_finite_endpoint R he x)
  choose L hProb hSupp hMarkov hMP hMarg using hExists
  refine ⟨fun x => if hx : 0<x then L ⟨x,hx⟩ else 0,
    constructedZeroAbsorbedSemigroup F R.dual,?_⟩
  intro x hx
  simp only [dite_eq_left hx]
  refine ⟨hSupp ⟨x,hx⟩,hMarkov ⟨x,hx⟩,hMP ⟨x,hx⟩,?_⟩
  intro t ht
  rw [constructedZeroAbsorbedSemigroup_restrict F R.dual t ⟨x,hx⟩]
  exact actualLifetimeRegularDensity_hasDensityOn F R.dual zero_lt_one
    (by norm_num : (0 : ℝ)<1/2) ⟨x,hx⟩ ht

/-- A standalone existential receiver with no pre-existing dual law. -/
theorem exists_section4GeneralKilledDualDensity {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (he : EntranceZeroNaturalInfinity a b) :
    ∃ p : Time → ℝ → ℝ → ℝ, IsKilledDualDensity a b p :=
  ⟨section4GeneralKilledDualDensity R,section4General_isKilledDualDensity R he⟩

/-- Ordinary Section-4 scalar inputs suffice to construct the killed dual
of every selected wide-rate diffusion. The dual YW assumption is unnecessary
for this witness; compact regularity and the primal boundary tests suffice. -/
theorem DiffusionFamily.HasSmoothCoefficients.exists_section4GeneralKilledDualDensity
    {D : DiffusionFamily} (hcoef : D.HasSmoothCoefficients) (hI : D.interval=Ioi 0)
    (he : EntranceZeroNaturalInfinity D.a D.b) {θ : ℝ} (hθ0 : 0≤θ)
    (hθ : D.IsAdmissibleAt θ)
    (hYW : YamadaWatanabe D.a (wideDrift D.a D.b (D.eigenfunction θ))) :
    ∃ p : Time → ℝ → ℝ → ℝ,
      IsKilledDualDensity D.a (wideDrift D.a D.b (D.eigenfunction θ)) p :=
  MatrixBMDrift.exists_section4GeneralKilledDualDensity
    (hcoef.wideDrift_regularOn hθ hθ0 hI)
    (hcoef.entranceZeroNaturalInfinity_wideDrift hθ hθ0 hI he hYW)

/-- All selected rates admit a single rate-indexed choice of actual killed
dual densities, ready for the finite general array construction. -/
theorem DiffusionFamily.HasSmoothCoefficients.exists_section4GeneralKilledDualDensities
    {D : DiffusionFamily} (hcoef : D.HasSmoothCoefficients) (hI : D.interval=Ioi 0)
    (he : EntranceZeroNaturalInfinity D.a D.b) {n : ℕ} (rate : Row n)
    (hr : ∀ i, 0≤rate i) (hD : ∀ i, D.IsAdmissibleAt (rate i))
    (hYW : ∀ i, YamadaWatanabe D.a (wideDrift D.a D.b (D.eigenfunction (rate i)))) :
    ∃ p : ℝ → Time → ℝ → ℝ → ℝ, ∀ i,
      IsKilledDualDensity D.a (wideDrift D.a D.b (D.eigenfunction (rate i))) (p (rate i)) := by
  classical
  let good (θ : ℝ) := 0≤θ ∧ D.IsAdmissibleAt θ ∧
    YamadaWatanabe D.a (wideDrift D.a D.b (D.eigenfunction θ))
  let p (θ : ℝ) : Time → ℝ → ℝ → ℝ := if h : good θ then
    section4GeneralKilledDualDensity (hcoef.wideDrift_regularOn h.2.1 h.1 hI) else 0
  refine ⟨p,fun i => ?_⟩
  have hi : good (rate i) := ⟨hr i,hD i,hYW i⟩
  simpa only [p,dite_eq_left hi] using section4General_isKilledDualDensity
    (hcoef.wideDrift_regularOn (hD i) (hr i) hI)
    (hcoef.entranceZeroNaturalInfinity_wideDrift (hD i) (hr i) hI he (hYW i))

end MatrixBMDrift
