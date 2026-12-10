module

public import MatrixBMDrift.BesqKilledDualMartingale
public import MatrixBMDrift.TwoLevel

/-! The actual absorbed wide-BESQ scalar dual satisfies the exact Section 4
killed-dual-law interface, with the canonical lifetime density. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift

/-- The actual dual's completed Markov semigroup, absorbing at zero. -/
def wideBesqAbsorbedDualSemigroup {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate) :
    MarkovSemigroup ℝ :=
  constructedZeroAbsorbedSemigroup (wideBesqDualFamily hν hrate) (wideBesqDual_regularOn hν hrate)

/-- The canonical actual lifetime density represents the interior law of
the genuine continuous dual diffusion absorbed at zero. -/
theorem wideBesq_isKilledDualDensity {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate) :
    IsKilledDualDensity (fun x => 2*x)
      (wideDrift (fun x => 2*x) (fun _ => 2*(ν+1)) (besselPhi ν rate))
      (wideBesqKilledDualDensity hν hrate) := by
  let F := wideBesqDualFamily hν hrate
  let R := wideBesqDual_regularOn hν hrate
  have hExists (x : Ioi (0 : ℝ)) := exists_constructed_absorbed_canonical_diffusion F R x
    (wideBesqDual_finite_endpoint hν hrate x)
  choose L hProb hSupp hMarkov hMP hMarg using hExists
  refine ⟨fun x => if hx : 0 < x then L ⟨x,hx⟩ else 0,
    wideBesqAbsorbedDualSemigroup hν hrate,?_⟩
  intro x hx
  simp only [dite_eq_left hx]
  refine ⟨hSupp ⟨x,hx⟩,hMarkov ⟨x,hx⟩,hMP ⟨x,hx⟩,?_⟩
  intro t ht
  change HasDensityOn (((constructedZeroAbsorbedSemigroup F R).kernel t x).restrict (Ioi 0))
    volume (Ioi 0) _
  rw [constructedZeroAbsorbedSemigroup_restrict F R t ⟨x,hx⟩]
  have h := wideBesqKilledDualKernel_density hν hrate ⟨x,hx⟩ ht
  have heq : wideBesqKilledDualKernel hν hrate t x = F.kernel R (⟨x,hx⟩,t) :=
    F.realStartKernel_apply_of_mem R (x,t) hx
  rwa [heq] at h

end MatrixBMDrift
