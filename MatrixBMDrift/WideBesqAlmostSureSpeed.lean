module
public import MatrixBMDrift.WideBesqAlmostSureSpeedReceiving
public import MatrixBMDrift.WideBesqAlmostSureSpeedLawTransfer

/-! # Source Eq. (16): almost-sure continuous-time quadratic speed

For every strictly positive starting state, the supplied intrinsic wide-BESQ
law has quadratic speed 2 rate on one event at all continuous times. The proof
uses the actual strong scalar reference, canonical Ito energy, monotone drift
interpolation and checked whole-continuous-path law equality.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open LaguerreGeneral.Internal
namespace MatrixBMDrift

/-- The actual deterministic-start strong scalar has continuous-time speed,
using the supplied intrinsic law only to identify its integer-time speed. -/
theorem StrongWideBesqBottom.ae_continuous_quadratic_speed_of_intrinsic
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration Time mΩ} {B : Time → Ω → ℝ}
    {δ rate x : ℝ} {L : ℝ → Measure RealPath}
    (h : IsWideBESQ δ rate L) (hδ : 2≤δ) (hr : 0≤rate) (hx : 0≤x)
    (S : StrongWideBesqBottom P ℱ B (fun _ => x) (show 0≤δ/2-1 by linarith) hr)
    (hB : IsBrownianReal B P) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s≤t → Indep
      (MeasurableSpace.comap (fun w => B t w-B s w) inferInstance) (ℱ s) P) :
    ∀ᵐ w ∂P, Tendsto (fun t : Time => S.path t w/(t : ℝ)^2) atTop (𝓝 (2*rate)) := by
  apply wideBesq_continuous_quadratic_speed_of_canonical_equation hB ℱ hBa hind
    (show 0≤δ/2-1 by linarith) hr hx S.path S.adapted
    (S.geometry.mono fun _ hw => hw.1) (S.geometry.mono fun _ hw => hw.2)
    S.natural_markov (ae_of_all _ fun w => congrFun S.initial w)
    (StrongWideBesqBottom.ae_integer_quadratic_speed_of_intrinsic h hδ hr hx S)
  exact S.canonicalIto_allTime hB hBa hind

/-- Source Eq. (16) for every supplied wide-BESQ law from a strictly positive
initial state. The limit holds almost surely at all continuous nonnegative
times, and includes zero rate. -/
theorem IsWideBESQ.ae_tendsto_quadratic_speed {δ rate x : ℝ}
    {L : ℝ → Measure RealPath} (h : IsWideBESQ δ rate L)
    (hδ : 2≤δ) (hr : 0≤rate) (hx : 0<x) :
    ∀ᵐ w ∂L x, Tendsto (fun t : Time => w.val t/(t : ℝ)^2) atTop (𝓝 (2*rate)) := by
  let := constructedScalarMeasure_probability
  let S := strongWideBesqSpeedReference (show 0≤δ/2-1 by linarith) hr hx
  exact h.ae_continuous_quadratic_speed_of_strongBottom hδ hr hx.le S
    (S.ae_continuous_quadratic_speed_of_intrinsic h hδ hr hx.le
      constructedScalarBrownian_isBrownianReal constructedScalarBrownian_adapted constructedScalarBrownian_indep_past)

end MatrixBMDrift
