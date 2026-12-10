module

public import MatrixBMDrift.Section5BesqArrayOriginJointRegulators
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedCanonicalDrivers

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw PositiveTimePathLaw ContinuousPathHorizon

namespace MatrixBMDrift.ComparatorOrigin

/-- The eight fields of the zero-start reflected BESQ law, stated independently
of the constructor theorem. The solution checks both directions against the
formalisation's structure. -/
structure OriginSDER {n : ℕ} (δ : ℝ) (μ : ClosedChamber n)
    (Q : Measure C(Time,BesqArrayJointRecord n)) : Prop where
  probability : IsProbabilityMeasure Q
  initial : ∀ᵐ p ∂Q, p 0=(0,0)
  geometry : ∀ᵐ p ∂Q, ∀ t : PositiveTime, InHalfArray (p t.val).1
  regulators : ∀ᵐ p ∂Q, BesqJointRegulators p
  brownian : ∀ i : Particle n, IsBrownianReal (fun t p => (p t).2.2.2 i) Q
  independent : iIndepFun (fun (i : Particle n) p (t : Time) => (p t).2.2.2 i) Q
  fresh : ∀ s t : Time, s≤t → Indep
    (MeasurableSpace.comap (fun p : C(Time,BesqArrayJointRecord n) => (p t).2.2.2-(p s).2.2.2) inferInstance)
    (canonicalFiltration (E := BesqArrayJointRecord n) s) Q
  sums : ∀ (i : Particle n) (t : Time), TendstoInMeasure Q
    (itoSum (fun r p => Real.sqrt (2*(2*(p r).1 i.1 i.2))) (fun r p => (p r).2.2.2 i) t) atTop
    (fun p => (p t).1 i.1 i.2-(p 0).1 i.1 i.2-
      (∫ r in (0:ℝ)..(t:ℝ), levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1))
        (fun k => μ.val k/2) i.1 ((p r.toNNReal).1 i.1 i.2))-(p t).2.1 i+(p t).2.2.1 i)

end MatrixBMDrift.ComparatorOrigin
