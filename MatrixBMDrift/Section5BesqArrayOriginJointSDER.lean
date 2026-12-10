module

public import MatrixBMDrift.Section5BesqArrayOriginJointBrownian
public import MatrixBMDrift.Section5BesqArrayOriginJointIto
public import MatrixBMDrift.Section5BesqArrayOriginJointRegulators

/-! The original BESQ array equation on its full joint natural filtration,
with all positions, separate wall pushes and drivers initialized at zero. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw PositiveTimePathLaw ContinuousPathHorizon
namespace MatrixBMDrift

/-- The reflected equation on the canonical joint history. The positions
are strictly in their own rows at positive times and all zero initially.
The additive readouts are the two actual wall pushes and the Brownian
driver, each with continuous zero-start paths. -/
structure IsBesqOriginArraySDER {n : ℕ} (δ : ℝ) (μ : ClosedChamber n)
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

/-- There is a zero-start reflected BESQ array on the canonical joint
filtration. It preserves the original position law, exact Gibbs marginals
and the original joint law of every strictly positive restart. -/
theorem exists_besq_array_origin_sder
    (j : ℕ) (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber (j+1)) (hμ : StrictMono μ.val) :
    ∃ (P : Measure C(Time,HalfArray (j+1)))
      (A : ∀ a : PositiveTime, BesqGibbsArrayTail (Nat.succ_pos j) δ μ a)
      (R : ∀ a : PositiveTime, BesqGibbsArraySample (j+1) → C(Time,BesqArrayJointRecord (j+1)))
      (Q : Measure C(Time,BesqArrayJointRecord (j+1))),
      IsProbabilityMeasure P ∧ IsBesqOriginArraySDER δ μ Q ∧
      Q.map besqArrayPositionRecord=P ∧
      (∀ a : PositiveTime, P.map (fun p => p a.val)=besqZeroEntranceGibbs (Nat.succ_pos j) δ μ a.val) ∧
      (∀ a, Measurable (R a)) ∧
      (∀ a, ∀ᵐ ω ∂(A a).measure, ∀ t,
        R a ω t=besqArrayJointValue (A a).position (A a).driver (A a).lowerPush (A a).upperPush t ω) ∧
      (∀ a : PositiveTime, Q.map (shiftCentered a.val)=(A a).measure.map (R a)) := by
  obtain ⟨P,A,R,Q,G,hP,hQ,hOrigin,hProj,hMarg,hRm,hR,hTail,hGm,hG,hDlaw⟩ :=
    exists_besq_array_origin_joint_continuous j δ hδ μ hμ
  let : IsProbabilityMeasure Q := hQ
  have hInit : ∀ᵐ p ∂Q, p 0=(0,0) := hOrigin.mono fun _ hp => Prod.ext hp.1 hp.2.1
  have hZero : ∀ᵐ p ∂Q, (p 0).1=0 ∧ (p 0).2=0 := hOrigin.mono fun _ hp => ⟨hp.1,hp.2.1⟩
  have hGeo : ∀ᵐ p ∂Q, ∀ t : PositiveTime, InHalfArray (p t.val).1 :=
    hOrigin.mono fun _ hp => hp.2.2.2
  obtain ⟨hB,hIndependent,_⟩ := besq_array_origin_joint_brownian Q G hGm hG hDlaw
  have hFresh := besq_array_origin_joint_vector_increment_indep A R hRm hR Q hInit hTail
  have hReg := besq_array_origin_joint_regulators A R hRm hR Q
    (hOrigin.mono fun _ hp => hp.2.1) hTail
  refine ⟨P,A,R,Q,hP,⟨hQ,hInit,hGeo,hReg,hB,hIndependent,hFresh,?_⟩,hProj,hMarg,hRm,hR,hTail⟩
  intro i
  exact besq_array_origin_joint_ito_sums δ hδ μ A R hRm hR Q hZero hGeo hTail i (hB i)
    (besq_array_joint_scalar_increment_indep_of_vector Q hFresh i)

end MatrixBMDrift
