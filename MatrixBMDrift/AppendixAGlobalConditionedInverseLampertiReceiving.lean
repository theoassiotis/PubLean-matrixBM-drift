module

public import MatrixBMDrift.AppendixAGlobalConditionedInverseLamperti
public import MatrixBMDrift.AppendixAGlobalConditionedLampertiTest
public import MatrixBMDrift.AppendixAGlobalConditionedIntegratingFactorClock

/-! Exact receiving adapters for the conditioned normalized time primitive. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- The actual normalized time-primitive identity is exactly the literal
Lamperti identity used by the inverse theorem, including its time convention. -/
theorem appendix_normalizedLamperti_Ioc_of_timePrimitive
    {D : DiffusionFamily} {n : ℕ} {rate x : Row n}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Fin n → Time → Ω → ℝ} {Y : Time → Ω → Row n}
    (h : ∀ i, ∀ᵐ ω ∂P, ∀ T,
      scalarLampertiPrimitive D.a (x i) (Y T ω i)=
        scalarLampertiPrimitive D.a (x i) (x i)+B i T ω+
          appendixTimePrimitive (fun t ω => appendixLampertiDrift D rate x (Y t ω) i) T ω) :
    ∀ i, ∀ᵐ ω ∂P, ∀ T,
      let φ := scalarLampertiPrimitive D.a (x i)
      φ (Y T ω i)=φ (x i)+B i T ω+
        (∫ r in Ioc (0:ℝ) (T:ℝ), D.a (Y r.toNNReal ω i)*
          deriv (deriv φ) (Y r.toNNReal ω i)+
          appendixSingularDrift D rate (Y r.toNNReal ω) i*deriv φ (Y r.toNNReal ω i)) := by
  intro i
  filter_upwards [h i] with ω he T
  have ht := he T
  dsimp only [appendixTimePrimitive,appendixLampertiDrift] at ht
  rw [intervalIntegral.integral_of_le T.coe_nonneg] at ht
  simpa only [iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero] using ht

/-- Exact normalized time-primitive receiving interface on the actual source basis. -/
theorem DiffusionFamily.IsAdmissible.appendix_localCanonical_of_lampertiTimePrimitive
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hI : D.interval=Ioi 0)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0≤rate i)
    (x : Row n) (hx : x∈positiveChamber n)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : Fin n → Time → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration Time mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s≤t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (Y : Time → Ω → Row n) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hY0 : Y 0=ᵐ[P] (fun _ => x)) (hYch : ∀ ω t, Y t ω∈positiveChamber n)
    (hLamperti : ∀ i, ∀ᵐ ω ∂P, ∀ T,
      scalarLampertiPrimitive D.a (x i) (Y T ω i)=
        scalarLampertiPrimitive D.a (x i) (x i)+B i T ω+
          appendixTimePrimitive (fun t ω => appendixLampertiDrift D rate x (Y t ω) i) T ω) :
    IsAppendixLocalCanonicalSolution B hB ℱ hBa hind
      (appendixSingularDrift D rate) (appendixDiffusionCoefficient D) (fun _ => x) Y :=
  hD.appendix_localCanonical_of_normalizedLamperti hI hentrance rate horder hr x hx
    B hB ℱ hBa hind Y hYa hYc hY0 hYch
      (appendix_normalizedLamperti_Ioc_of_timePrimitive hLamperti)

/-- Exact normalized time-primitive receiving interface on the actual source basis. -/
theorem DiffusionFamily.IsAdmissible.exists_unique_appendix_globalSDE_of_lampertiTimePrimitive
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered) (hI : D.interval=Ioi 0)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {n : ℕ} (hn : 0<n) (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0≤rate i)
    (hYW : ∀ i, YamadaWatanabe D.a (wideDrift D.a D.b (D.eigenfunction (rate i))))
    (x : Row n) (hx : x∈positiveChamber n)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : Fin n → Time → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration Time mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s≤t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i≠j → ∀ s t, s≤t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i≠j → ∀ s t, s≤t → Indep
      (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (Y : Time → Ω → Row n) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hY0 : Y 0=ᵐ[P] (fun _ => x)) (hYch : ∀ ω t, Y t ω∈positiveChamber n)
    (hLamperti : ∀ i, ∀ᵐ ω ∂P, ∀ T,
      scalarLampertiPrimitive D.a (x i) (Y T ω i)=
        scalarLampertiPrimitive D.a (x i) (x i)+B i T ω+
          appendixTimePrimitive (fun t ω => appendixLampertiDrift D rate x (Y t ω) i) T ω) :
    ∃ S : AppendixMaximalLocalSDE D rate x B hB ℱ hBa hind,
      StronglyAdapted ℱ S.path ∧ StronglyAdapted ℱ S.noise ∧
      (∀ᵐ ω ∂P, S.lifetime ω=⊤) ∧ (∀ᵐ ω ∂P, ∀ t, S.path t ω=Y t ω) ∧
      ∀ R : AppendixMaximalLocalSDE D rate x B hB ℱ hBa hind,
        ∀ᵐ ω ∂P, R.lifetime ω=⊤ ∧ ∀ t,
          S.path t ω=R.path t ω ∧ S.noise t ω=R.noise t ω :=
  hD.exists_unique_appendix_globalSDE_of_normalizedLamperti hAO hI hentrance hn rate horder hr hYW
    x hx B hB ℱ hBa hind hcross hjoint Y hYa hYc hY0 hYch
      (appendix_normalizedLamperti_Ioc_of_timePrimitive hLamperti)

end MatrixBMDrift
