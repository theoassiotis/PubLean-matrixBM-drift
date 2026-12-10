module

public import MatrixBMDrift.AppendixAGlobalConditionedInverseLampertiScalar

/-! Receiving bridge from the conditioned law's literal normalized Lamperti
identities to the actual original-coordinate local-canonical SDE. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- The normalized identity alone recovers the original local-canonical
Appendix-A equation, on the same source probability basis and filtration.
The all-path chamber clause permits the source's measurable safe version. -/
theorem DiffusionFamily.IsAdmissible.appendix_localCanonical_of_normalizedLamperti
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
      let φ := scalarLampertiPrimitive D.a (x i)
      φ (Y T ω i)=φ (x i)+B i T ω+
        (∫ r in Ioc (0:ℝ) (T:ℝ), D.a (Y r.toNNReal ω i)*
          deriv (deriv φ) (Y r.toNNReal ω i)+
          appendixSingularDrift D rate (Y r.toNNReal ω) i*deriv φ (Y r.toNNReal ω i))) :
    IsAppendixLocalCanonicalSolution B hB ℱ hBa hind
      (appendixSingularDrift D rate) (appendixDiffusionCoefficient D) (fun _ => x) Y := by
  have hcoeff := hD.appendix_coefficients_along_chamber_continuous hI hentrance
    rate horder hr Y hYc (ae_of_all _ hYch)
  have R : ScalarDiffusionRegularOn D.a D.b (Ioi 0) := by
    refine ⟨isOpen_Ioi,ordConnected_Ioi,?_,?_,?_⟩
    · exact hI ▸ hD.1.2.1.of_le (by norm_num)
    · exact hI ▸ hD.1.2.2.2
    · exact hI ▸ hD.1.2.2.1.continuousOn
  have hScalar (i : Fin n) := appendix_inverseLamperti_scalar_equation (hB i) ℱ (hBa i) (hind i)
    R (hx.1 i) (Classical.choice (exists_scalarInteriorExhaustion isOpen_Ioi ordConnected_Ioi (hx.1 i)))
    (fun t ω => Y t ω i) (fun t ω => appendixSingularDrift D rate (Y t ω) i)
    (fun t => (continuous_apply i).comp_stronglyMeasurable (hYa t))
    (hYc.mono fun _ h => (continuous_apply i).comp h) (fun ω t => (hYch ω t).1 i)
    (hcoeff.mono fun _ h => (continuous_apply i).comp h.1)
    (by
      filter_upwards [hLamperti i] with ω h T
      have h0 := h 0
      simp only [NNReal.coe_zero,Set.Ioc_self,Measure.restrict_empty,integral_zero_measure,add_zero] at h0
      have ht := h T
      dsimp only at h0 ht ⊢
      linarith only [h0,ht])
  choose hσa hσc hEq using hScalar
  exact ⟨hYa,hYc,hY0,fun i => hcoeff.mono fun _ h => (continuous_apply i).comp h.1,
    hσa,hσc,fun i T => (hEq i).mono fun _ h => h T⟩

/-- The actual conditioned candidate agrees with every constructed maximal
Appendix-A state once its literal normalized identity has been established.
No local Itô equation is assumed of that candidate. -/
theorem AppendixMaximalLocalSDE.eq_of_normalizedLamperti
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hI : D.interval=Ioi 0)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {n : ℕ} (hn : 0<n) {rate x : Row n} (horder : StrictMono rate) (hr : ∀ i, 0≤rate i)
    (hx : x∈positiveChamber n)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin n → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {ℱ : Filtration Time mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s≤t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    (S : AppendixMaximalLocalSDE D rate x B hB ℱ hBa hind)
    (Y : Time → Ω → Row n) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hY0 : Y 0=ᵐ[P] (fun _ => x)) (hYch : ∀ ω t, Y t ω∈positiveChamber n)
    (hLamperti : ∀ i, ∀ᵐ ω ∂P, ∀ T,
      let φ := scalarLampertiPrimitive D.a (x i)
      φ (Y T ω i)=φ (x i)+B i T ω+
        (∫ r in Ioc (0:ℝ) (T:ℝ), D.a (Y r.toNNReal ω i)*
          deriv (deriv φ) (Y r.toNNReal ω i)+
          appendixSingularDrift D rate (Y r.toNNReal ω) i*deriv φ (Y r.toNNReal ω i))) :
    ∀ᵐ ω ∂P, ∀ t, S.path t ω=Y t ω :=
  S.eq_of_localCanonical_chamber hn
    (hD.appendix_localCanonical_of_normalizedLamperti hI hentrance rate horder hr x hx
      B hB ℱ hBa hind Y hYa hYc hY0 hYch hLamperti) (ae_of_all _ hYch)

/-- The literal conditioned Lamperti identities identify the given path
with the global same-basis solution constructed by Appendix A. The supplied
Brownian scalar, pair and past clauses are precisely those of that solver. -/
theorem DiffusionFamily.IsAdmissible.exists_unique_appendix_globalSDE_of_normalizedLamperti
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
      let φ := scalarLampertiPrimitive D.a (x i)
      φ (Y T ω i)=φ (x i)+B i T ω+
        (∫ r in Ioc (0:ℝ) (T:ℝ), D.a (Y r.toNNReal ω i)*
          deriv (deriv φ) (Y r.toNNReal ω i)+
          appendixSingularDrift D rate (Y r.toNNReal ω) i*deriv φ (Y r.toNNReal ω i))) :
    ∃ S : AppendixMaximalLocalSDE D rate x B hB ℱ hBa hind,
      StronglyAdapted ℱ S.path ∧ StronglyAdapted ℱ S.noise ∧
      (∀ᵐ ω ∂P, S.lifetime ω=⊤) ∧ (∀ᵐ ω ∂P, ∀ t, S.path t ω=Y t ω) ∧
      ∀ R : AppendixMaximalLocalSDE D rate x B hB ℱ hBa hind,
        ∀ᵐ ω ∂P, R.lifetime ω=⊤ ∧ ∀ t,
          S.path t ω=R.path t ω ∧ S.noise t ω=R.noise t ω := by
  obtain ⟨S,hSa,hNa,_,hglobal,_,hUnique⟩ := hD.exists_unique_appendix_globalSDE
    hAO hI hentrance hn rate horder hr hYW x hx P B hB ℱ hBa hind hcross hjoint
  exact ⟨S,hSa,hNa,hglobal,
    S.eq_of_normalizedLamperti hD hI hentrance hn horder hr hx Y hYa hYc hY0 hYch hLamperti,hUnique⟩

end MatrixBMDrift
