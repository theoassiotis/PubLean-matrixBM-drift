module

public import MatrixBMDrift.AppendixAGlobalNonexplosion
public import MatrixBMDrift.AppendixAGlobalConditionedIdentification
public import MatrixBMDrift.AppendixBMixedTimeConfiguration
public import MatrixBMDrift.GeneralSpatialDensityVersion
public import MatrixBMDrift.AppendixBBesqSpatialDeterminantal

@[expose] public section

open MatrixBMDrift MatrixBMDrift.AppendixB
open Set Filter MeasureTheory ProbabilityTheory InfiniteDyson
open scoped NNReal ENNReal Topology BigOperators Classical

set_option backward.isDefEq.respectTransparency false

namespace ComparatorChecks.Appendices

/-- Proposition A.1, same-basis solution, simultaneous noncollision and uniqueness. -/
theorem appendixA1_globalSDE
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (hI : D.interval = Ioi 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {n : ℕ} (hn : 0 < n) (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hYW : ∀ i, YamadaWatanabe D.a (wideDrift D.a D.b (D.eigenfunction (rate i))))
    (x : Row n) (hx : x ∈ positiveChamber n)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Fin n → MatrixBMDrift.Time → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration MatrixBMDrift.Time mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P) :
    ∃ S : AppendixMaximalLocalSDE D rate x B hB ℱ hBa hind,
      StronglyAdapted ℱ S.path ∧ StronglyAdapted ℱ S.noise ∧
      S.path 0 =ᵐ[P] (fun _ => x) ∧ (∀ᵐ ω ∂P, S.lifetime ω = ⊤) ∧
      (∀ᵐ ω ∂P, Continuous (fun t => S.path t ω) ∧ Continuous (fun t => S.noise t ω) ∧
        (∀ t, S.path t ω ∈ positiveChamber n) ∧
        ∀ T i, S.path T ω i = x i +
          (∫ r in Ioc (0:ℝ) (T:ℝ), appendixSingularDrift D rate (S.path r.toNNReal ω) i)+S.noise T ω i) ∧
      ∀ R : AppendixMaximalLocalSDE D rate x B hB ℱ hBa hind,
        ∀ᵐ ω ∂P, R.lifetime ω = ⊤ ∧ ∀ t : MatrixBMDrift.Time,
          S.path t ω = R.path t ω ∧ S.noise t ω = R.noise t ω := by
  exact hD.exists_unique_appendix_globalSDE hAO hI hentrance hn rate horder hr hYW x hx
    P B hB ℱ hBa hind hcross hjoint

/-- Proposition A.1, original conditioned law and its recovered Brownian drivers. -/
theorem appendixA1_conditionedSDE
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (hI : D.interval = Ioi 0) (he : EntranceZeroNaturalInfinity D.a D.b)
    {n : ℕ} (hn : 0 < n) (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hYW : ∀ i, YamadaWatanabe D.a (wideDrift D.a D.b (D.eigenfunction (rate i))))
    (x : Row n) (hx : x ∈ positiveChamber n) :
    let Q := ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
    ∃ hQ : IsProbabilityMeasure Q,
    letI : IsProbabilityMeasure Q := hQ
    ∃ H : AppendixBrownianDriverContract Q (appendixObservationFiltration n)
        (fun t w i => appendixRecoveredBrownian D rate x i t w),
    ∃ S : AppendixMaximalLocalSDE D rate x (appendixRecoveredBrownian D rate x) H.brownian
      (appendixObservationFiltration n)
      (fun i t => (continuous_apply i).comp_stronglyMeasurable (H.adapted t)) H.increment_past,
      StronglyAdapted (appendixObservationFiltration n) S.path ∧
      StronglyAdapted (appendixObservationFiltration n) S.noise ∧
      (∀ᵐ w ∂Q, S.lifetime w = ⊤) ∧ (∀ᵐ w ∂Q, ∀ t, S.path t w = observe t w) ∧
      ∀ R : AppendixMaximalLocalSDE D rate x (appendixRecoveredBrownian D rate x) H.brownian
        (appendixObservationFiltration n)
        (fun i t => (continuous_apply i).comp_stronglyMeasurable (H.adapted t)) H.increment_past,
        ∀ᵐ w ∂Q, R.lifetime w = ⊤ ∧ ∀ t,
          S.path t w = R.path t w ∧ S.noise t w = R.noise t w := by
  exact ⟨hD.appendixConditioned_probability hAO rate horder hr x (hI ▸ hx),
    hD.appendixConditioned_recoveredBrownian hAO hI he hn rate horder hr x hx,
    hD.appendixConditioned_globalSDE hAO hI he hn rate horder hr hYW x hx⟩

/-- Appendix B, all factorial orders on every finite grid of positive physical times. -/
theorem appendixB_temporal {n : ℕ}
    (D : DiffusionFamily) (rate x : Row n) (hD : D.IsAdmissible)
    (hAO : D.AsymptoticallyOrdered) (hstrict : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hx : x ∈ orderedIn D.interval n) :
    ∃ p : MatrixBMDrift.Time → ℝ → ℝ → ℝ,
      (∀ t, Measurable (Function.uncurry (p t))) ∧
      (∀ t u, 0 < t → u ∈ D.interval → D.p t u =ᵐ[volume.restrict D.interval] p t u) ∧
      ∀ (J : Finset ℝ), J.Nonempty → (∀ t ∈ J, 0 < t) → ∀ k,
        let P := cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
        let K := gridExtendedKernel ({ D with p := p } : DiffusionFamily) rate x (J:=J)
        (∀ᵐ z ∂spaceTimeReference J k, 0 ≤ markedKernelDeterminant K z) ∧
          expectedFactorialMeasure
            (P.map (fun w t => Configuration.ofTuple (observe t.toNNReal w))) J k =
            (spaceTimeReference J k).withDensity (fun z => ENNReal.ofReal (markedKernelDeterminant K z)) := by
  simpa only [observedConfigurationLaw] using
    expectedFactorialMeasure_conditionedConfigurations D rate x hD hAO hstrict hr hx

/-- Appendix B, the actual general fixed-time array from a deterministic strict Gibbs top start. -/
theorem appendixB_spatial
    {j : ℕ} {D : DiffusionFamily} {rate : Row (j+1)} (H : GeneralSpatialDiffusionData D rate)
    {Ω : Type*} [MeasurableSpace Ω]
    (hYW : ∀ i, let b := wideDrift D.a D.b (D.eigenfunction (rate i))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z))
    (P : Measure Ω) (X W LP UP : MatrixBMDrift.Time → Ω → HalfArray (j+1)) (start : Chamber (j+1))
    (hInit : P.map (X 0) = gibbsLaw (Nat.succ_pos j) D.a D.b D.eigenfunction rate (Measure.dirac start.val))
    (hRef : IsReflectedHalfArray P X W LP UP D.a (levelDrift D.a D.b D.eigenfunction rate)) :
    ∃ p : MatrixBMDrift.Time → ℝ → ℝ → ℝ,
      (∀ t x, Measurable (p t x)) ∧
      (∀ t x, 0 < t → x ∈ D.interval → D.p t x =ᵐ[volume.restrict D.interval] p t x) ∧
      ∀ (t : MatrixBMDrift.Time), 0 < t → ∀ k : ℕ,
        let J := arrayLevelMarks (j+1)
        let K (a : J) (u : ℝ) (b : J) (v : ℝ) :=
          let D' : DiffusionFamily := { D with p := p }
          generalSpatialKernel (generalSpatialWeights D' rate) j
            (generalSpatialTerminalTest D' rate t start)
            ((besqSpatialMarksOrderIso j).symm a) u ((besqSpatialMarksOrderIso j).symm b) v
        (∀ᵐ u ∂spaceTimeReference J k, 0 ≤ markedKernelDeterminant K u) ∧
        InfiniteDyson.expectedFactorialMeasure (arrayConfigurationLaw (P.map (X t))
          (arrayLevelMarksEquiv (j+1))) J k =
        (spaceTimeReference J k).withDensity (fun u => ENNReal.ofReal (markedKernelDeterminant K u)) := by
  have hSpatial := H.exists_expectedFactorialMeasure_strictStart_supplied hYW P X W LP UP start hInit hRef
  obtain ⟨p, hp, ha, h⟩ := hSpatial
  refine ⟨p, hp, ha, fun t ht k => ?_⟩
  have hKernel :
      generalDiffusionSpatialMarkedKernel ({D with p := p} : DiffusionFamily) rate t start =
        fun a u b v =>
          let D' : DiffusionFamily := { D with p := p }
          generalSpatialKernel (generalSpatialWeights D' rate) j
            (generalSpatialTerminalTest D' rate t start)
            ((besqSpatialMarksOrderIso j).symm a) u ((besqSpatialMarksOrderIso j).symm b) v := by
    with_unfolding_all rfl
  simpa only [hKernel] using h t ht k

/-- Appendix B, the actual BESQ zero-entrance Gibbs array at positive time. -/
theorem appendixB_besqZeroEntrance
    (j : ℕ) (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber (j+1)) (hμ : StrictMono μ.val)
    (t : MatrixBMDrift.Time) (ht : 0 < t) (k : ℕ) :
    let J := arrayLevelMarks (j+1)
    let K (a : J) (x : ℝ) (b : J) (y : ℝ) :=
      besqSpatialKernel (δ/2-1) (besqSpatialActualRate μ) j t
        ((besqSpatialMarksOrderIso j).symm a) x ((besqSpatialMarksOrderIso j).symm b) y
    (∀ᵐ u ∂spaceTimeReference J k, 0 ≤ markedKernelDeterminant K u) ∧
    expectedFactorialMeasure (zeroEntranceArrayConfigurationLaw (Nat.succ_pos j) δ μ t) J k =
      (spaceTimeReference J k).withDensity (fun u => ENNReal.ofReal (markedKernelDeterminant K u)) := by
  have hSpatial := expectedFactorialMeasure_besqSpatialZeroEntrance j δ hδ μ hμ t ht k
  have hKernel : besqSpatialMarkedKernel j δ μ t =
    fun a x b y =>
      besqSpatialKernel (δ/2-1) (besqSpatialActualRate μ) j t
        ((besqSpatialMarksOrderIso j).symm a) x ((besqSpatialMarksOrderIso j).symm b) y := by
    with_unfolding_all rfl
  simpa only [hKernel] using hSpatial

/-- Appendix B, the zero-entrance BESQ Gibbs array after further reflected evolution. -/
theorem appendixB_besqZeroEntranceEvolution
    {Ω : Type*} [MeasurableSpace Ω] (j : ℕ) (δ : ℝ) (hδ : 2 ≤ δ)
    (μ : ClosedChamber (j+1)) (hμ : StrictMono μ.val) (P : Measure Ω)
    (X W LP UP : MatrixBMDrift.Time → Ω → HalfArray (j+1)) (t s : MatrixBMDrift.Time) (ht : 0 < t)
    (hInit : P.map (X 0) = zeroEntranceArrayLaw (Nat.succ_pos j) δ μ t)
    (hRef : IsReflectedHalfArray P X W LP UP (fun u => 2*u)
      (levelDrift (fun u => 2*u) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)))
    (k : ℕ) :
    let J := arrayLevelMarks (j+1)
    let K (a : J) (x : ℝ) (b : J) (y : ℝ) :=
      besqSpatialKernel (δ/2-1) (besqSpatialActualRate μ) j (t+s)
        ((besqSpatialMarksOrderIso j).symm a) x ((besqSpatialMarksOrderIso j).symm b) y
    (∀ᵐ u ∂spaceTimeReference J k, 0 ≤ markedKernelDeterminant K u) ∧
    expectedFactorialMeasure (arrayConfigurationLaw (P.map (X s)) (arrayLevelMarksEquiv (j+1)))
      J k = (spaceTimeReference J k).withDensity
        (fun u => ENNReal.ofReal (markedKernelDeterminant K u)) := by
  have hSpatial := expectedFactorialMeasure_besqSpatialSupplied j δ hδ μ hμ P X W LP UP t s ht hInit hRef k
  have hKernel : besqSpatialMarkedKernel j δ μ (t+s) =
    fun a x b y =>
      besqSpatialKernel (δ/2-1) (besqSpatialActualRate μ) j (t+s)
        ((besqSpatialMarksOrderIso j).symm a) x ((besqSpatialMarksOrderIso j).symm b) y := by
    with_unfolding_all rfl
  simpa only [hKernel] using hSpatial

end ComparatorChecks.Appendices
