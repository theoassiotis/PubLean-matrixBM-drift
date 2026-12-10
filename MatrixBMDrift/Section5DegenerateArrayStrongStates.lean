module

public import MatrixBMDrift.Section5DegenerateArrayStrongAssembly
public import MatrixBMDrift.Section5DegenerateArrayStrongBottomState

/-! Parameter-independent conversion of actual degenerate strong rows to
the shared native causal-state recursion. No spectral projection record
is needed: the proved native semigroup and strictness are used directly. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Multilevel InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw
namespace MatrixBMDrift

/-- A constructed actual row, its original causal data, strict positivity
and proved native Markov law give the generic typed-step certificate
consumed by `Section4GeneralStrongTypedStep.to_causalRowState`. -/
theorem Section4StrongRow.degenerate_typed_step
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {m r : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration Time mΩ} (F : Filtration Time mΩ)
    {B : Fin m → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {Y : Time → Ω → Row (r+1)} {ζ : Ω → Row m} {a β : ℝ → ℝ}
    {w : InterlacingWallIndices (Fin m) (Fin (r+1))}
    (U : Section4StrongRow P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) β (Ioi 0) w ζ Y)
    (hInit : U.path 0 = ζ) (hY : StronglyAdapted ℱ Y)
    (hYraw : StronglyAdapted F Y)
    (hWraw : StronglyAdapted F (reflectedRowDriver B))
    (hZraw : Measurable[F 0] ζ)
    (hInd : iIndepFun (fun i ω t => B i t ω) P)
    (hFresh : IndepFun (fun ω => ((fun t => Y t ω),ζ ω)) (fun ω t i => B i t ω) P)
    (hRaw : ∀ t,
      let G := naturalPast Y t ⊔ naturalPast (reflectedRowDriver B) t ⊔
        MeasurableSpace.comap (U.path 0) inferInstance
      Measurable[G] (U.path t) ∧ Measurable[G] (U.lowerPush t) ∧ Measurable[G] (U.upperPush t))
    (hReads : HasOriginalReflectedRowReadouts P ζ B U.path U.lowerPush U.upperPush Y)
    (Q : MarkovSemigroup (Row m))
    (hMarkov : HasMarkovLaw P U.path Q)
    (d : Time → Row m → Row m → ℝ) (hDensity : HasInteriorDensity Q d)
    (hPos : ∀ᵐ ω ∂P, ∀ t, U.path t ω ∈ positiveChamber m) :
    ∃ T : Section4GeneralStrongTypedStep P F Y ζ (reflectedRowDriver B) a β w d,
      HasMarkovLaw P T.path Q := by
  have hRawLE (t : Time) : naturalPast Y t ⊔ naturalPast (reflectedRowDriver B) t ⊔
      MeasurableSpace.comap (U.path 0) inferInstance ≤ F t := by
    rw [hInit]
    exact sup_le (sup_le
      (naturalPast_le_filtration F Y (fun s => (hYraw s).measurable) t)
      (naturalPast_le_filtration F _ (fun s => (hWraw s).measurable) t))
      ((hZraw.mono (F.mono bot_le) le_rfl).comap_le)
  have hWeak : ∀ᵐ ω ∂P, ∀ t, weakPositiveRow (U.path t ω) :=
    hPos.mono fun _ hp t => ⟨(hp t).1,(hp t).2.monotone⟩
  exact ⟨⟨U.path,U.lowerPush,U.upperPush,hInit,
    fun t => ((hRaw t).1.mono (hRawLE t) le_rfl).stronglyMeasurable,
    fun t => ((hRaw t).2.1.mono (hRawLE t) le_rfl).stronglyMeasurable,
    fun t => ((hRaw t).2.2.mono (hRawLE t) le_rfl).stronglyMeasurable,
    U.continuous,U.lowerPush_continuous,U.upperPush_continuous,hPos,⟨Q,hMarkov,hDensity⟩,
    U.isReflectedAbove hY hInd (by rw [hInit]; exact hFresh) hRaw hWeak,
    HasOriginalReflectedRowReadouts.full_path_factor hReads⟩,hMarkov⟩


/-- Produce the actual typed successor and retain its exact native law. -/
theorem exists_degenerateStrongEqualTypedStep
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration Time mΩ} {n : ℕ} {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    {B : Fin (n+1) → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (Y : Time → Ω → Row (n+1)) (hYA : StronglyAdapted ℱ Y)
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) ∧ ∀ t, Y t ω ∈ positiveChamber (n+1))
    (ξ : Ω → Row (n+1)) (hξ : StronglyMeasurable[ℱ 0] ξ)
    (hStart : ∀ᵐ ω ∂P, ξ ω ∈ positiveChamber (n+1) ∧
      InterlacingDiffusions.equalInterlaces (ξ ω) (Y 0 ω))
    (M : Measure (Row (n+1))) [IsProbabilityMeasure M] (hM : M (positiveChamber (n+1))ᶜ=0)
    (hDriverInd : iIndepFun (fun i ω t => B i t ω) P)
    (hFresh : IndepFun (fun ω => ((fun t => Y t ω),ξ ω)) (fun ω t i => B i t ω) P)
    (hAut : HasAutonomousLowerLaw P Y ξ (degenerateArrayPrimalSemigroup R hE n))
    (hInitialGibbs : P.map (fun ω => (Y 0 ω,ξ ω))=twoLevelLaw M (degenerateArraySameLink a b n))
    (F : Filtration Time mΩ) (hYraw : StronglyAdapted F Y)
    (hWraw : StronglyAdapted F (reflectedRowDriver B)) (hZraw : Measurable[F 0] ξ) :
    ∃ T : Section4GeneralStrongTypedStep P F Y ξ (reflectedRowDriver B) a (fun z => deriv a z-b z)
      (InterlacingWallIndices.equal (n+1)) (degenerateArrayDualDensity R n),
      HasMarkovLaw P T.path (degenerateArrayDualSemigroup R hE n) := by
  obtain ⟨U,hU0,hMarkov,hPos,hRaw,hReads⟩ := exists_degenerateStrongEqualStep
    R hE hYW hYWD (hB := hB) (hBa := hBa) (hind := hind)
    hNull Y hYA hY ξ hξ hStart M hM hDriverInd hFresh hAut hInitialGibbs
  exact U.degenerate_typed_step F hU0 hYA hYraw hWraw hZraw hDriverInd hFresh hRaw hReads
    (degenerateArrayDualSemigroup R hE n) hMarkov (degenerateArrayDualDensity R n)
    (degenerateArrayDualSemigroup_hasInteriorDensity R hE n) hPos

/-- Produce the actual typed successor and retain its exact native law. -/
theorem exists_degenerateStrongUnequalTypedStep
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration Time mΩ} {n : ℕ} {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    {B : Fin (n+2) → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (Y : Time → Ω → Row (n+1)) (hYA : StronglyAdapted ℱ Y)
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) ∧ ∀ t, Y t ω ∈ positiveChamber (n+1))
    (ξ : Ω → Row (n+2)) (hξ : StronglyMeasurable[ℱ 0] ξ)
    (hStart : ∀ᵐ ω ∂P, ξ ω ∈ positiveChamber (n+2) ∧
      InterlacingDiffusions.unequalInterlaces (ξ ω) (Y 0 ω))
    (M : Measure (Row (n+2))) [IsProbabilityMeasure M] (hM : M (positiveChamber (n+2))ᶜ=0)
    (hDriverInd : iIndepFun (fun i ω t => B i t ω) P)
    (hFresh : IndepFun (fun ω => ((fun t => Y t ω),ξ ω)) (fun ω t i => B i t ω) P)
    (hAut : HasAutonomousLowerLaw P Y ξ (degenerateArrayDualSemigroup R hE n))
    (hInitialGibbs : P.map (fun ω => (Y 0 ω,ξ ω))=twoLevelLaw M (degenerateArrayGrowLink a b n))
    (F : Filtration Time mΩ) (hYraw : StronglyAdapted F Y)
    (hWraw : StronglyAdapted F (reflectedRowDriver B)) (hZraw : Measurable[F 0] ξ) :
    ∃ T : Section4GeneralStrongTypedStep P F Y ξ (reflectedRowDriver B) a b
      (InterlacingWallIndices.unequal (n+1)) (degenerateArrayPrimalDensity R (n+1)),
      HasMarkovLaw P T.path (degenerateArrayPrimalSemigroup R hE (n+1)) := by
  obtain ⟨U,hU0,hMarkov,hPos,hRaw,hReads⟩ := exists_degenerateStrongUnequalStep
    R hE hYW hYWD (hB := hB) (hBa := hBa) (hind := hind)
    hNull Y hYA hY ξ hξ hStart M hM hDriverInd hFresh hAut hInitialGibbs
  exact U.degenerate_typed_step F hU0 hYA hYraw hWraw hZraw hDriverInd hFresh hRaw hReads
    (degenerateArrayPrimalSemigroup R hE (n+1)) hMarkov (degenerateArrayPrimalDensity R (n+1))
    (degenerateArrayPrimalSemigroup_hasInteriorDensity R hE (n+1)) hPos

end MatrixBMDrift
