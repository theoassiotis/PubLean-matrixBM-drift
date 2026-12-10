module

public import MatrixBMDrift.Section5DegenerateArrayMain
public import MatrixBMDrift.Section4GeneralStrongSteps

/-! Actual original-basis degenerate adjacent constructions. These local
producers create their upper processes and recover all-time strictness
from the checked degenerate pair laws. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw
namespace MatrixBMDrift

/-- A physical native adjacent equation supplies its linked path law. -/
theorem degenerateEqualArrayPairLaw_of_reflected
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    (M : Measure (Row (n+1))) [IsProbabilityMeasure M] (hM : M (positiveChamber (n+1))ᶜ=0)
    (P : Measure Ω) (X : Time → Ω → Row (n+1))
    (Y W Kplus Kminus : Time → Ω → Row (n+1))
    (hX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) ∧ ∀ t, X t ω ∈ positiveChamber (n+1))
    (hAut : HasAutonomousLowerLaw P X (Y 0) (degenerateArrayPrimalSemigroup R hE n))
    (hInit : P.map (fun ω => (X 0 ω,Y 0 ω))=twoLevelLaw M (degenerateArraySameLink a b n))
    (hReflected : IsReflectedAbove P X Y W Kplus Kminus a (fun z => deriv a z-b z)
      (InterlacingWallIndices.equal (n+1)).lower (InterlacingWallIndices.equal (n+1)).upper) :
    Nonempty (DegenerateEqualArrayPairLaw R hE P n X Y) := by
  letI : IsProbabilityMeasure P := hAut.1
  let w := InterlacingWallIndices.equal (n+1)
  have hR := hReflected
  have hData := hR
  obtain ⟨hMeas,hY0,_,hInd,hFresh,hAdapt,hGeom,_⟩ := hData
  have hY (t : Time) : Measurable (Y t) :=
    (hAdapt t).1.mono (sup_le (sup_le (naturalPast_le X (fun u => (hMeas u).1) t)
      (naturalPast_le W (fun u => (hMeas u).2) t)) hY0.comap_le) le_rfl
  have hBounds : ∀ᵐ ω ∂P, ∀ t,
      (∀ i j, w.lower i=some j → X t ω j ≤ Y t ω i) ∧
      (∀ i j, w.upper i=some j → Y t ω i ≤ X t ω j) :=
    hGeom.mono fun _ h t =>
      ⟨fun i j hj => (h.2.2 i).1 j (Option.mem_def.mpr hj) t,
        fun i j hj => (h.2.2 i).2.1 j (Option.mem_def.mpr hj) t⟩
  obtain ⟨V,hV,hRead,hSDER⟩ := hR.exists_canonicalReflectedSDER w R.dual (hX.mono fun _ h => h.1)
  exact degenerateEqualArrayPairLaw_of_record R hE hYW hYWD M hM P X Y W Kplus Kminus
    hX hAut hInit (fun t => (hMeas t).1) hY hInd hFresh hBounds V hV hRead hSDER

/-- The actual strong equal dual upper row on the original Brownian basis. -/
theorem exists_degenerateStrongEqualRow
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration Time mΩ} {n : ℕ} {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a (fun z => deriv a z-b z))
    {B : Fin (n+1) → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (Y : Time → Ω → Row (n+1)) (hYA : StronglyAdapted ℱ Y)
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) ∧ ∀ t, Y t ω ∈ positiveChamber (n+1))
    (ξ : Ω → Row (n+1)) (hξ : StronglyMeasurable[ℱ 0] ξ)
    (hInit : ∀ᵐ ω ∂P, ξ ω ∈ positiveChamber (n+1) ∧
      InterlacingDiffusions.equalInterlaces (ξ ω) (Y 0 ω)) :
    Nonempty (Section4StrongRow P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z))
      (fun z => deriv a z-b z) (Ioi 0) (InterlacingWallIndices.equal (n+1)) ξ Y) := by
  obtain ⟨ρ,L,_,_,hρ,hLip,hNoise⟩ := hYW.pinnedCompatibility
  have hLower : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) ∧
      ∀ t, StrictMono (Y t ω) ∧ ∀ i, Y t ω i ∈ Ioi (0 : ℝ) :=
    hY.mono fun _ h => ⟨h.1,fun t => ⟨(h.2 t).2,(h.2 t).1⟩⟩
  have hStart : ∀ᵐ ω ∂P, (∀ i, ξ ω i ∈ Ioi (0 : ℝ)) ∧
      (∀ i r, (InterlacingWallIndices.equal (n+1)).lower i=some r → Y 0 ω r ≤ ξ ω i) ∧
      (∀ i r, (InterlacingWallIndices.equal (n+1)).upper i=some r → ξ ω i ≤ Y 0 ω r) :=
    hInit.mono fun ω h => ⟨h.1.1,InterlacingWallIndices.equal_weak_incidence h.2⟩
  exact exists_section4StrongRow_of_regular R.dual zero_lt_one
    hNull hYA hLower hξ hStart hρ L 2 hLip (fun x hx y hy _ => hNoise x hx y hy)
    (degenerate_dualScale_pos R) zero_lt_one
    (hE.interlacing_nonregular_bounds R).2.2.2
    (Or.inr fun i => ⟨i,InterlacingWallIndices.equal_lower i⟩)

/-- Construct the original upper row and prove its noncollision and exact
native semigroup; no previously supplied upper process is an input. -/
theorem exists_degenerateStrongEqualStep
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
    (hInitialGibbs : P.map (fun ω => (Y 0 ω,ξ ω))=twoLevelLaw M (degenerateArraySameLink a b n)) :
    ∃ U : Section4StrongRow P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z))
      (fun z => deriv a z-b z) (Ioi 0) (InterlacingWallIndices.equal (n+1)) ξ Y,
      U.path 0=ξ ∧ HasMarkovLaw P U.path (degenerateArrayDualSemigroup R hE n) ∧
      (∀ᵐ ω ∂P, ∀ t, U.path t ω ∈ positiveChamber (n+1)) ∧
      (∀ t, let F := naturalPast Y t ⊔ naturalPast (reflectedRowDriver B) t ⊔
        MeasurableSpace.comap (U.path 0) inferInstance
        Measurable[F] (U.path t) ∧ Measurable[F] (U.lowerPush t) ∧ Measurable[F] (U.upperPush t)) ∧
      HasOriginalReflectedRowReadouts P ξ B U.path U.lowerPush U.upperPush Y := by
  obtain ⟨U⟩ := exists_degenerateStrongEqualRow R hE hYWD hNull Y hYA hY ξ hξ hStart
  obtain ⟨ρ,Lb,_,_,hρ,hLip,hNoise⟩ := hYWD.pinnedCompatibility
  let RU := R.dual
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion RU.isOpen RU.ordConnected zero_lt_one
  have hLower : ∀ᵐ ω ∂P, ∀ t, StrictMono (Y t ω) ∧ ∀ i, Y t ω i ∈ Ioi (0 : ℝ) :=
    hY.mono fun _ h t => ⟨(h.2 t).2,(h.2 t).1⟩
  have hσ : ContinuousOn (fun z : ℝ => Real.sqrt (2*a z)) (Ioi 0) :=
    (continuousOn_const.mul RU.diffusion.continuousOn).sqrt
  have reads (V : Section4StrongRow P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z))
      (fun z => deriv a z-b z) (Ioi 0) (InterlacingWallIndices.equal (n+1)) ξ Y) :
      HasOriginalReflectedRowReadouts P ξ B V.path V.lowerPush V.upperPush Y :=
    V.original_readouts E hξ hYA (hY.mono fun _ h => h.1) hLower Lb 2 hLip hσ hρ
      (fun x hx y hy _ => hNoise x hx y hy)
  obtain ⟨V,hV0,_,_,hRaw⟩ := U.exists_raw_causal_version_at_initial hξ.measurable hYA (reads U)
  have hYm (t : Time) : Measurable (Y t) := ((hYA t).mono (ℱ.le t)).measurable
  have hAutV : HasAutonomousLowerLaw P Y (V.path 0) (degenerateArrayPrimalSemigroup R hE n) :=
    hAut.congr_retained_label hYm (.of_forall fun _ _ => rfl) V.initial.symm
  have hFreshV : IndepFun (fun ω => ((fun t => Y t ω),V.path 0 ω)) (fun ω t i => B i t ω) P :=
    hFresh.congr (V.initial.symm.mono fun _ h => Prod.ext rfl h) EventuallyEq.rfl
  have hPair : (fun ω => (Y 0 ω,V.path 0 ω)) =ᵐ[P] fun ω => (Y 0 ω,ξ ω) :=
    V.initial.mono fun _ h => Prod.ext rfl h
  have hInitV : P.map (fun ω => (Y 0 ω,V.path 0 ω))=twoLevelLaw M (degenerateArraySameLink a b n) :=
    (Measure.map_congr hPair).trans hInitialGibbs
  have hRef := V.isReflectedAbove hYA hDriverInd hFreshV hRaw V.weakPositive_equal
  let H := (degenerateEqualArrayPairLaw_of_reflected R hE hYW hYWD M hM
    P Y V.path (reflectedRowDriver B) V.lowerPush V.upperPush hY hAutV hInitV hRef).some
  have hNative := H.native_projection hYm (fun t => ((V.adapted t).mono (ℱ.le t)).measurable)
  exact ⟨V,hV0,hNative.1,hNative.2.1,hRaw,reads V⟩

/-- A physical native adjacent equation supplies its linked path law. -/
theorem degenerateUnequalArrayPairLaw_of_reflected
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    (M : Measure (Row (n+2))) [IsProbabilityMeasure M] (hM : M (positiveChamber (n+2))ᶜ=0)
    (P : Measure Ω) (X : Time → Ω → Row (n+1))
    (Y W Kplus Kminus : Time → Ω → Row (n+2))
    (hX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) ∧ ∀ t, X t ω ∈ positiveChamber (n+1))
    (hAut : HasAutonomousLowerLaw P X (Y 0) (degenerateArrayDualSemigroup R hE n))
    (hInit : P.map (fun ω => (X 0 ω,Y 0 ω))=twoLevelLaw M (degenerateArrayGrowLink a b n))
    (hReflected : IsReflectedAbove P X Y W Kplus Kminus a b
      (InterlacingWallIndices.unequal (n+1)).lower (InterlacingWallIndices.unequal (n+1)).upper) :
    Nonempty (DegenerateUnequalArrayPairLaw R hE P n X Y) := by
  letI : IsProbabilityMeasure P := hAut.1
  let w := InterlacingWallIndices.unequal (n+1)
  have hR := hReflected
  have hData := hR
  obtain ⟨hMeas,hY0,_,hInd,hFresh,hAdapt,hGeom,_⟩ := hData
  have hY (t : Time) : Measurable (Y t) :=
    (hAdapt t).1.mono (sup_le (sup_le (naturalPast_le X (fun u => (hMeas u).1) t)
      (naturalPast_le W (fun u => (hMeas u).2) t)) hY0.comap_le) le_rfl
  have hBounds : ∀ᵐ ω ∂P, ∀ t,
      (∀ i j, w.lower i=some j → X t ω j ≤ Y t ω i) ∧
      (∀ i j, w.upper i=some j → Y t ω i ≤ X t ω j) :=
    hGeom.mono fun _ h t =>
      ⟨fun i j hj => (h.2.2 i).1 j (Option.mem_def.mpr hj) t,
        fun i j hj => (h.2.2 i).2.1 j (Option.mem_def.mpr hj) t⟩
  obtain ⟨V,hV,hRead,hSDER⟩ := hR.exists_canonicalReflectedSDER w R (hX.mono fun _ h => h.1)
  exact degenerateUnequalArrayPairLaw_of_record R hE hYW hYWD M hM P X Y W Kplus Kminus
    hX hAut hInit (fun t => (hMeas t).1) hY hInd hFresh hBounds V hV hRead hSDER

/-- The actual strong unequal primal upper row on the original Brownian basis. -/
theorem exists_degenerateStrongUnequalRow
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration Time mΩ} {n : ℕ} {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b)
    {B : Fin (n+2) → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (Y : Time → Ω → Row (n+1)) (hYA : StronglyAdapted ℱ Y)
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) ∧ ∀ t, Y t ω ∈ positiveChamber (n+1))
    (ξ : Ω → Row (n+2)) (hξ : StronglyMeasurable[ℱ 0] ξ)
    (hInit : ∀ᵐ ω ∂P, ξ ω ∈ positiveChamber (n+2) ∧
      InterlacingDiffusions.unequalInterlaces (ξ ω) (Y 0 ω)) :
    Nonempty (Section4StrongRow P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z))
      b (Ioi 0) (InterlacingWallIndices.unequal (n+1)) ξ Y) := by
  obtain ⟨ρ,L,_,_,hρ,hLip,hNoise⟩ := hYW.pinnedCompatibility
  have hLower : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) ∧
      ∀ t, StrictMono (Y t ω) ∧ ∀ i, Y t ω i ∈ Ioi (0 : ℝ) :=
    hY.mono fun _ h => ⟨h.1,fun t => ⟨(h.2 t).2,(h.2 t).1⟩⟩
  have hStart : ∀ᵐ ω ∂P, (∀ i, ξ ω i ∈ Ioi (0 : ℝ)) ∧
      (∀ i r, (InterlacingWallIndices.unequal (n+1)).lower i=some r → Y 0 ω r ≤ ξ ω i) ∧
      (∀ i r, (InterlacingWallIndices.unequal (n+1)).upper i=some r → ξ ω i ≤ Y 0 ω r) :=
    hInit.mono fun ω h => ⟨h.1.1,InterlacingWallIndices.unequal_weak_incidence h.2⟩
  exact exists_section4StrongRow_of_regular R zero_lt_one
    hNull hYA hLower hξ hStart hρ L 2 hLip (fun x hx y hy _ => hNoise x hx y hy)
    zero_lt_one zero_lt_one
    (hE.interlacing_nonregular_bounds R).2.1
    (Or.inl (hE.interlacing_nonregular_bounds R).1)

/-- Construct the original upper row and prove its noncollision and exact
native semigroup; no previously supplied upper process is an input. -/
theorem exists_degenerateStrongUnequalStep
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
    (hInitialGibbs : P.map (fun ω => (Y 0 ω,ξ ω))=twoLevelLaw M (degenerateArrayGrowLink a b n)) :
    ∃ U : Section4StrongRow P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z))
      b (Ioi 0) (InterlacingWallIndices.unequal (n+1)) ξ Y,
      U.path 0=ξ ∧ HasMarkovLaw P U.path (degenerateArrayPrimalSemigroup R hE (n+1)) ∧
      (∀ᵐ ω ∂P, ∀ t, U.path t ω ∈ positiveChamber (n+2)) ∧
      (∀ t, let F := naturalPast Y t ⊔ naturalPast (reflectedRowDriver B) t ⊔
        MeasurableSpace.comap (U.path 0) inferInstance
        Measurable[F] (U.path t) ∧ Measurable[F] (U.lowerPush t) ∧ Measurable[F] (U.upperPush t)) ∧
      HasOriginalReflectedRowReadouts P ξ B U.path U.lowerPush U.upperPush Y := by
  obtain ⟨U⟩ := exists_degenerateStrongUnequalRow R hE hYW hNull Y hYA hY ξ hξ hStart
  obtain ⟨ρ,Lb,_,_,hρ,hLip,hNoise⟩ := hYW.pinnedCompatibility
  let RU := R
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion RU.isOpen RU.ordConnected zero_lt_one
  have hLower : ∀ᵐ ω ∂P, ∀ t, StrictMono (Y t ω) ∧ ∀ i, Y t ω i ∈ Ioi (0 : ℝ) :=
    hY.mono fun _ h t => ⟨(h.2 t).2,(h.2 t).1⟩
  have hσ : ContinuousOn (fun z : ℝ => Real.sqrt (2*a z)) (Ioi 0) :=
    (continuousOn_const.mul RU.diffusion.continuousOn).sqrt
  have reads (V : Section4StrongRow P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z))
      b
      (Ioi 0) (InterlacingWallIndices.unequal (n+1)) ξ Y) :
      HasOriginalReflectedRowReadouts P ξ B V.path V.lowerPush V.upperPush Y :=
    V.original_readouts E hξ hYA (hY.mono fun _ h => h.1) hLower Lb 2 hLip hσ hρ
      (fun x hx y hy _ => hNoise x hx y hy)
  obtain ⟨V,hV0,_,_,hRaw⟩ := U.exists_raw_causal_version_at_initial hξ.measurable hYA (reads U)
  have hYm (t : Time) : Measurable (Y t) := ((hYA t).mono (ℱ.le t)).measurable
  have hAutV : HasAutonomousLowerLaw P Y (V.path 0) (degenerateArrayDualSemigroup R hE n) :=
    hAut.congr_retained_label hYm (.of_forall fun _ _ => rfl) V.initial.symm
  have hFreshV : IndepFun (fun ω => ((fun t => Y t ω),V.path 0 ω)) (fun ω t i => B i t ω) P :=
    hFresh.congr (V.initial.symm.mono fun _ h => Prod.ext rfl h) EventuallyEq.rfl
  have hPair : (fun ω => (Y 0 ω,V.path 0 ω)) =ᵐ[P] fun ω => (Y 0 ω,ξ ω) :=
    V.initial.mono fun _ h => Prod.ext rfl h
  have hInitV : P.map (fun ω => (Y 0 ω,V.path 0 ω))=twoLevelLaw M (degenerateArrayGrowLink a b n) :=
    (Measure.map_congr hPair).trans hInitialGibbs
  have hRef := V.isReflectedAbove hYA hDriverInd hFreshV hRaw V.weakPositive_unequal
  let H := (degenerateUnequalArrayPairLaw_of_reflected R hE hYW hYWD M hM
    P Y V.path (reflectedRowDriver B) V.lowerPush V.upperPush hY hAutV hInitV hRef).some
  have hNative := H.native_projection hYm (fun t => ((V.adapted t).mono (ℱ.le t)).measurable)
  exact ⟨V,hV0,hNative.1,hNative.2.1,hRaw,reads V⟩

end MatrixBMDrift
