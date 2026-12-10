module

public import MatrixBMDrift.Section4StrongBesqArrayFactors

/-! A complete constructive adjacent BESQ step. The hypotheses describe
only initial Gibbs data, the completed lower row, and the fresh drivers.
Raw causal measurability of the new original row and both pushes is proved. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace MatrixBMDrift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration Time mΩ} {n : ℕ}

/-- Construct the equal/dual row, its actual projected law and posterior,
its all-time strict positivity, and its raw causal position/push version.
No condition on an already constructed upper process occurs in the input. -/
theorem exists_strongWideBesqEqualStep
    {ν θ : ℝ} (hν : 0 ≤ ν) (rate : Row (n+1)) (hrate : orderedParametersBelow rate θ)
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
    (D : DiffusionFamily) (ha : D.a=fun z => 2*z) (hb : D.b=fun _ => 2*(ν+1))
    (hp : D.p=besqDensity ν) (hψ : D.eigenfunction=besselPhi ν)
    (M : Measure (Row (n+1))) [IsProbabilityMeasure M]
    (hM : M (positiveChamber (n+1))ᶜ=0)
    (hDriverInd : iIndepFun (fun i ω t => B i t ω) P)
    (hFresh : IndepFun (fun ω => ((fun t => Y t ω),ξ ω)) (fun ω t i => B i t ω) P)
    (L : MarkovSemigroup (Row (n+1))) (hAut : HasAutonomousLowerLaw P Y ξ L)
    (hDensity : HasInteriorDensity L (generalConditionedDensity D.eigenfunction D.p rate))
    (hInitialGibbs : P.map (fun ω => (Y 0 ω,ξ ω))=twoLevelLaw M (equalLevelLink D rate θ)) :
    ∃ U : Section4StrongRow P B hB ℱ hBa hind (fun z => Real.sqrt (2*(2*z)))
      (wideBesqDualDrift ν θ) (Ioi 0) (InterlacingWallIndices.equal (n+1)) ξ Y,
      U.path 0=ξ ∧
      HasTwoLevelProjection P Y U.path M (equalLevelLink D rate θ)
        (dualConditionedDensity D (wideBesqKilledDualDensity hν hrate.1) rate θ) ∧
      HasTwoLevelHistoryLaw P Y U.path (equalLevelLink D rate θ) ∧
      (∀ t,
        let F := naturalPast Y t ⊔ naturalPast (reflectedRowDriver B) t ⊔
          MeasurableSpace.comap (U.path 0) inferInstance
        Measurable[F] (U.path t) ∧ Measurable[F] (U.lowerPush t) ∧ Measurable[F] (U.upperPush t)) ∧
      HasOriginalReflectedRowReadouts P ξ B U.path U.lowerPush U.upperPush Y := by
  obtain ⟨U⟩ := exists_strongWideBesqEqualRow hν hrate.1 hNull Y hYA hY ξ hξ hStart
  obtain ⟨ρ,Lb,_,_,hρ,hLip,hNoise⟩ := (yamadaWatanabe_wideBessel hν hrate.1).2.pinnedCompatibility
  let R := wideBesqDual_regularOn hν hrate.1
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected zero_lt_one
  have hLower : ∀ᵐ ω ∂P, ∀ t, StrictMono (Y t ω) ∧ ∀ i, Y t ω i ∈ Ioi (0 : ℝ) :=
    hY.mono fun _ h t => ⟨(h.2 t).2,(h.2 t).1⟩
  have hσ : ContinuousOn (fun z : ℝ => Real.sqrt (2*(2*z))) (Ioi 0) := by fun_prop
  have reads (V : Section4StrongRow P B hB ℱ hBa hind (fun z => Real.sqrt (2*(2*z)))
      (wideBesqDualDrift ν θ) (Ioi 0) (InterlacingWallIndices.equal (n+1)) ξ Y) :
      HasOriginalReflectedRowReadouts P ξ B V.path V.lowerPush V.upperPush Y :=
    V.original_readouts E hξ hYA (hY.mono fun _ h => h.1) hLower Lb 2 hLip hσ hρ
      (fun x hx y hy _ => hNoise x hx y hy)
  obtain ⟨V,hV0,_,_,hRaw⟩ := U.exists_raw_causal_version_at_initial hξ.measurable hYA (reads U)
  have hYm (t : Time) : Measurable (Y t) := ((hYA t).mono (ℱ.le t)).measurable
  have hAutV : HasAutonomousLowerLaw P Y (V.path 0) L :=
    hAut.congr_retained_label hYm (.of_forall fun _ _ => rfl) V.initial.symm
  have hFreshV : IndepFun (fun ω => ((fun t => Y t ω),V.path 0 ω)) (fun ω t i => B i t ω) P :=
    hFresh.congr (V.initial.symm.mono fun _ h => Prod.ext rfl h) EventuallyEq.rfl
  have hPair : (fun ω => (Y 0 ω,V.path 0 ω)) =ᵐ[P] fun ω => (Y 0 ω,ξ ω) :=
    V.initial.mono fun _ h => Prod.ext rfl h
  have hInitV : P.map (fun ω => (Y 0 ω,V.path 0 ω))=twoLevelLaw M (equalLevelLink D rate θ) :=
    (Measure.map_congr hPair).trans hInitialGibbs
  obtain ⟨hProjection,hHistory⟩ := V.equal_besq_projection_and_history hν rate hrate D ha hb hp hψ
    M hM hYA hY hDriverInd hFreshV hRaw L hAutV hDensity hInitV
  exact ⟨V,hV0,hProjection,hHistory,hRaw,reads V⟩

/-- The corresponding unequal/primal step. All-time upper strictness is
again supplied by the proved actual pair law, after weak construction. -/
theorem exists_strongWideBesqUnequalStep
    {ν θ : ℝ} (hν : 0 ≤ ν) (rate : Row (n+1)) (hrate : orderedParametersBelow rate θ)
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
    (D : DiffusionFamily) (ha : D.a=fun z => 2*z) (hb : D.b=fun _ => 2*(ν+1))
    (hp : D.p=besqDensity ν) (hψ : D.eigenfunction=besselPhi ν)
    (M : Measure (Row (n+2))) [IsProbabilityMeasure M]
    (hM : M (positiveChamber (n+2))ᶜ=0)
    (hDriverInd : iIndepFun (fun i ω t => B i t ω) P)
    (hFresh : IndepFun (fun ω => ((fun t => Y t ω),ξ ω)) (fun ω t i => B i t ω) P)
    (L : MarkovSemigroup (Row (n+1))) (hAut : HasAutonomousLowerLaw P Y ξ L)
    (hDensity : HasInteriorDensity L
      (dualConditionedDensity D (wideBesqKilledDualDensity hν hrate.1) rate θ))
    (hInitialGibbs : P.map (fun ω => (Y 0 ω,ξ ω))=twoLevelLaw M (unequalLevelLink D rate θ)) :
    ∃ U : Section4StrongRow P B hB ℱ hBa hind (fun z => Real.sqrt (2*(2*z)))
      (wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν θ))
      (Ioi 0) (InterlacingWallIndices.unequal (n+1)) ξ Y,
      U.path 0=ξ ∧
      HasTwoLevelProjection P Y U.path M (unequalLevelLink D rate θ)
        (generalConditionedDensity D.eigenfunction D.p (appendParameter rate θ)) ∧
      HasTwoLevelHistoryLaw P Y U.path (unequalLevelLink D rate θ) ∧
      (∀ t,
        let F := naturalPast Y t ⊔ naturalPast (reflectedRowDriver B) t ⊔
          MeasurableSpace.comap (U.path 0) inferInstance
        Measurable[F] (U.path t) ∧ Measurable[F] (U.lowerPush t) ∧ Measurable[F] (U.upperPush t)) ∧
      HasOriginalReflectedRowReadouts P ξ B U.path U.lowerPush U.upperPush Y := by
  obtain ⟨U⟩ := exists_strongWideBesqUnequalRow hν hrate.1 hNull Y hYA hY ξ hξ hStart
  obtain ⟨ρ,Lb,_,_,hρ,hLip,hNoise⟩ := (yamadaWatanabe_wideBessel hν hrate.1).1.pinnedCompatibility
  let R := wideBesq_regularOn hν hrate.1
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected zero_lt_one
  have hLower : ∀ᵐ ω ∂P, ∀ t, StrictMono (Y t ω) ∧ ∀ i, Y t ω i ∈ Ioi (0 : ℝ) :=
    hY.mono fun _ h t => ⟨(h.2 t).2,(h.2 t).1⟩
  have hσ : ContinuousOn (fun z : ℝ => Real.sqrt (2*(2*z))) (Ioi 0) := by fun_prop
  have reads (V : Section4StrongRow P B hB ℱ hBa hind (fun z => Real.sqrt (2*(2*z)))
      (wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν θ))
      (Ioi 0) (InterlacingWallIndices.unequal (n+1)) ξ Y) :
      HasOriginalReflectedRowReadouts P ξ B V.path V.lowerPush V.upperPush Y :=
    V.original_readouts E hξ hYA (hY.mono fun _ h => h.1) hLower Lb 2 hLip hσ hρ
      (fun x hx y hy _ => hNoise x hx y hy)
  obtain ⟨V,hV0,_,_,hRaw⟩ := U.exists_raw_causal_version_at_initial hξ.measurable hYA (reads U)
  have hYm (t : Time) : Measurable (Y t) := ((hYA t).mono (ℱ.le t)).measurable
  have hAutV : HasAutonomousLowerLaw P Y (V.path 0) L :=
    hAut.congr_retained_label hYm (.of_forall fun _ _ => rfl) V.initial.symm
  have hFreshV : IndepFun (fun ω => ((fun t => Y t ω),V.path 0 ω)) (fun ω t i => B i t ω) P :=
    hFresh.congr (V.initial.symm.mono fun _ h => Prod.ext rfl h) EventuallyEq.rfl
  have hPair : (fun ω => (Y 0 ω,V.path 0 ω)) =ᵐ[P] fun ω => (Y 0 ω,ξ ω) :=
    V.initial.mono fun _ h => Prod.ext rfl h
  have hInitV : P.map (fun ω => (Y 0 ω,V.path 0 ω))=twoLevelLaw M (unequalLevelLink D rate θ) :=
    (Measure.map_congr hPair).trans hInitialGibbs
  obtain ⟨hProjection,hHistory⟩ := V.unequal_besq_projection_and_history hν rate hrate D ha hb hp hψ
    M hM hYA hY hDriverInd hFreshV hRaw L hAutV hDensity hInitV
  exact ⟨V,hV0,hProjection,hHistory,hRaw,reads V⟩

end MatrixBMDrift
