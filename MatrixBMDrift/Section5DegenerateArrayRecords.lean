module

public import MatrixBMDrift.Section5DegenerateArrayCanonical
public import MatrixBMDrift.Section5DegenerateArrayInputs
public import MatrixBMDrift.Section4InitialReadout
public import MatrixBMDrift.Section4CanonicalInput

/-! Native physical two-level equations supply the pair laws used in the
alternating induction. No spectral nondegeneracy condition is used. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw ContinuousPathHorizon
namespace MatrixBMDrift

/-- The original native row equation gives its actual linked pair law. -/
theorem degenerateEqualArrayPairLaw_of_record
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    (M : Measure (Row (n+1))) [IsProbabilityMeasure M]
    (hM : M (positiveChamber (n+1))ᶜ = 0)
    (P : Measure Ω) (X : Time → Ω → Row (n+1))
    (Y W Kplus Kminus : Time → Ω → Row (n+1))
    (hX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) ∧ ∀ t, X t ω ∈ positiveChamber (n+1))
    (hAut : HasAutonomousLowerLaw P X (Y 0) (degenerateArrayPrimalSemigroup R hE n))
    (hInit : P.map (fun ω => (X 0 ω,Y 0 ω)) = twoLevelLaw M (degenerateArraySameLink a b n))
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (hInd : iIndepFun (fun i ω t => W t ω i) P)
    (hFresh : IndepFun (fun ω => ((fun t => X t ω),Y 0 ω)) (fun ω t => W t ω) P)
    (hBounds : ∀ᵐ ω ∂P, ∀ t,
      (∀ i j, (InterlacingWallIndices.equal (n+1)).lower i = some j → X t ω j ≤ Y t ω i) ∧
      (∀ i j, (InterlacingWallIndices.equal (n+1)).upper i = some j → Y t ω i ≤ X t ω j))
    (V : Ω → DegenerateEqualBundle n) (hV : Measurable V)
    (hRead : ∀ᵐ ω ∂P, ∀ t, V ω t = ((Y t ω,X t ω),Kplus t ω,Kminus t ω,W t ω))
    (hSDER : @HasCanonicalReflectedSDER (Fin (n+1)) (Fin (n+1)) _ _ _ (P.map V)
      ((Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr hAut.1)
      a (fun z => deriv a z-b z) (Ioi 0) (InterlacingWallIndices.equal (n+1))) :
    Nonempty (DegenerateEqualArrayPairLaw R hE P n X Y) := by
  let : IsProbabilityMeasure P := hAut.1
  let L := degenerateArrayPrimalSemigroup R hE n
  let w := InterlacingWallIndices.equal (n+1)
  let a₀ (i : Fin (n+1)) : ℝ := 2 * (i.val : ℝ) + 2
  let b₀ (i : Fin (n+1)) : ℝ := 2 * (i.val : ℝ) + 1
  have hOrdA : StrictMono a₀ := by
    intro i j hij
    have hj : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
    dsimp [a₀]
    linarith
  have hOrdB : StrictMono b₀ := by
    intro i j hij
    have hj : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
    dsimp [b₀]
    linarith
  have hPosA (i : Fin (n+1)) : a₀ i ∈ Ioi (0 : ℝ) := by change 0 < a₀ i; positivity
  have hPosB (i : Fin (n+1)) : b₀ i ∈ Ioi (0 : ℝ) := by change 0 < b₀ i; positivity
  let x₀ := degenerateArraySeed (n+1)
  let y₀ : interiorStrictChamber (Ioi 0) (n+1) := ⟨b₀, hOrdB, hPosB⟩
  have hInter : InterlacingDiffusions.equalInterlaces a₀ b₀ := by
    constructor
    · intro i
      dsimp [a₀, b₀]
      linarith
    · intro i j hij
      have hj : (i.val : ℝ) + 1 = (j.val : ℝ) := by exact_mod_cast hij
      dsimp [a₀, b₀]
      linarith
  let z₀ : DegenerateEqualPair n := ⟨(a₀, b₀), hInter, hOrdB, hPosA, hPosB⟩
  let Λ := degenerateEqualLink a b n
  letI := degenerateEqualLink_markov R hE n
  have hFibre (x : interiorStrictChamber (Ioi 0) (n+1)) : ∀ᵐ z ∂Λ x, z.val.1 = x.val :=
    ae_normalizedPhysicalWeightedFibreKernel_upper isOpen_Ioi (isClosed_equalInterlacing (n+1))
      (measurable_degenerateSpeed R) (fun _ => ENNReal.ofReal_ne_top)
      ((measurable_degeneratePrimalWeight a b n).comp measurable_liveYProjection) x
  have hPair (x : interiorStrictChamber (Ioi 0) (n+1)) :
      (Λ x).map (fun z => (z.val.2,z.val.1)) =
        (degenerateArraySameLink a b n x.val).map (fun y => (y,x.val)) := by
    rw [degenerateArraySameLink_coe]
    rw [Measure.map_map (show Measurable (fun y : Row (n+1) => (y,x.val)) from
      measurable_id.prodMk measurable_const)
      (show Measurable (fun z : DegenerateEqualPair n => (liveYProjection z).val) from
        measurable_subtype_coe.comp measurable_liveYProjection)]
    exact Measure.map_congr ((hFibre x).mono fun z hz => by
      change (z.val.2,z.val.1) = (z.val.2,x.val)
      rw [hz])
  obtain ⟨hTopInitial,hLinkRaw⟩ := section4_initial_condDistrib_of_live_pair P M hM
    (X 0) (Y 0) (hXm 0) (hYm 0) (degenerateArraySameLink a b n) hInit x₀ y₀ Λ hPair hFibre
  let Q := P.map V
  let : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  let E := ReflectedPathValues (Fin (n+1)) (Fin (n+1))
  let Z (t : Time) (ω : Ω) : E := ((Y t ω, X t ω), Kplus t ω, Kminus t ω, W t ω)
  let F (j : ℕ) := restrict j ∘ V
  have hF (j : ℕ) : ∀ᵐ ω ∂P, ∀ t : Iic (j : Time), F j ω t = Z t.val ω :=
    hRead.mono fun _ h t => h t.val
  have hLaw (j : ℕ) : IdentDistrib (F j) (restrict j) P Q := by
    have hm := measurable_restrict (E := E) j
    exact ⟨(hm.comp hV).aemeasurable, hm.aemeasurable, (Measure.map_map hm hV).symm⟩
  let A := interiorStrictChamber (Ioi (0 : ℝ)) (n+1)
  let B := A
  have hA : IsOpen A := isOpen_interiorStrictChamber isOpen_Ioi (n+1)
  have hB : IsOpen B := isOpen_interiorStrictChamber isOpen_Ioi (n+1)
  have hrA : Measurable (observationIn x₀ id : Row (n+1) → A) :=
    measurable_observationIn hA.measurableSet x₀ measurable_id
  have hrB : Measurable (observationIn y₀ id : Row (n+1) → B) :=
    measurable_observationIn hB.measurableSet y₀ measurable_id
  have hStart : ∀ᵐ f ∂Q, (f 0).1.1 ∈ A := by
    apply (ae_map_iff hV.aemeasurable
      (hA.measurableSet.preimage ((measurable_fst.comp measurable_fst).comp
        (ContinuousMap.measurable_eval 0)))).mpr
    have hTop : ∀ᵐ ω ∂P, Y 0 ω ∈ A := by
      apply ae_of_ae_map (hYm 0).aemeasurable
      rw [hTopInitial]
      change ∀ᵐ y ∂M, y ∈ interiorStrictChamber (Ioi 0) (n+1)
      rw [← positiveChamber_eq_interiorStrictChamber, ae_iff]
      exact hM
    filter_upwards [hRead, hTop] with ω h ht
    change (V ω 0).1.1 ∈ A
    rw [h 0]
    exact ht
  have hLower : ∀ᵐ f ∂Q, ∀ t, (f t).1.2 ∈ B := by
    apply ae_all_time_mem_of_windows (fun _ : ℕ => P) Z F hF hLaw
      (A := canonicalReflectedLowerRow ⁻¹' B)
    · intro j
      have : CompactSpace (Iic (j : Time)) := by
        rw [← isCompact_iff_compactSpace]
        simpa only [Icc_bot] using (isCompact_Icc : IsCompact (Icc (⊥ : Time) (j : Time)))
      exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ
        (hB.preimage canonicalReflectedLowerRow.continuous)).measurableSet
    · intro j
      filter_upwards [hX] with ω h t _
      change X t ω ∈ interiorStrictChamber (Ioi 0) (n+1)
      rw [← positiveChamber_eq_interiorStrictChamber]
      exact h.2 t
  have hInc : ∀ᵐ f ∂Q, ∀ t,
      (∀ i k, w.lower i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
      (∀ i k, w.upper i = some k → (f t).1.1 i ≤ (f t).1.2 k) := by
    apply ae_moving_wall_bounds_of_windows (fun _ : ℕ => P) Z F hF hLaw w canonicalReflectedPair
    intro j
    filter_upwards [hBounds] with ω h t _
    exact h t
  obtain ⟨hQFresh, hQInd⟩ := canonical_reflected_inputs_independent hV hRead (observationIn x₀ id)
    hrA hInd hFresh
  let label (f : C(Time,E)) : A := observationIn x₀ Prod.fst (f 0).1
  let obs (t : Time) (f : C(Time,E)) : B := observationIn y₀ id (f t).1.2
  have hLabel : Measurable label := hrA.comp ((measurable_fst.comp measurable_fst).comp
    (ContinuousMap.measurable_eval 0))
  have hObs (t : Time) : Measurable (obs t) :=
    hrB.comp ((measurable_snd.comp measurable_fst).comp (ContinuousMap.measurable_eval t))
  have hLabelEq : (observationIn x₀ id ∘ Y 0) =ᵐ[P] label ∘ V := by
    filter_upwards [hRead] with ω h
    change _ = observationIn x₀ id (V ω 0).1.1
    rw [h 0]
    rfl
  have hObsEq : ∀ᵐ ω ∂P, ∀ t, observationIn y₀ id (X t ω) = obs t (V ω) := by
    filter_upwards [hRead] with ω h t
    change _ = observationIn y₀ id (V ω t).1.2
    rw [h t]
  let S := degeneratePrimalSemigroup R hE n
  let d := degenerateArrayPrimalDensity R n
  have hL : HasInteriorDensity L d := degenerateArrayPrimalSemigroup_hasInteriorDensity R hE n
  have hS (x : B) (t : Time) (ht : 0 < t) :
      HasDensityOn ((S.kernel t x).map Subtype.val) volume (positiveChamber (n+1)) (d t x.val) :=
    degeneratePrimalSemigroup_hasDensityOn R hE n ht x
  have hAutTyped := HasMarkovLawIn.map_observation_retaining_label (Y 0) hAut
    (observationIn y₀ id) hrB S (fun x => x ∈ positiveChamber (n+1))
    (fun t => hX.mono fun _ h => h.2 t) (chamberKernel_readout_of_common_density L S d hL hS y₀)
  have hAutTyped' : HasMarkovLawIn P (fun t ω => observationIn y₀ id (X t ω))
      (S)
      (fun s => naturalPast (fun t ω => observationIn y₀ id (X t ω)) s ⊔
        MeasurableSpace.comap (observationIn x₀ id ∘ Y 0) inferInstance) :=
    hAutTyped.mono fun _ => sup_le_sup_left
      (MeasurableSpace.comap_le_comap_of_eq_comp (observationIn x₀ id) hrA rfl) _
  have hQAut := hAutTyped'.map_observation_retaining_label_ae V hV obs hObs label hLabel
    hObsEq hLabelEq
  have hQLink : HasCondDistrib (obs 0) label
      ((degenerateEqualLink a b n).map liveYProjection) Q := by
    apply hasCondDistrib_of_map_readout V hV _ _ (hObs 0) hLabel
    refine ⟨((hLabel.comp hV).prodMk ((hObs 0).comp hV)).aemeasurable, ?_⟩
    have hpair : (fun ω => ((observationIn x₀ id ∘ Y 0) ω, (observationIn y₀ id ∘ X 0) ω))
        =ᵐ[P] fun ω => ((label ∘ V) ω, (obs 0 ∘ V) ω) := by
      filter_upwards [hLabelEq, hObsEq] with ω hu hl
      exact Prod.ext hu (hl 0)
    rw [← Measure.map_congr hpair, ← Measure.map_congr hLabelEq]
    exact hLinkRaw.map_eq
  exact degenerateEqualArrayPairLaw_of_canonical R hE hYW hYWD P V hV Q rfl
    hSDER y₀ z₀ hStart hLower hInc hQFresh hQInd hQAut hQLink X Y
    (hRead.mono fun ω h t => congrArg Prod.fst (h t))

/-- The original native row equation gives its actual linked pair law. -/
theorem degenerateUnequalArrayPairLaw_of_record
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    (M : Measure (Row (n+2))) [IsProbabilityMeasure M]
    (hM : M (positiveChamber (n+2))ᶜ = 0)
    (P : Measure Ω) (X : Time → Ω → Row (n+1))
    (Y W Kplus Kminus : Time → Ω → Row (n+2))
    (hX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) ∧ ∀ t, X t ω ∈ positiveChamber (n+1))
    (hAut : HasAutonomousLowerLaw P X (Y 0) (degenerateArrayDualSemigroup R hE n))
    (hInit : P.map (fun ω => (X 0 ω,Y 0 ω)) = twoLevelLaw M (degenerateArrayGrowLink a b n))
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (hInd : iIndepFun (fun i ω t => W t ω i) P)
    (hFresh : IndepFun (fun ω => ((fun t => X t ω),Y 0 ω)) (fun ω t => W t ω) P)
    (hBounds : ∀ᵐ ω ∂P, ∀ t,
      (∀ i j, (InterlacingWallIndices.unequal (n+1)).lower i = some j → X t ω j ≤ Y t ω i) ∧
      (∀ i j, (InterlacingWallIndices.unequal (n+1)).upper i = some j → Y t ω i ≤ X t ω j))
    (V : Ω → DegenerateUnequalBundle n) (hV : Measurable V)
    (hRead : ∀ᵐ ω ∂P, ∀ t, V ω t = ((Y t ω,X t ω),Kplus t ω,Kminus t ω,W t ω))
    (hSDER : @HasCanonicalReflectedSDER (Fin (n+2)) (Fin (n+1)) _ _ _ (P.map V)
      ((Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr hAut.1)
      a b (Ioi 0) (InterlacingWallIndices.unequal (n+1))) :
    Nonempty (DegenerateUnequalArrayPairLaw R hE P n X Y) := by
  let : IsProbabilityMeasure P := hAut.1
  let L := degenerateArrayDualSemigroup R hE n
  let w := InterlacingWallIndices.unequal (n+1)
  let a₀ (i : Fin (n+2)) : ℝ := 2 * (i.val : ℝ) + 1
  let b₀ (i : Fin (n+1)) : ℝ := 2 * (i.val : ℝ) + 2
  have hOrdA : StrictMono a₀ := by
    intro i j hij
    have hj : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
    dsimp [a₀]
    linarith
  have hOrdB : StrictMono b₀ := by
    intro i j hij
    have hj : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
    dsimp [b₀]
    linarith
  have hPosA (i : Fin (n+2)) : a₀ i ∈ Ioi (0 : ℝ) := by change 0 < a₀ i; positivity
  have hPosB (i : Fin (n+1)) : b₀ i ∈ Ioi (0 : ℝ) := by change 0 < b₀ i; positivity
  let x₀ := degenerateArraySeed (n+2)
  let y₀ : interiorStrictChamber (Ioi 0) (n+1) := ⟨b₀, hOrdB, hPosB⟩
  have hInter : InterlacingDiffusions.unequalInterlaces a₀ b₀ := by
    intro i
    change a₀ i.castSucc ≤ b₀ i ∧ b₀ i ≤ a₀ i.succ
    simp only [a₀, b₀, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith
  let z₀ : DegenerateUnequalPair n := ⟨(a₀, b₀), hInter, hOrdB, hPosA, hPosB⟩
  let Λ := degenerateUnequalLink a b n
  letI := degenerateUnequalLink_markov R hE n
  have hFibre (x : interiorStrictChamber (Ioi 0) (n+2)) : ∀ᵐ z ∂Λ x, z.val.1 = x.val :=
    ae_normalizedPhysicalWeightedFibreKernel_upper isOpen_Ioi (isClosed_unequalInterlacing (n+1))
      (measurable_degenerateScale R) (fun _ => ENNReal.ofReal_ne_top)
      ((measurable_degenerateDualWeight a b n).comp measurable_liveYProjection) x
  have hPair (x : interiorStrictChamber (Ioi 0) (n+2)) :
      (Λ x).map (fun z => (z.val.2,z.val.1)) =
        (degenerateArrayGrowLink a b n x.val).map (fun y => (y,x.val)) := by
    rw [degenerateArrayGrowLink_coe]
    rw [Measure.map_map (show Measurable (fun y : Row (n+1) => (y,x.val)) from
      measurable_id.prodMk measurable_const)
      (show Measurable (fun z : DegenerateUnequalPair n => (liveYProjection z).val) from
        measurable_subtype_coe.comp measurable_liveYProjection)]
    exact Measure.map_congr ((hFibre x).mono fun z hz => by
      change (z.val.2,z.val.1) = (z.val.2,x.val)
      rw [hz])
  obtain ⟨hTopInitial,hLinkRaw⟩ := section4_initial_condDistrib_of_live_pair P M hM
    (X 0) (Y 0) (hXm 0) (hYm 0) (degenerateArrayGrowLink a b n) hInit x₀ y₀ Λ hPair hFibre
  let Q := P.map V
  let : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  let E := ReflectedPathValues (Fin (n+2)) (Fin (n+1))
  let Z (t : Time) (ω : Ω) : E := ((Y t ω, X t ω), Kplus t ω, Kminus t ω, W t ω)
  let F (j : ℕ) := restrict j ∘ V
  have hF (j : ℕ) : ∀ᵐ ω ∂P, ∀ t : Iic (j : Time), F j ω t = Z t.val ω :=
    hRead.mono fun _ h t => h t.val
  have hLaw (j : ℕ) : IdentDistrib (F j) (restrict j) P Q := by
    have hm := measurable_restrict (E := E) j
    exact ⟨(hm.comp hV).aemeasurable, hm.aemeasurable, (Measure.map_map hm hV).symm⟩
  let A := interiorStrictChamber (Ioi (0 : ℝ)) (n+2)
  let B := interiorStrictChamber (Ioi (0 : ℝ)) (n+1)
  have hA : IsOpen A := isOpen_interiorStrictChamber isOpen_Ioi (n+2)
  have hB : IsOpen B := isOpen_interiorStrictChamber isOpen_Ioi (n+1)
  have hrA : Measurable (observationIn x₀ id : Row (n+2) → A) :=
    measurable_observationIn hA.measurableSet x₀ measurable_id
  have hrB : Measurable (observationIn y₀ id : Row (n+1) → B) :=
    measurable_observationIn hB.measurableSet y₀ measurable_id
  have hStart : ∀ᵐ f ∂Q, (f 0).1.1 ∈ A := by
    apply (ae_map_iff hV.aemeasurable
      (hA.measurableSet.preimage ((measurable_fst.comp measurable_fst).comp
        (ContinuousMap.measurable_eval 0)))).mpr
    have hTop : ∀ᵐ ω ∂P, Y 0 ω ∈ A := by
      apply ae_of_ae_map (hYm 0).aemeasurable
      rw [hTopInitial]
      change ∀ᵐ y ∂M, y ∈ interiorStrictChamber (Ioi 0) (n+2)
      rw [← positiveChamber_eq_interiorStrictChamber, ae_iff]
      exact hM
    filter_upwards [hRead, hTop] with ω h ht
    change (V ω 0).1.1 ∈ A
    rw [h 0]
    exact ht
  have hLower : ∀ᵐ f ∂Q, ∀ t, (f t).1.2 ∈ B := by
    apply ae_all_time_mem_of_windows (fun _ : ℕ => P) Z F hF hLaw
      (A := canonicalReflectedLowerRow ⁻¹' B)
    · intro j
      have : CompactSpace (Iic (j : Time)) := by
        rw [← isCompact_iff_compactSpace]
        simpa only [Icc_bot] using (isCompact_Icc : IsCompact (Icc (⊥ : Time) (j : Time)))
      exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ
        (hB.preimage canonicalReflectedLowerRow.continuous)).measurableSet
    · intro j
      filter_upwards [hX] with ω h t _
      change X t ω ∈ interiorStrictChamber (Ioi 0) (n+1)
      rw [← positiveChamber_eq_interiorStrictChamber]
      exact h.2 t
  have hInc : ∀ᵐ f ∂Q, ∀ t,
      (∀ i k, w.lower i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
      (∀ i k, w.upper i = some k → (f t).1.1 i ≤ (f t).1.2 k) := by
    apply ae_moving_wall_bounds_of_windows (fun _ : ℕ => P) Z F hF hLaw w canonicalReflectedPair
    intro j
    filter_upwards [hBounds] with ω h t _
    exact h t
  obtain ⟨hQFresh, hQInd⟩ := canonical_reflected_inputs_independent hV hRead (observationIn x₀ id)
    hrA hInd hFresh
  let label := degenerateUnequalUpperLabel x₀
  let obs (t : Time) (f : C(Time,E)) : B := observationIn y₀ id (f t).1.2
  have hLabel : Measurable label := hrA.comp ((measurable_fst.comp measurable_fst).comp
    (ContinuousMap.measurable_eval 0))
  have hObs (t : Time) : Measurable (obs t) :=
    hrB.comp ((measurable_snd.comp measurable_fst).comp (ContinuousMap.measurable_eval t))
  have hLabelEq : (observationIn x₀ id ∘ Y 0) =ᵐ[P] label ∘ V := by
    filter_upwards [hRead] with ω h
    change _ = observationIn x₀ id (V ω 0).1.1
    rw [h 0]
    rfl
  have hObsEq : ∀ᵐ ω ∂P, ∀ t, observationIn y₀ id (X t ω) = obs t (V ω) := by
    filter_upwards [hRead] with ω h t
    change _ = observationIn y₀ id (V ω t).1.2
    rw [h t]
  let S := degenerateDualSemigroup R hE n
  let d := degenerateArrayDualDensity R n
  have hL : HasInteriorDensity L d := degenerateArrayDualSemigroup_hasInteriorDensity R hE n
  have hS (x : B) (t : Time) (ht : 0 < t) :
      HasDensityOn ((S.kernel t x).map Subtype.val) volume (positiveChamber (n+1)) (d t x.val) :=
    degenerateDualSemigroup_hasDensityOn R hE n ht x
  have hAutTyped := HasMarkovLawIn.map_observation_retaining_label (Y 0) hAut
    (observationIn y₀ id) hrB S (fun x => x ∈ positiveChamber (n+1))
    (fun t => hX.mono fun _ h => h.2 t) (chamberKernel_readout_of_common_density L S d hL hS y₀)
  have hAutTyped' : HasMarkovLawIn P (fun t ω => observationIn y₀ id (X t ω))
      S
      (fun s => naturalPast (fun t ω => observationIn y₀ id (X t ω)) s ⊔
        MeasurableSpace.comap (observationIn x₀ id ∘ Y 0) inferInstance) :=
    hAutTyped.mono fun _ => sup_le_sup_left
      (MeasurableSpace.comap_le_comap_of_eq_comp (observationIn x₀ id) hrA rfl) _
  have hQAut := hAutTyped'.map_observation_retaining_label_ae V hV obs hObs label hLabel
    hObsEq hLabelEq
  have hQLink : HasCondDistrib (obs 0) label
      ((degenerateUnequalLink a b n).map liveYProjection) Q := by
    apply hasCondDistrib_of_map_readout V hV _ _ (hObs 0) hLabel
    refine ⟨((hLabel.comp hV).prodMk ((hObs 0).comp hV)).aemeasurable, ?_⟩
    have hpair : (fun ω => ((observationIn x₀ id ∘ Y 0) ω, (observationIn y₀ id ∘ X 0) ω))
        =ᵐ[P] fun ω => ((label ∘ V) ω, (obs 0 ∘ V) ω) := by
      filter_upwards [hLabelEq, hObsEq] with ω hu hl
      exact Prod.ext hu (hl 0)
    rw [← Measure.map_congr hpair, ← Measure.map_congr hLabelEq]
    exact hLinkRaw.map_eq
  exact degenerateUnequalArrayPairLaw_of_canonical R hE hYW hYWD P V hV Q rfl
    hSDER y₀ z₀ hStart hLower hInc hQFresh hQInd hQAut hQLink X Y
    (hRead.mono fun ω h t => congrArg Prod.fst (h t))

end MatrixBMDrift
