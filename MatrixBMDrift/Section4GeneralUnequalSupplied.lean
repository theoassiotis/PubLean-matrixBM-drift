module

public import MatrixBMDrift.Section4GeneralUnequalInitial
public import MatrixBMDrift.Section4GeneralUnequalReference
public import MatrixBMDrift.Section4CanonicalInput

/-! The unequal-width reflected application of Proposition 4.12 for
the general scalar families, including arbitrary strict positive upper starting laws. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic ContinuousPathHorizon
open InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace MatrixBMDrift

private theorem unequal_wall_bounds_iff {n : ℕ} (x : Row (n+1)) (y : Row n) :
    ((∀ i k, (InterlacingWallIndices.unequal n).lower i = some k → y k ≤ x i) ∧
      ∀ i k, (InterlacingWallIndices.unequal n).upper i = some k → x i ≤ y k) ↔
      InterlacingDiffusions.unequalInterlaces x y := by
  constructor
  · intro h k
    exact ⟨h.2 k.castSucc k (InterlacingWallIndices.unequal_upper_castSucc k),
      h.1 k.succ k (InterlacingWallIndices.unequal_lower_succ k)⟩
  · intro h
    constructor
    · intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp
      · intro j hj
        rw [InterlacingWallIndices.unequal_lower_succ, Option.some.injEq] at hj
        exact hj ▸ (h k).2
    · intro i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simp
      · intro j hj
        rw [InterlacingWallIndices.unequal_upper_castSucc, Option.some.injEq] at hj
        exact hj ▸ (h k).1

/-- Identify the pair law on the original probability space from its checked canonical record. -/
theorem generalUnequal_projection_and_history_of_record
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {D : DiffusionFamily} {θ : ℝ} {rate : Row (n+1)}
    {dualP : Time → ℝ → ℝ → ℝ} (h : commonTwoLevelAssumptions D rate θ dualP)
    (M : Measure (Row (n+2))) [IsProbabilityMeasure M]
    (hM : M (positiveChamber (n+2))ᶜ = 0)
    (P : Measure Ω) (X : Time → Ω → Row (n+1))
    (Y W Kplus Kminus : Time → Ω → Row (n+2))
    (L : MarkovSemigroup (Row (n+1)))
    (hX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) ∧ ∀ t, X t ω ∈ positiveChamber (n+1))
    (hAut : HasAutonomousLowerLaw P X (Y 0) L)
    (hDensity : HasInteriorDensity L (dualConditionedDensity D
      dualP rate θ))
    (hInit : P.map (fun ω => (X 0 ω, Y 0 ω)) = twoLevelLaw M (unequalLevelLink D rate θ))
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (hInd : iIndepFun (fun i ω t => W t ω i) P)
    (hFresh : IndepFun (fun ω => ((fun t => X t ω), Y 0 ω)) (fun ω t => W t ω) P)
    (hBounds : ∀ᵐ ω ∂P, ∀ t,
      (∀ i j, (InterlacingWallIndices.unequal (n+1)).lower i = some j → X t ω j ≤ Y t ω i) ∧
      (∀ i j, (InterlacingWallIndices.unequal (n+1)).upper i = some j → Y t ω i ≤ X t ω j))
    (V : Ω → C(Time, ReflectedPathValues (Fin (n+2)) (Fin (n+1)))) (hV : Measurable V)
    (hRead : ∀ᵐ ω ∂P, ∀ t, V ω t = ((Y t ω, X t ω), Kplus t ω, Kminus t ω, W t ω))
    (hSDER : @HasCanonicalReflectedSDER (Fin (n+2)) (Fin (n+1)) _ _ _ (P.map V)
      ((Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr hAut.1)
      D.a (wideDrift D.a D.b (D.eigenfunction θ)) (Ioi 0) (InterlacingWallIndices.unequal (n+1))) :
    HasTwoLevelProjection P X Y M (unequalLevelLink D rate θ)
      (generalConditionedDensity D.eigenfunction D.p (appendParameter rate θ)) ∧
    HasTwoLevelHistoryLaw P X Y (unequalLevelLink D rate θ) := by
  let : IsProbabilityMeasure P := hAut.1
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
  let x₀ : interiorStrictChamber (Ioi 0) (n+2) := ⟨a₀, hOrdA, hPosA⟩
  let y₀ : interiorStrictChamber (Ioi 0) (n+1) := ⟨b₀, hOrdB, hPosB⟩
  have hInter : InterlacingDiffusions.unequalInterlaces a₀ b₀ := by
    intro i
    change a₀ i.castSucc ≤ b₀ i ∧ b₀ i ≤ a₀ i.succ
    simp only [a₀, b₀, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith
  let z₀ : GeneralUnequalLive (n+1) := ⟨(a₀, b₀), hInter, hOrdB, hPosA, hPosB⟩
  obtain ⟨hTopInitial, hLinkRaw⟩ := generalUnequal_initial_condDistrib h P M hM (X 0) (Y 0) (hXm 0) (hYm 0) hInit x₀ y₀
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
  let label := generalUnequalUpperLabel x₀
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
  have hAutTyped := h.unequal_autonomous_lower_readout X (Y 0) L hAut
    (fun t => hX.mono fun _ h => h.2 t) hDensity y₀
  have hAutTyped' : HasMarkovLawIn P (fun t ω => observationIn y₀ id (X t ω))
      h.unequalLowerSemigroup
      (fun s => naturalPast (fun t ω => observationIn y₀ id (X t ω)) s ⊔
        MeasurableSpace.comap (observationIn x₀ id ∘ Y 0) inferInstance) :=
    hAutTyped.mono fun _ => sup_le_sup_left
      (MeasurableSpace.comap_le_comap_of_eq_comp (observationIn x₀ id) hrA rfl) _
  have hQAut := hAutTyped'.map_observation_retaining_label_ae V hV obs hObs label hLabel
    hObsEq hLabelEq
  have hQLink : HasCondDistrib (obs 0) label
      ((generalUnequalLink D rate θ).map liveYProjection) Q := by
    apply hasCondDistrib_of_map_readout V hV _ _ (hObs 0) hLabel
    refine ⟨((hLabel.comp hV).prodMk ((hObs 0).comp hV)).aemeasurable, ?_⟩
    have hpair : (fun ω => ((observationIn x₀ id ∘ Y 0) ω, (observationIn y₀ id ∘ X 0) ω))
        =ᵐ[P] fun ω => ((label ∘ V) ω, (obs 0 ∘ V) ω) := by
      filter_upwards [hLabelEq, hObsEq] with ω hu hl
      exact Prod.ext hu (hl 0)
    rw [← Measure.map_congr hpair, ← Measure.map_congr hLabelEq]
    exact hLinkRaw.map_eq
  obtain ⟨hJoint, hStrict⟩ := generalUnequal_canonical_randomUpper_of_autonomous h
    Q hSDER x₀ y₀ z₀ hStart hLower hInc hQFresh hQInd hQAut hQLink
  let J := generalUnequalPairTransitionFamily h x₀
  let ν₀ := Q.map label
  let : IsProbabilityMeasure ν₀ :=
    (Measure.isProbabilityMeasure_map_iff hLabel.aemeasurable).mpr inferInstance
  let pair := generalUnequalPairObservation z₀
  have hLive : MeasurableSet (GeneralUnequalLive (n+1) : Set (Row (n+2) × Row (n+1))) :=
    interlacingLiveSet_measurableSet (isClosed_unequalInterlacing (n+1))
      isOpen_Ioi.isLocallyClosed isOpen_Ioi.isLocallyClosed
  have hPairM (t : Time) : Measurable (pair t) :=
    (measurable_observationIn hLive z₀ measurable_id).comp (measurable_fst.comp (ContinuousMap.measurable_eval t))
  let pairRaw (t : Time) := pair t ∘ V
  have hPairRawM (t : Time) : Measurable (pairRaw t) := (hPairM t).comp hV
  have hID : IdentDistrib (fun ω t => pairRaw t ω) (fun f t => pair t f) P Q :=
    ⟨(Measurable.of_eval hPairRawM).aemeasurable, (Measurable.of_eval hPairM).aemeasurable,
      (Measure.map_map (Measurable.of_eval hPairM) hV).symm⟩
  have hJointRaw := hasMarkovFiniteDimensionalLaws_of_identDistrib hPairRawM hPairM hID hJoint
  have hYStrict : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ positiveChamber (n+2) := by
    filter_upwards [hRead, ae_of_ae_map hV.aemeasurable hStrict] with ω he h t
    have hh := h t
    rw [he t] at hh
    exact (positiveChamber_eq_interiorStrictChamber (n+2)).symm ▸ hh
  have hPairRead (t : Time) : (fun ω => (pairRaw t ω).val) =ᵐ[P] fun ω => (Y t ω, X t ω) := by
    filter_upwards [hRead, hX, hYStrict, ae_of_ae_map hV.aemeasurable hInc] with ω he hX hY hW
    have hW' := hW t
    rw [he t] at hW'
    have hL : X t ω ∈ interiorStrictChamber (Ioi 0) (n+1) :=
      positiveChamber_eq_interiorStrictChamber (n+1) ▸ hX.2 t
    have hU : Y t ω ∈ interiorStrictChamber (Ioi 0) (n+2) :=
      positiveChamber_eq_interiorStrictChamber (n+2) ▸ hY t
    have hmem : (Y t ω, X t ω) ∈ interlacingLiveSet
        {z : Row (n+2) × Row (n+1) | InterlacingDiffusions.unequalInterlaces z.1 z.2} (Ioi 0) (Ioi 0) :=
      ⟨(unequal_wall_bounds_iff _ _).mp hW', hL.1, hU.2, hL.2⟩
    change (observationIn z₀ id (V ω t).1).val = _
    rw [he t]
    exact observationIn_coe_of_mem z₀ id _ hmem
  obtain ⟨hProjection, hHistory⟩ := generalUnequal_projection_and_history_of_pairLaw h
    P ν₀ x₀ J (fun s t _ => generalUnequalPairTransitionFamily_kernel h x₀ s t)
    pairRaw hPairRawM
    hJointRaw X Y hXm hYm hYStrict hPairRead
  rcases hProjection with ⟨S, hSD, hSM, hInitProj, hSupport, hGibbs⟩
  refine ⟨⟨S, hSD, hSM, hTopInitial, hSupport, ?_⟩, hHistory⟩
  rw [← hInitProj.symm.trans hTopInitial]
  exact hGibbs

/-- The supplied general projection with its full upper-history Gibbs law. -/
theorem generalUnequal_supplied_projection_and_history
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {D : DiffusionFamily} {θ : ℝ} {rate : Row (n+1)}
    {dualP : Time → ℝ → ℝ → ℝ} (h : commonTwoLevelAssumptions D rate θ dualP)
    (M : Measure (Row (n+2))) [IsProbabilityMeasure M]
    (hM : M (positiveChamber (n+2))ᶜ = 0)
    (P : Measure Ω) (X : Time → Ω → Row (n+1))
    (Y W Kplus Kminus : Time → Ω → Row (n+2))
    (L : MarkovSemigroup (Row (n+1)))
    (hX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) ∧ ∀ t, X t ω ∈ positiveChamber (n+1))
    (hAut : HasAutonomousLowerLaw P X (Y 0) L)
    (hDensity : HasInteriorDensity L (dualConditionedDensity D
      dualP rate θ))
    (hInit : P.map (fun ω => (X 0 ω, Y 0 ω)) = twoLevelLaw M (unequalLevelLink D rate θ))
    (hReflected : IsReflectedAbove P X Y W Kplus Kminus D.a (wideDrift D.a D.b (D.eigenfunction θ))
      (InterlacingWallIndices.unequal (n+1)).lower (InterlacingWallIndices.unequal (n+1)).upper) :
    HasTwoLevelProjection P X Y M (unequalLevelLink D rate θ)
      (generalConditionedDensity D.eigenfunction D.p (appendParameter rate θ)) ∧
    HasTwoLevelHistoryLaw P X Y (unequalLevelLink D rate θ) := by
  let : IsProbabilityMeasure P := hAut.1
  let w := InterlacingWallIndices.unequal (n+1)
  let b := wideDrift D.a D.b (D.eigenfunction θ)
  have hR : IsReflectedAbove P X Y W Kplus Kminus D.a b w.lower w.upper := by
    exact hReflected
  have hData := hR
  obtain ⟨hMeas, hY0, _, hInd, hFresh, hAdapt, hGeom, _⟩ := hData
  have hY (t : Time) : Measurable (Y t) :=
    (hAdapt t).1.mono (sup_le (sup_le (naturalPast_le X (fun u => (hMeas u).1) t)
      (naturalPast_le W (fun u => (hMeas u).2) t)) hY0.comap_le) le_rfl
  have hBounds : ∀ᵐ ω ∂P, ∀ t,
      (∀ i j, w.lower i = some j → X t ω j ≤ Y t ω i) ∧
      (∀ i j, w.upper i = some j → Y t ω i ≤ X t ω j) :=
    hGeom.mono fun _ h t =>
      ⟨fun i j hj => (h.2.2 i).1 j (Option.mem_def.mpr hj) t,
        fun i j hj => (h.2.2 i).2.1 j (Option.mem_def.mpr hj) t⟩
  obtain ⟨V, hV, hRead, hSDER⟩ := hR.exists_canonicalReflectedSDER w
    h.primal_regularOn (hX.mono fun _ h => h.1)
  exact generalUnequal_projection_and_history_of_record h M hM P X Y W Kplus Kminus L
    hX hAut hDensity hInit (fun t => (hMeas t).1) hY hInd hFresh hBounds V hV hRead hSDER


 
theorem proposition412_general_succ (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] :
    proposition412Statement (n+1) (Ω := Ω) := by
  intro D rate θ dualP h M P X Y W Kplus Kminus L hM hMs hX hAut hDensity hInit hReflected
  letI := hM
  have hl : (InterlacingWallIndices.unequal (n+1)).lower =
      (fun i => if h : 0 < i.val then some ⟨i.val - 1, by omega⟩ else none) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [Fin.val_succ]
  have hu : (InterlacingWallIndices.unequal (n+1)).upper =
      (fun i => if h : i.val < n+1 then some ⟨i.val, h⟩ else none) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp [j.isLt]
  exact (generalUnequal_supplied_projection_and_history h M hMs P X Y W Kplus Kminus L
    hX hAut hDensity hInit (hl.symm ▸ hu.symm ▸ hReflected)).1

end MatrixBMDrift
