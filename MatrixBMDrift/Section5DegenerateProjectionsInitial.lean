module

public import MatrixBMDrift.Section5DegenerateProjectionsTheorems
public import InterlacingDiffusions.Kernel.ConditionalLink

/-! The literal normalized initial pair law supplies the conditional link,
so the canonical projection theorems require no separately postulated posterior. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon
namespace MatrixBMDrift

private theorem degenerate_initial_condDistrib_of_linked_pair
    {Ω A B C : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (P : Measure Ω) (M : Measure A) [IsProbabilityMeasure M]
    (Λ : Kernel A B) [IsMarkovKernel Λ]
    (upper : B → A) (hUpper : Measurable upper) (lower : B → C) (hLower : Measurable lower)
    (hSupport : ∀ a, ∀ᵐ z ∂Λ a, upper z=a)
    (Z : Ω → B) (hZ : Measurable Z)
    (U : Ω → A) (hU : Measurable U) (L : Ω → C) (hL : Measurable L)
    (hReadU : U =ᵐ[P] upper ∘ Z) (hReadL : L =ᵐ[P] lower ∘ Z)
    (hInit : P.map Z = Λ ∘ₘ M) :
    P.map U=M ∧ HasCondDistrib L U (Λ.map lower) P := by
  have hMapU : P.map U=M := by
    rw [Measure.map_congr hReadU, ← Measure.map_map hUpper hZ, hInit]
    exact link_observed_law M Λ hUpper hSupport
  refine ⟨hMapU,⟨(hU.prodMk hL).aemeasurable,?_⟩⟩
  have hPair : (fun ω => (U ω,L ω)) =ᵐ[P] fun ω => (upper (Z ω),lower (Z ω)) := by
    filter_upwards [hReadU,hReadL] with ω hu hl
    exact Prod.ext hu hl
  rw [Measure.map_congr hPair,hMapU,Measure.compProd_map hLower,
    ← link_joint_law M Λ hUpper hSupport,←hInit,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) hZ]
  rfl

theorem degenerateEqual_initial_condDistrib
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b) {n : ℕ}
    (μ : Measure (DegenerateEqualBundle n))
    (M : Measure (interiorStrictChamber (Ioi 0) (n+1))) [IsProbabilityMeasure M]
    (x₀ : interiorStrictChamber (Ioi 0) (n+1))
    (y₀ : interiorStrictChamber (Ioi 0) (n+1)) (z₀ : DegenerateEqualPair n)
    (hUpper : ∀ᵐ f ∂μ, (f 0).1.1 ∈ interiorStrictChamber (Ioi 0) (n+1))
    (hLower : ∀ᵐ f ∂μ, (f 0).1.2 ∈ interiorStrictChamber (Ioi 0) (n+1))
    (hInc : ∀ᵐ f ∂μ,
      (∀ i k, (InterlacingWallIndices.equal (n+1)).lower i = some k → (f 0).1.2 k ≤ (f 0).1.1 i) ∧
      (∀ i k, (InterlacingWallIndices.equal (n+1)).upper i = some k → (f 0).1.1 i ≤ (f 0).1.2 k))
    (hInit : μ.map (fun f => observationIn z₀ id (f 0).1) = degenerateEqualLink a b n ∘ₘ M) :
    μ.map (fun f : DegenerateEqualBundle n => observationIn x₀ Prod.fst (f 0).1) = M ∧
    HasCondDistrib (fun f => observationIn y₀ id (f 0).1.2) (fun f : DegenerateEqualBundle n => observationIn x₀ Prod.fst (f 0).1)
      ((degenerateEqualLink a b n).map liveYProjection) μ := by
  let Λ := degenerateEqualLink a b n
  let : IsMarkovKernel Λ := degenerateEqualLink_markov R hE n
  let upper : DegenerateEqualPair n → interiorStrictChamber (Ioi 0) (n+1) :=
    physicalUpperProjection x₀
  have hUpperM : Measurable upper := measurable_physicalUpperProjection isOpen_Ioi x₀
  have hSupport (x : interiorStrictChamber (Ioi 0) (n+1)) : ∀ᵐ z ∂Λ x, upper z=x :=
    ae_normalizedPhysicalWeightedFibreKernel_projection isOpen_Ioi (isClosed_equalInterlacing (n+1))
      (measurable_degenerateSpeed R) (fun _ => ENNReal.ofReal_ne_top)
      ((measurable_degeneratePrimalWeight a b n).comp measurable_liveYProjection) x₀ x
  let Z (f : DegenerateEqualBundle n) := observationIn z₀ id (f 0).1
  have hZ : Measurable Z :=
    (measurable_observationIn (interlacingLiveSet_measurableSet
      (isClosed_equalInterlacing (n+1)) isOpen_Ioi.isLocallyClosed isOpen_Ioi.isLocallyClosed)
      z₀ measurable_id).comp (measurable_fst.comp (ContinuousMap.measurable_eval 0))
  have hUM : Measurable (fun f : DegenerateEqualBundle n => observationIn x₀ Prod.fst (f 0).1) :=
    (measurable_observationIn (isOpen_interiorStrictChamber isOpen_Ioi (n+1)).measurableSet
      x₀ measurable_fst).comp (measurable_fst.comp (ContinuousMap.measurable_eval 0))
  have hLM : Measurable (fun f : DegenerateEqualBundle n => observationIn y₀ id (f 0).1.2) :=
    (measurable_observationIn (isOpen_interiorStrictChamber isOpen_Ioi (n+1)).measurableSet
      y₀ measurable_snd).comp (measurable_fst.comp (ContinuousMap.measurable_eval 0))
  have hReads : ∀ᵐ f ∂μ,
      (fun f : DegenerateEqualBundle n => observationIn x₀ Prod.fst (f 0).1) f = upper (Z f) ∧
      observationIn y₀ id (f 0).1.2 = liveYProjection (Z f) := by
    filter_upwards [hUpper,hLower,hInc] with f hu hl hi
    have hLive : (f 0).1 ∈ interlacingLiveSet (equalInitialWeak (n+1)) (Ioi 0) (Ioi 0) :=
      ⟨InterlacingWallIndices.equalInterlaces_of_incidence _ _ hi.1 hi.2,hl.1,hu.2,hl.2⟩
    have hz : (Z f).val = (f 0).1 := observationIn_coe_of_mem z₀ id _ hLive
    constructor
    · apply Subtype.ext
      change (observationIn x₀ Prod.fst (f 0).1).val = _
      rw [observationIn_coe_of_mem x₀ Prod.fst _ hu,
        physicalUpperProjection_eq_of_mem x₀ _ (hz.symm ▸ hu)]
      exact (congrArg Prod.fst hz).symm
    · apply Subtype.ext
      rw [observationIn_coe_of_mem y₀ id _ hl]
      exact (congrArg Prod.snd hz).symm
  exact degenerate_initial_condDistrib_of_linked_pair μ M Λ upper hUpperM
    liveYProjection measurable_liveYProjection hSupport Z hZ _ hUM _ hLM
    (hReads.mono fun _ h => h.1) (hReads.mono fun _ h => h.2) hInit

theorem degenerateUnequal_initial_condDistrib
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b) {n : ℕ}
    (μ : Measure (DegenerateUnequalBundle n))
    (M : Measure (interiorStrictChamber (Ioi 0) (n+2))) [IsProbabilityMeasure M]
    (x₀ : interiorStrictChamber (Ioi 0) (n+2))
    (y₀ : interiorStrictChamber (Ioi 0) (n+1)) (z₀ : DegenerateUnequalPair n)
    (hUpper : ∀ᵐ f ∂μ, (f 0).1.1 ∈ interiorStrictChamber (Ioi 0) (n+2))
    (hLower : ∀ᵐ f ∂μ, (f 0).1.2 ∈ interiorStrictChamber (Ioi 0) (n+1))
    (hInc : ∀ᵐ f ∂μ,
      (∀ i k, (InterlacingWallIndices.unequal (n+1)).lower i = some k → (f 0).1.2 k ≤ (f 0).1.1 i) ∧
      (∀ i k, (InterlacingWallIndices.unequal (n+1)).upper i = some k → (f 0).1.1 i ≤ (f 0).1.2 k))
    (hInit : μ.map (fun f => observationIn z₀ id (f 0).1) = degenerateUnequalLink a b n ∘ₘ M) :
    μ.map (degenerateUnequalUpperLabel x₀) = M ∧
    HasCondDistrib (fun f => observationIn y₀ id (f 0).1.2) (degenerateUnequalUpperLabel x₀)
      ((degenerateUnequalLink a b n).map liveYProjection) μ := by
  let Λ := degenerateUnequalLink a b n
  let : IsMarkovKernel Λ := degenerateUnequalLink_markov R hE n
  let upper : DegenerateUnequalPair n → interiorStrictChamber (Ioi 0) (n+2) :=
    physicalUpperProjection x₀
  have hUpperM : Measurable upper := measurable_physicalUpperProjection isOpen_Ioi x₀
  have hSupport (x : interiorStrictChamber (Ioi 0) (n+2)) : ∀ᵐ z ∂Λ x, upper z=x :=
    ae_normalizedPhysicalWeightedFibreKernel_projection isOpen_Ioi (isClosed_unequalInterlacing (n+1))
      (measurable_degenerateScale R) (fun _ => ENNReal.ofReal_ne_top)
      ((measurable_degenerateDualWeight a b n).comp measurable_liveYProjection) x₀ x
  let Z (f : DegenerateUnequalBundle n) := observationIn z₀ id (f 0).1
  have hZ : Measurable Z :=
    (measurable_observationIn (interlacingLiveSet_measurableSet
      (isClosed_unequalInterlacing (n+1)) isOpen_Ioi.isLocallyClosed isOpen_Ioi.isLocallyClosed)
      z₀ measurable_id).comp (measurable_fst.comp (ContinuousMap.measurable_eval 0))
  have hUM : Measurable (degenerateUnequalUpperLabel x₀) :=
    (measurable_observationIn (isOpen_interiorStrictChamber isOpen_Ioi (n+2)).measurableSet
      x₀ measurable_fst).comp (measurable_fst.comp (ContinuousMap.measurable_eval 0))
  have hLM : Measurable (fun f : DegenerateUnequalBundle n => observationIn y₀ id (f 0).1.2) :=
    (measurable_observationIn (isOpen_interiorStrictChamber isOpen_Ioi (n+1)).measurableSet
      y₀ measurable_snd).comp (measurable_fst.comp (ContinuousMap.measurable_eval 0))
  have hReads : ∀ᵐ f ∂μ,
      (degenerateUnequalUpperLabel x₀) f = upper (Z f) ∧
      observationIn y₀ id (f 0).1.2 = liveYProjection (Z f) := by
    filter_upwards [hUpper,hLower,hInc] with f hu hl hi
    have hLive : (f 0).1 ∈ interlacingLiveSet (unequalInitialWeak (n+1)) (Ioi 0) (Ioi 0) :=
      ⟨InterlacingWallIndices.unequalInterlaces_of_incidence _ _ hi.1 hi.2,hl.1,hu.2,hl.2⟩
    have hz : (Z f).val = (f 0).1 := observationIn_coe_of_mem z₀ id _ hLive
    constructor
    · apply Subtype.ext
      change (observationIn x₀ Prod.fst (f 0).1).val = _
      rw [observationIn_coe_of_mem x₀ Prod.fst _ hu,
        physicalUpperProjection_eq_of_mem x₀ _ (hz.symm ▸ hu)]
      exact (congrArg Prod.fst hz).symm
    · apply Subtype.ext
      rw [observationIn_coe_of_mem y₀ id _ hl]
      exact (congrArg Prod.snd hz).symm
  exact degenerate_initial_condDistrib_of_linked_pair μ M Λ upper hUpperM
    liveYProjection measurable_liveYProjection hSupport Z hZ _ hUM _ hLM
    (hReads.mono fun _ h => h.1) (hReads.mono fun _ h => h.2) hInit

end MatrixBMDrift
