module

public import MatrixBMDrift.Section5DegenerateProjectionsInitial
public import MatrixBMDrift.Section5DegenerateProjectionsRecords

/-! Propositions 5.4 and 5.5 on the exact canonical carriers, with arbitrary
upper initial law, the supplied SDE and original driver independence. -/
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


theorem proposition55_degenerate
    {n : ℕ} {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    (μ : Measure (DegenerateEqualBundle n)) [IsProbabilityMeasure μ]
    (hSDER : HasCanonicalReflectedSDER μ a (fun z => deriv a z-b z) (Ioi 0)
      (InterlacingWallIndices.equal (n+1)))
    (x₀ y₀ : interiorStrictChamber (Ioi 0) (n+1)) (z₀ : DegenerateEqualPair n)
    (hInitial : ∀ᵐ f ∂μ, (f 0).1.1 ∈ interiorStrictChamber (Ioi 0) (n+1))
    (hY : ∀ᵐ f ∂μ, ∀ t, (f t).1.2 ∈ interiorStrictChamber (Ioi 0) (n+1))
    (hInc : ∀ᵐ f ∂μ, ∀ t,
      (∀ i k, (InterlacingWallIndices.equal (n+1)).lower i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
      (∀ i k, (InterlacingWallIndices.equal (n+1)).upper i = some k → (f t).1.1 i ≤ (f t).1.2 k))
    (hFresh : IndepFun (fun f i => (canonicalReflectedDriver i).comp f)
      (fun f : DegenerateEqualBundle n => (observationIn x₀ Prod.fst (f 0).1, canonicalReflectedLowerRow.comp f)) μ)
    (hIndependent : iIndepFun (fun i (f : DegenerateEqualBundle n) => (canonicalReflectedDriver i).comp f) μ)
    (hAut : HasMarkovLawIn μ (fun t f => observationIn y₀ id (f t).1.2)
      (degeneratePrimalSemigroup R hE n)
      (fun s => naturalPast (fun t f => observationIn y₀ id (f t).1.2) s ⊔
        MeasurableSpace.comap (fun f : DegenerateEqualBundle n => observationIn x₀ Prod.fst (f 0).1)
          inferInstance))
    (M : Measure (interiorStrictChamber (Ioi 0) (n+1))) [IsProbabilityMeasure M]
    (hInit : μ.map (fun f => observationIn z₀ id (f 0).1) = degenerateEqualLink a b n ∘ₘ M) :
    let Z (t : Time) (f : DegenerateEqualBundle n) := observationIn z₀ id (f t).1
    let Y (t : Time) := physicalUpperProjection x₀ ∘ Z t
    (∀ᵐ f ∂μ, ∀ t, (Y t f).val = (f t).1.1 ∧
      (Z t f).val = (f t).1) ∧
    μ.map (Y 0) = M ∧ HasMarkovLaw μ Y (degenerateDualSemigroup R hE n) ∧
    (∀ T : Time, μ.map (Z T) = degenerateEqualLink a b n ∘ₘ
      ((degenerateDualSemigroup R hE n).kernel T ∘ₘ M)) ∧
    ∀ T : Time, HasCondDistrib (Z T) (fun f (s : Iic T) => Y s.val f)
      ((degenerateEqualLink a b n).comap
        (fun p : Iic T → interiorStrictChamber (Ioi 0) (n+1) =>
          p ⟨T,by change T ≤ T; exact le_rfl⟩)
        (measurable_pi_apply (⟨T,by change T ≤ T; exact le_rfl⟩ : Iic T))) μ := by
  obtain ⟨hTop,hLink⟩ := degenerateEqual_initial_condDistrib R hE μ M x₀ y₀ z₀ hInitial
    (hY.mono fun _ h => h 0) (hInc.mono fun _ h => h 0) hInit
  have h := proposition55_degenerate_canonical R hE hYW hYWD μ hSDER
    x₀ y₀ z₀ hInitial hY hInc hFresh hIndependent hAut hLink
  simpa only [hTop] using h

theorem proposition54_degenerate
    {n : ℕ} {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    (μ : Measure (DegenerateUnequalBundle n)) [IsProbabilityMeasure μ]
    (hSDER : HasCanonicalReflectedSDER μ a b (Ioi 0)
      (InterlacingWallIndices.unequal (n+1)))
    (x₀ : interiorStrictChamber (Ioi 0) (n+2))
    (y₀ : interiorStrictChamber (Ioi 0) (n+1)) (z₀ : DegenerateUnequalPair n)
    (hInitial : ∀ᵐ f ∂μ, (f 0).1.1 ∈ interiorStrictChamber (Ioi 0) (n+2))
    (hY : ∀ᵐ f ∂μ, ∀ t, (f t).1.2 ∈ interiorStrictChamber (Ioi 0) (n+1))
    (hInc : ∀ᵐ f ∂μ, ∀ t,
      (∀ i k, (InterlacingWallIndices.unequal (n+1)).lower i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
      (∀ i k, (InterlacingWallIndices.unequal (n+1)).upper i = some k → (f t).1.1 i ≤ (f t).1.2 k))
    (hFresh : IndepFun (fun f i => (canonicalReflectedDriver i).comp f)
      (fun f : DegenerateUnequalBundle n => (degenerateUnequalUpperLabel x₀ f,canonicalReflectedLowerRow.comp f)) μ)
    (hIndependent : iIndepFun (fun i f => (canonicalReflectedDriver i).comp f) μ)
    (hAut : HasMarkovLawIn μ (fun t f => observationIn y₀ id (f t).1.2)
      (degenerateDualSemigroup R hE n)
      (fun s => naturalPast (fun t f => observationIn y₀ id (f t).1.2) s ⊔
        MeasurableSpace.comap (degenerateUnequalUpperLabel x₀) inferInstance))
    (M : Measure (interiorStrictChamber (Ioi 0) (n+2))) [IsProbabilityMeasure M]
    (hInit : μ.map (fun f => observationIn z₀ id (f 0).1) = degenerateUnequalLink a b n ∘ₘ M) :
    let Z (t : Time) (f : DegenerateUnequalBundle n) := observationIn z₀ id (f t).1
    let Y (t : Time) := physicalUpperProjection x₀ ∘ Z t
    (∀ᵐ f ∂μ, ∀ t, (Y t f).val = (f t).1.1 ∧
      (Z t f).val = (f t).1) ∧
    μ.map (Y 0) = M ∧ HasMarkovLaw μ Y (degeneratePrimalSemigroup R hE (n+1)) ∧
    (∀ T : Time, μ.map (Z T) = degenerateUnequalLink a b n ∘ₘ
      ((degeneratePrimalSemigroup R hE (n+1)).kernel T ∘ₘ M)) ∧
    ∀ T : Time, HasCondDistrib (Z T) (fun f (s : Iic T) => Y s.val f)
      ((degenerateUnequalLink a b n).comap
        (fun p : Iic T → interiorStrictChamber (Ioi 0) (n+2) =>
          p ⟨T,by change T ≤ T; exact le_rfl⟩)
        (measurable_pi_apply (⟨T,by change T ≤ T; exact le_rfl⟩ : Iic T))) μ := by
  obtain ⟨hTop,hLink⟩ := degenerateUnequal_initial_condDistrib R hE μ M x₀ y₀ z₀ hInitial
    (hY.mono fun _ h => h 0) (hInc.mono fun _ h => h 0) hInit
  have h := proposition54_degenerate_canonical R hE hYW hYWD μ hSDER
    x₀ y₀ z₀ hInitial hY hInc hFresh hIndependent hAut hLink
  simpa only [hTop] using h

end MatrixBMDrift
