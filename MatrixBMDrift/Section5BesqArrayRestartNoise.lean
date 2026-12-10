module

public import MatrixBMDrift.Section5BesqArrayRestartAttachment

/-! The full continuous original driver can be attached from the exact
centered driver tails of the joint positive-time array record. This does
not require finiteness of either regulator near zero. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw PositiveTimePathLaw
namespace MatrixBMDrift
local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

/-- Project the original driver, retaining its entire vector path. -/
def besqArrayDriverRecord {T : Type*} [TopologicalSpace T] {n : ℕ}
    (p : C(T,BesqArrayJointRecord n)) : C(T,Particle n → ℝ) :=
  (⟨fun z => z.2.2.2,continuous_snd.snd.snd⟩ :
    C(BesqArrayJointRecord n,Particle n → ℝ)).comp p

@[simp] theorem besqArrayDriverRecord_apply {T : Type*} [TopologicalSpace T] {n : ℕ}
    (p : C(T,BesqArrayJointRecord n)) (t : T) :
    besqArrayDriverRecord p t=(p t).2.2.2 := rfl

@[fun_prop] theorem measurable_besqArrayDriverRecord {T : Type*} [TopologicalSpace T]
    [LocallyCompactSpace T] [SecondCountableTopology T] {n : ℕ} :
    Measurable (besqArrayDriverRecord (T := T) (n := n)) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => (ContinuousMap.measurable_eval t).snd.snd.snd

private def besqArrayNoiseView {T : Type*} [TopologicalSpace T] {n : ℕ}
    (p : C(T,BesqArrayJointRecord n)) : C(T,Unit × (Particle n → ℝ)) :=
  ⟨fun t => ((),besqArrayDriverRecord p t),continuous_const.prodMk (besqArrayDriverRecord p).continuous⟩

private theorem measurable_besqArrayNoiseView {T : Type*} [TopologicalSpace T]
    [LocallyCompactSpace T] [SecondCountableTopology T] {n : ℕ} :
    Measurable (besqArrayNoiseView (T := T) (n := n)) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => measurable_const.prodMk
    ((ContinuousMap.measurable_eval t).snd.snd.snd)

/-- Exact centered whole-driver tails reconstruct a measurable continuous
zero-initial driver with its original full path law. The other additive
coordinates may still have infinite accumulation at the entrance. -/
theorem besqArrayJointRecord_attach_driver_of_centered_tails
    {n : ℕ} (a : ℕ → ℝ≥0) (hAnti : Antitone a) (hLim : Tendsto a atTop (𝓝 0))
    (hPos : ∀ k, 0 < a k)
    (ν : Measure C(PositiveTime,BesqArrayJointRecord n)) [IsProbabilityMeasure ν]
    (μ : Measure C(ℝ≥0,Particle n → ℝ))
    (hZero : ∀ᵐ p ∂μ, p 0=0)
    (hAnchor : ∀ᵐ p ∂ν, (p ⟨a 0,hPos 0⟩).2.2.2=0)
    (hTail : ∀ k,
      (ν.map (restrictCentered ⟨a k,hPos k⟩)).map besqArrayDriverRecord=
        μ.map (elapsedAdditive (a k))) :
    ∃ D : C(PositiveTime,BesqArrayJointRecord n) → C(ℝ≥0,Particle n → ℝ),
      Measurable D ∧ ν.map D=μ ∧ (∀ p, D p 0=0) ∧
      ∀ᵐ p ∂ν, ∀ t : PositiveTime, (p t).2.2.2=D p t.val-D p (a 0) := by
  let view := besqArrayNoiseView (T := PositiveTime) (n := n)
  have hVm : Measurable view := measurable_besqArrayNoiseView
  let ν' := ν.map view
  haveI : IsProbabilityMeasure ν' :=
    (Measure.isProbabilityMeasure_map_iff hVm.aemeasurable).mpr inferInstance
  have hA : ∀ᵐ p ∂ν', (p ⟨a 0,hPos 0⟩).2=0 := by
    apply (ae_map_iff hVm.aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval _).snd measurable_const)).mpr
    exact hAnchor
  have hT (k : ℕ) : (ν'.map (restrictCentered ⟨a k,hPos k⟩)).map additiveRecord=
      μ.map (elapsedAdditive (a k)) := by
    rw [Measure.map_map measurable_additiveRecord (measurable_restrictCentered _)]
    change (ν.map view).map _= _
    rw [Measure.map_map (measurable_additiveRecord.comp (measurable_restrictCentered _)) hVm]
    rw [← hTail k,Measure.map_map measurable_besqArrayDriverRecord (measurable_restrictCentered _)]
    congr 1
  obtain ⟨B,hBm,hLaw,h0,hB⟩ := exists_attach_additiveRecord_of_centered_tails
    a hAnti hLim hPos ν' μ hZero hA hT
  refine ⟨B ∘ view,hBm.comp hVm,?_,fun p => h0 (view p),?_⟩
  · rw [← Measure.map_map hBm hVm]
    exact hLaw
  · have hGood : MeasurableSet {p : C(PositiveTime,Unit × (Particle n → ℝ)) |
        ∀ t : PositiveTime, (p t).2=B p t.val-B p (a 0)} := by
      let R (p : C(PositiveTime,Unit × (Particle n → ℝ))) : C(PositiveTime,Particle n → ℝ) :=
        puncture (centerAdditive (a 0) (B p))
      have hRm : Measurable R := measurable_puncture.comp ((measurable_centerAdditive _).comp hBm)
      have he : {p : C(PositiveTime,Unit × (Particle n → ℝ)) |
          ∀ t : PositiveTime, (p t).2=B p t.val-B p (a 0)} =
          {p | additiveRecord p=R p} := by
        ext p
        exact ⟨fun h => ContinuousMap.ext h,fun h t => congrArg (fun q => q t) h⟩
      rw [he]
      exact measurableSet_eq_fun measurable_additiveRecord hRm
    exact (ae_map_iff hVm.aemeasurable hGood).mp hB

end MatrixBMDrift
