module
public import MatrixBMDrift.Section4LocalTimeArrayTanakaNoise

/-! Literal positive/negative-indicator local stochastic integrals. The
specification uses actual predictable L² classes at each clipping scale and
canonical pathwise localization, rather than assuming indicator continuity. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- Positive side for a lower source gap; negative side for an upper source gap. -/
def oneSidedNoise {Ω : Type*} (positive : Bool) (Z H : Time → Ω → ℝ) (t : Time) (ω : Ω) : ℝ :=
  if positive then (if 0 < Z t ω then H t ω else 0) else (if Z t ω < 0 then H t ω else 0)

lemma horizon_oneSidedNoise_ae_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (positive : Bool) (Z H : Time → Ω → ℝ) (T : Time)
    (hZm : ∀ t, StronglyMeasurable (Z t))
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hAvoid : ∀ t > 0, ∀ᵐ ω ∂P, Z t ω≠0)
    (hSign : ∀ᵐ ω ∂P, ∀ t, if positive then 0 ≤ Z t ω else Z t ω ≤ 0) :
    horizonIntegrand (oneSidedNoise positive Z H) T =ᵐ[volume.prod P] horizonIntegrand H T := by
  cases positive
  · change horizonIntegrand (fun t ω => if Z t ω < 0 then H t ω else 0) T =ᵐ[volume.prod P]
      horizonIntegrand H T
    have hne : ∀ t > 0, ∀ᵐ ω ∂P, -Z t ω≠0 :=
      fun t ht => (hAvoid t ht).mono (fun _ h => neg_ne_zero.mpr h)
    have h := horizonPositiveIntegrand_ae_eq P (fun t ω => -Z t ω) H T
      (fun t => (hZm t).neg) (hZc.mono fun _ h => h.neg) hne
      (hSign.mono fun ω h t => by simpa only [Bool.false_eq_true,ite_false,neg_nonneg] using h t)
    simpa only [neg_pos] using h
  · change horizonIntegrand (fun t ω => if 0 < Z t ω then H t ω else 0) T =ᵐ[volume.prod P]
      horizonIntegrand H T
    exact horizonPositiveIntegrand_ae_eq P Z H T hZm hZc hAvoid
      (by simpa only [ite_true] using hSign)

/-- A local stochastic integral of the literal side indicator. Every clipped
integral is an actual L² Itô isometry class, and bounded sample prefixes
recover the unclipped continuous process. -/
def OneSidedLocalItoSpec
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Time → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration Time mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (positive : Bool) (Z H I : Time → Ω → ℝ) : Prop :=
  StronglyAdapted ℱ I ∧ (∀ᵐ ω ∂P, Continuous (fun t => I t ω)) ∧
    ∃ J : ℕ → Time → Ω → ℝ,
      (∀ n, StronglyAdapted ℱ (J n) ∧ Martingale (J n) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => J n t ω)) ∧ (∀ t, MemLp (J n t) 2 P) ∧
        ∀ T, ∃ G : predictableL2Closure ℱ P,
          (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
            horizonIntegrand (oneSidedNoise positive Z (fun t ω => realAmplitudeClip n (H t ω))) T ∧
          J n T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind G) ∧
      ∀ᵐ ω ∂P, ∀ T (n : ℕ), (∀ s ≤ T, ‖H s ω‖ ≤ (n : ℝ)) →
        ∀ t ≤ T, I t ω=J n t ω

/-- The actual original-noise canonical local integral satisfies the literal
side-indicator specification, because their clipped horizon classes agree. -/
theorem continuousLocalIto_oneSided_spec
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Time → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration Time mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (positive : Bool) (Z H : Time → Ω → ℝ) (hHa : StronglyAdapted ℱ H)
    (hHc : ∀ᵐ ω ∂P, Continuous (fun t => H t ω))
    (hZm : ∀ t, StronglyMeasurable (Z t))
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hAvoid : ∀ t > 0, ∀ᵐ ω ∂P, Z t ω≠0)
    (hSign : ∀ᵐ ω ∂P, ∀ t, if positive then 0 ≤ Z t ω else Z t ω ≤ 0) :
    OneSidedLocalItoSpec hB ℱ hBa hind positive Z H (continuousLocalIto hB ℱ hBa hind H hHa hHc) := by
  obtain ⟨hIa,hIc,J,hJ,hLocal⟩ := continuousLocalIto_spec hB ℱ hBa hind H hHa hHc
  refine ⟨hIa,hIc,J,?_,hLocal⟩
  intro n
  refine ⟨(hJ n).1,(hJ n).2.1,(hJ n).2.2.1,(hJ n).2.2.2.1,?_⟩
  intro T
  obtain ⟨G,hG,hGI⟩ := (hJ n).2.2.2.2 T
  exact ⟨G,hG.trans (horizon_oneSidedNoise_ae_eq P positive Z _ T hZm hZc hAvoid hSign).symm,hGI⟩

/-- The literal side-indicator local integral is unique up to
indistinguishability, using the actual clipped L² isometry and continuity. -/
theorem oneSidedLocalItoSpec_unique
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Time → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration Time mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (positive : Bool) (Z H I I' : Time → Ω → ℝ)
    (hHc : ∀ᵐ ω ∂P, Continuous (fun t => H t ω))
    (hZm : ∀ t, StronglyMeasurable (Z t))
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hAvoid : ∀ t > 0, ∀ᵐ ω ∂P, Z t ω≠0)
    (hSign : ∀ᵐ ω ∂P, ∀ t, if positive then 0 ≤ Z t ω else Z t ω ≤ 0)
    (hI : OneSidedLocalItoSpec hB ℱ hBa hind positive Z H I)
    (hI' : OneSidedLocalItoSpec hB ℱ hBa hind positive Z H I') :
    ∀ᵐ ω ∂P, ∀ t, I t ω=I' t ω := by
  obtain ⟨_,_,J,hJ,hLoc⟩ := hI
  obtain ⟨_,_,J',hJ',hLoc'⟩ := hI'
  apply continuous_local_ito_unique hB.toIsPreBrownianReal ℱ hBa hind H hHc I I' J J'
    (fun n => (hJ n).2.2.1) (fun n => (hJ' n).2.2.1) _ _ hLoc hLoc'
  · intro n T
    obtain ⟨G,hG,hGI⟩ := (hJ n).2.2.2.2 T
    exact ⟨G,hG.trans (horizon_oneSidedNoise_ae_eq P positive Z _ T hZm hZc hAvoid hSign),hGI⟩
  · intro n T
    obtain ⟨G,hG,hGI⟩ := (hJ' n).2.2.2.2 T
    exact ⟨G,hG.trans (horizon_oneSidedNoise_ae_eq P positive Z _ T hZm hZc hAvoid hSign),hGI⟩

end MatrixBMDrift
