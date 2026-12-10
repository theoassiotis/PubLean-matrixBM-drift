module

public import MatrixBMDrift.BaseFellerTensor
public import MatrixBMDrift.ConditionedOpenSupport
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeUniformContinuity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeFeller

/-! The exact receiving bridge from the pinned actual scalar lifetime kernel
to the compact tests used in Section 3. Identification with the supplied
zero-rate transition law is recorded explicitly and only on interior starts. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology CompactlySupported
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace MatrixBMDrift

theorem DiffusionFamily.IsAdmissible.scalarRegularOn {D : DiffusionFamily}
    (hD : D.IsAdmissible) : ScalarDiffusionRegularOn D.a D.b D.interval := by
  exact ⟨D.isOpen_interval,D.ordConnected_interval,hD.1.2.1.of_le (by simp),
    hD.1.2.2.2,hD.1.2.2.1.continuousOn⟩

section ActualLifetime

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Time → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration Time mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  (D : DiffusionFamily) {c : ℝ} {E : ScalarInteriorExhaustion D.interval c}
  (F : LifetimeScalarKernelFamily D.a D.b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn D.a D.b D.interval)

/-- Exact identification with the actual lifetime-killed scalar construction.
Admissibility by itself does not include this source-law identification. -/
def DiffusionFamily.BaseLifetimeKernelIdentification : Prop :=
  ∀ (t : Time) (x : D.interval), (D.transitions 0).kernel t x.val = F.kernel R (x,t)

/-- The final pinned scalar theorem gives continuity uniformly over every
measurable terminal test bounded by one, at every positive time. -/
theorem DiffusionFamily.base_uniform_test_continuity_of_actualLifetime
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hIdent : D.BaseLifetimeKernelIdentification F R)
    (x : D.interval) {t : Time} (ht : 0 < t) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : D.interval × Time in 𝓝 (x,t), ∀ g : ℝ → ℝ,
      Measurable g → (∀ y, ‖g y‖ ≤ 1) →
      ‖(∫ y, g y ∂(D.transitions 0).kernel p.2 p.1.val)-
        ∫ y, g y ∂(D.transitions 0).kernel t x.val‖ < ε := by
  change ∀ (t : Time) (x : D.interval), (D.transitions 0).kernel t x.val = F.kernel R (x,t) at hIdent
  simp_rw [hIdent]
  exact F.kernel_uniform_test_continuity_startTime R hNull x ht ε hε

/-- Only positive time and interior starts are used. No choice of the
supplied transition kernel at exterior states enters this conclusion. -/
theorem DiffusionFamily.scalarPositiveTimeJointFellerOn_of_actualLifetime
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hIdent : D.BaseLifetimeKernelIdentification F R) :
    ScalarPositiveTimeJointFellerOn (fun t x => (D.transitions 0).kernel t x) D.interval := by
  intro f
  change ∀ (t : Time) (x : D.interval), (D.transitions 0).kernel t x.val = F.kernel R (x,t) at hIdent
  have hc := F.continuous_integral_kernel_start_posTime R hNull f
  have he := hc.comp (continuous_snd.prodMk continuous_fst)
  simp_rw [hIdent]
  exact he

/-- The actual alternating compact chamber test has the required joint
continuity at interior starts and strictly positive residual times. -/
theorem DiffusionFamily.baseCompactTest_positiveTime_continuous_of_actualLifetime
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hIdent : D.BaseLifetimeKernelIdentification F R) {n : ℕ}
    (f : C_c(strictChamber n, ℝ)) :
    Continuous (fun p : {t : Time // 0 < t} × (Fin n → D.interval) =>
      independentTransitionAction (fun t x => (D.transitions 0).kernel t x) p.1.val
        (chamberAlternatingExtension (chamberCompactExtension f)) (fun i => (p.2 i).val)) :=
  D.continuous_baseAlternatingAction_interior_posTime
    (D.scalarPositiveTimeJointFellerOn_of_actualLifetime F R hNull hIdent) f

/-- The precise pathwise continuity needed before an earlier stopping
horizon follows from the same actual scalar input. -/
theorem DiffusionFamily.baseCompactTest_truncated_backward_continuous_of_actualLifetime
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hIdent : D.BaseLifetimeKernelIdentification F R) {n : ℕ}
    (f : C_c(strictChamber n, ℝ)) (X : Time → Row n) (hX : Continuous X)
    (hXI : ∀ t i, X t i ∈ D.interval) (T S : Time) (hST : S < T) :
    Continuous (fun s : Time => independentTransitionAction
      (fun t x => (D.transitions 0).kernel t x) (T-min s S)
      (chamberAlternatingExtension (chamberCompactExtension f)) (X (min s S))) := by
  apply continuous_truncated_backward_of_scalarPositiveTime
    (fun t x => (D.transitions 0).kernel t x)
    (fun t x _ => by let := (D.transitions 0).isMarkov t; infer_instance)
    (D.scalarPositiveTimeJointFellerOn_of_actualLifetime F R hNull hIdent)
    (alternatingChamberBoundedTest f) X hX hXI T S hST

end ActualLifetime
end MatrixBMDrift
