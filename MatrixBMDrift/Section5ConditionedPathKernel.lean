module

public import MatrixBMDrift.Section3Theorem
public import MatrixBMDrift.BesqSection4UnequalAutonomy
public import MatrixBMDrift.Section5RightEdgePaths
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Measurable strict-start kernels of actual conditioned paths

These are the original Section-3 conditioned laws, indexed measurably by a
strict interior starting row. The continuous-path kernel uses the Borel
sigma-algebra of compact convergence and preserves the actual observations.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace MatrixBMDrift

/-- Strict interior initial rows, with their inherited Borel sigma-algebra. -/
abbrev ConditionedStrictStart (D : DiffusionFamily) (n : ℕ) :=
  {x : Row n // x ∈ orderedIn D.interval n}

/-- The actual normalized restriction of the independent path kernel to
eternal noncollision, indexed by strict starting rows. -/
def conditionedSection3PathKernel {n : ℕ} (D : DiffusionFamily) (hD : D.IsAdmissible)
    (_hAO : D.AsymptoticallyOrdered) (rate : Row n) (_hstrict : StrictMono rate)
    (hr : ∀ i, 0 ≤ rate i) (a : D.interval) :
    Kernel (ConditionedStrictStart D n) (EnsemblePath n) where
  toFun x := cond (independentPathKernel D hD rate hr a x.val) (noCollision D.interval)
  measurable' := by
    let K : Kernel (ConditionedStrictStart D n) (EnsemblePath n) :=
      (independentPathKernel D hD rate hr a).comap Subtype.val measurable_subtype_coe
    have hA := measurableSet_noCollision (n:=n) D.isOpen_interval
    apply Measure.measurable_of_measurable_coe
    intro S hS
    change Measurable (fun x => cond (K x) (noCollision D.interval) S)
    simp_rw [ProbabilityTheory.cond_apply hA]
    exact (K.measurable_coe hA).inv.mul (K.measurable_coe (hA.inter hS))

 
@[simp] theorem conditionedSection3PathKernel_apply {n : ℕ}
    (D : DiffusionFamily) (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (rate : Row n) (hstrict : StrictMono rate) (hr : ∀ i, 0 ≤ rate i) (a : D.interval)
    (x : ConditionedStrictStart D n) :
    conditionedSection3PathKernel D hD hAO rate hstrict hr a x =
      cond (independentLaw (fun i => D.paths (rate i)) x.val) (noCollision D.interval) := by
  change cond (independentPathKernel D hD rate hr a x.val) _ = _
  rw [independentPathKernel_apply_of_interior D hD rate hr a x.property.1]

instance conditionedSection3PathKernel_isMarkov {n : ℕ}
    (D : DiffusionFamily) (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (rate : Row n) (hstrict : StrictMono rate) (hr : ∀ i, 0 ≤ rate i) (a : D.interval) :
    IsMarkovKernel (conditionedSection3PathKernel D hD hAO rate hstrict hr a) := by
  constructor
  intro x
  rw [conditionedSection3PathKernel_apply]
  obtain ⟨Q,hQ,_⟩ := section3 n D rate hD hAO hstrict hr
  exact (hQ x.val x.property).2.2.1

/-- Start and strict interior support hold simultaneously at every time. -/
theorem conditionedSection3PathKernel_ae_start_support {n : ℕ}
    (D : DiffusionFamily) (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (rate : Row n) (hstrict : StrictMono rate) (hr : ∀ i, 0 ≤ rate i) (a : D.interval)
    (x : ConditionedStrictStart D n) :
    ∀ᵐ w ∂conditionedSection3PathKernel D hD hAO rate hstrict hr a x,
      observe 0 w = x.val ∧ ∀ t, observe t w ∈ orderedIn D.interval n := by
  rw [conditionedSection3PathKernel_apply]
  have hs : ∀ᵐ w ∂cond (independentLaw (fun i => D.paths (rate i)) x.val)
      (noCollision D.interval), observe 0 w = x.val :=
    (independentLaw_ae_start hD hr x.property.1).filter_mono cond_absolutelyContinuous.ae_le
  have hstay := ae_cond_mem (μ := independentLaw (fun i => D.paths (rate i)) x.val)
    (measurableSet_noCollision D.isOpen_interval)
  filter_upwards [hs,hstay] with w hw hs
  exact ⟨hw,hs⟩

/-- One Section-3 semigroup works for every row of the actual path kernel,
including its chronological finite-dimensional laws and transition densities. -/
theorem conditionedSection3PathKernel_common_semigroup {n : ℕ}
    (D : DiffusionFamily) (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (rate : Row n) (hstrict : StrictMono rate) (hr : ∀ i, 0 ≤ rate i) (a : D.interval) :
    ∃ Q : MarkovSemigroup (Row n),
      (∀ x : ConditionedStrictStart D n,
        HasMarkovLaw (conditionedSection3PathKernel D hD hAO rate hstrict hr a x) observe Q ∧
        InterlacingDiffusions.HasMarkovFiniteDimensionalLaws
          (conditionedSection3PathKernel D hD hAO rate hstrict hr a x) observe
          (Measure.dirac x.val) Q.transitionFamily) ∧
      ∀ x : ConditionedStrictStart D n, ∀ t : Time, 0 < t →
        HasDensityOn (Q.kernel t x.val) volume (orderedIn D.interval n)
          (generalConditionedDensity D.eigenfunction D.p rate t x.val) := by
  obtain ⟨Q,hQ,hd⟩ := section3 n D rate hD hAO hstrict hr
  refine ⟨Q,?_,fun x t ht => hd x.val x.property t ht⟩
  intro x
  have hm : HasMarkovLaw (conditionedSection3PathKernel D hD hAO rate hstrict hr a x) observe Q := by
    rw [conditionedSection3PathKernel_apply]
    exact (hQ x.val x.property).2.2
  have hi : (conditionedSection3PathKernel D hD hAO rate hstrict hr a x).map (observe 0) =
      Measure.dirac x.val := by
    have hs := (conditionedSection3PathKernel_ae_start_support D hD hAO rate hstrict hr a x).mono
      (fun _ h => h.1)
    rw [Measure.map_congr hs, Measure.map_const, measure_univ, one_smul]
  exact ⟨hm, hi ▸ markovFDD_of_hasMarkovLaw _ Q hm⟩

/-- The actual ensemble observation path as a continuous row-valued map. -/
def ensembleContinuousPath {n : ℕ} (w : EnsemblePath n) : C(Time, Row n) :=
  ⟨fun t => observe t w, continuous_observe w⟩

@[simp] theorem ensembleContinuousPath_apply {n : ℕ} (w : EnsemblePath n) (t : Time) :
    ensembleContinuousPath w t = observe t w := rfl

/-- The target carries its Borel compact-convergence sigma-algebra. -/
theorem measurable_ensembleContinuousPath {n : ℕ} :
    Measurable (ensembleContinuousPath (n:=n)) :=
  ContinuousMap.measurable_iff_eval.mpr measurable_observe

/-- The ensemble carrier and Borel continuous row paths are measurably equivalent. -/
def ensembleContinuousPathEquiv (n : ℕ) : EnsemblePath n ≃ᵐ C(Time, Row n) where
  toFun := ensembleContinuousPath
  invFun w i := ⟨fun t => w t i, (continuous_apply i).comp w.continuous⟩
  left_inv w := by funext i; apply Subtype.ext; rfl
  right_inv w := by ext t i; rfl
  measurable_toFun := measurable_ensembleContinuousPath
  measurable_invFun := by
    apply measurable_pi_iff.mpr
    intro i
    apply Measurable.subtype_mk
    exact measurable_pi_iff.mpr (fun t =>
      (measurable_pi_apply i).comp (ContinuousMap.measurable_eval t))

/-- Actual Borel continuous-path starting-state kernel. -/
def conditionedSection3ContinuousPathKernel {n : ℕ}
    (D : DiffusionFamily) (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (rate : Row n) (hstrict : StrictMono rate) (hr : ∀ i, 0 ≤ rate i) (a : D.interval) :
    Kernel (ConditionedStrictStart D n) C(Time, Row n) :=
  (conditionedSection3PathKernel D hD hAO rate hstrict hr a).map ensembleContinuousPath

@[simp] theorem conditionedSection3ContinuousPathKernel_apply {n : ℕ}
    (D : DiffusionFamily) (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (rate : Row n) (hstrict : StrictMono rate) (hr : ∀ i, 0 ≤ rate i) (a : D.interval)
    (x : ConditionedStrictStart D n) :
    conditionedSection3ContinuousPathKernel D hD hAO rate hstrict hr a x =
      (cond (independentLaw (fun i => D.paths (rate i)) x.val)
        (noCollision D.interval)).map ensembleContinuousPath := by
  rw [conditionedSection3ContinuousPathKernel, Kernel.map_apply _ measurable_ensembleContinuousPath,
    conditionedSection3PathKernel_apply]

instance conditionedSection3ContinuousPathKernel_isMarkov {n : ℕ}
    (D : DiffusionFamily) (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (rate : Row n) (hstrict : StrictMono rate) (hr : ∀ i, 0 ≤ rate i) (a : D.interval) :
    IsMarkovKernel (conditionedSection3ContinuousPathKernel D hD hAO rate hstrict hr a) := by
  unfold conditionedSection3ContinuousPathKernel
  exact Kernel.IsMarkovKernel.map _ measurable_ensembleContinuousPath

/-- Borel continuous paths retain the exact start and all-time strict support. -/
theorem conditionedSection3ContinuousPathKernel_ae_start_support {n : ℕ}
    (D : DiffusionFamily) (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (rate : Row n) (hstrict : StrictMono rate) (hr : ∀ i, 0 ≤ rate i) (a : D.interval)
    (x : ConditionedStrictStart D n) :
    ∀ᵐ w ∂conditionedSection3ContinuousPathKernel D hD hAO rate hstrict hr a x,
      w 0 = x.val ∧ ∀ t, w t ∈ orderedIn D.interval n := by
  rw [conditionedSection3ContinuousPathKernel, Kernel.map_apply _ measurable_ensembleContinuousPath]
  change {w : C(Time, Row n) | w 0 = x.val ∧ ∀ t, w t ∈ orderedIn D.interval n} ∈
    ae ((conditionedSection3PathKernel D hD hAO rate hstrict hr a x).map
      (ensembleContinuousPathEquiv n))
  rw [← (ensembleContinuousPathEquiv n).map_ae]
  exact conditionedSection3PathKernel_ae_start_support D hD hAO rate hstrict hr a x

/-- The same common Section-3 semigroup governs the Borel continuous-path
kernel. In particular its time marginals are exactly the source kernels. -/
theorem conditionedSection3ContinuousPathKernel_common_semigroup {n : ℕ}
    (D : DiffusionFamily) (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (rate : Row n) (hstrict : StrictMono rate) (hr : ∀ i, 0 ≤ rate i) (a : D.interval) :
    ∃ Q : MarkovSemigroup (Row n), ∀ x : ConditionedStrictStart D n,
      HasMarkovLaw (conditionedSection3ContinuousPathKernel D hD hAO rate hstrict hr a x)
        (fun t w => w t) Q ∧
      InterlacingDiffusions.HasMarkovFiniteDimensionalLaws
        (conditionedSection3ContinuousPathKernel D hD hAO rate hstrict hr a x)
        (fun t w => w t) (Measure.dirac x.val) Q.transitionFamily ∧
      ∀ t, (conditionedSection3ContinuousPathKernel D hD hAO rate hstrict hr a x).map
        (fun w => w t) = Q.kernel t x.val := by
  obtain ⟨Q,hQ,hd⟩ := conditionedSection3PathKernel_common_semigroup D hD hAO rate hstrict hr a
  refine ⟨Q,fun x => ?_⟩
  have hm : HasMarkovLaw (conditionedSection3ContinuousPathKernel D hD hAO rate hstrict hr a x)
      (fun t w => w t) Q := by
    rw [conditionedSection3ContinuousPathKernel, Kernel.map_apply _ measurable_ensembleContinuousPath]
    exact hasMarkovLaw_map_observation ensembleContinuousPath measurable_ensembleContinuousPath
      (fun t w => w t) (fun t => ContinuousMap.measurable_eval t) (hQ x).1
  have hs := (conditionedSection3ContinuousPathKernel_ae_start_support D hD hAO rate hstrict hr a x).mono
    (fun _ h => h.1)
  have hi : (conditionedSection3ContinuousPathKernel D hD hAO rate hstrict hr a x).map
      (fun w => w 0) = Measure.dirac x.val := by
    rw [Measure.map_congr hs, Measure.map_const, measure_univ, one_smul]
  exact ⟨hm, hi ▸ section5_markovFDD_of_hasMarkovLaw hm, hm.map_eq_kernel hs⟩

/-- The scalar anchor used to complete the independent kernel outside the
interval has no effect on any strict-start conditioned row. -/
theorem conditionedSection3PathKernel_anchor_irrel {n : ℕ}
    (D : DiffusionFamily) (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (rate : Row n) (hstrict : StrictMono rate) (hr : ∀ i, 0 ≤ rate i) (a a' : D.interval) :
    conditionedSection3PathKernel D hD hAO rate hstrict hr a =
      conditionedSection3PathKernel D hD hAO rate hstrict hr a' := by
  apply Kernel.ext
  intro x
  rw [conditionedSection3PathKernel_apply, conditionedSection3PathKernel_apply]

/-- Every finite observation law on the Borel continuous-path carrier is the
literal observation law of the original conditioned independent ensemble. -/
theorem conditionedSection3ContinuousPathKernel_finite_observations {n : ℕ}
    (D : DiffusionFamily) (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (rate : Row n) (hstrict : StrictMono rate) (hr : ∀ i, 0 ≤ rate i) (a : D.interval)
    (x : ConditionedStrictStart D n) (J : Finset Time) :
    (conditionedSection3ContinuousPathKernel D hD hAO rate hstrict hr a x).map
      (fun w (t : J) => w t.val) =
    (cond (independentLaw (fun i => D.paths (rate i)) x.val)
      (noCollision D.interval)).map (fun w (t : J) => observe t.val w) := by
  rw [conditionedSection3ContinuousPathKernel_apply,
    Measure.map_map (measurable_pi_iff.mpr
      (fun t : J => (ContinuousMap.measurable_eval (X:=Time) (Y:=Row n) t.val)))
      measurable_ensembleContinuousPath]
  rfl

end MatrixBMDrift
