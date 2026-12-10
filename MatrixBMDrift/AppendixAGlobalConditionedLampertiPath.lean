module

public import MatrixBMDrift.AppendixAGlobalConditionedLampertiTest
public import MatrixBMDrift.AppendixAGlobalConditionedIntegratingFactorClock
public import MatrixBMDrift.AppendixAGlobalChamber
public import MatrixBMDrift.AppendixAGlobalConditionedBayesStoppedHistory

/-! The literal drift-corrected Lamperti coordinates of the conditioned
paths, in the original natural row history. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions

namespace MatrixBMDrift

/-- Use the actual observed state in the chamber and the deterministic
start off the chamber. This is a raw adapted version on the entire
canonical sample space. Under eternal conditioning it agrees at all times. -/
def appendixSafeRow {n : ℕ} (D : DiffusionFamily) (x y : Row n) : Row n :=
  open scoped Classical in
  if y ∈ orderedIn D.interval n then y else x

theorem appendixSafeRow_mem {n : ℕ} {D : DiffusionFamily} {x : Row n}
    (hx : x ∈ orderedIn D.interval n) (y : Row n) :
    appendixSafeRow D x y ∈ orderedIn D.interval n := by
  unfold appendixSafeRow
  split <;> assumption

theorem appendixSafeRow_eq_of_mem {n : ℕ} {D : DiffusionFamily} {x y : Row n}
    (hy : y ∈ orderedIn D.interval n) : appendixSafeRow D x y = y := by
  simp [appendixSafeRow,hy]

theorem appendixSafeRow_ae_observe {n : ℕ} (D : DiffusionFamily) (rate x : Row n) :
    ∀ᵐ w ∂ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval),
      ∀ t, appendixSafeRow D x (observe t w) = observe t w := by
  filter_upwards [ae_cond_mem (μ := independentLaw (fun i => D.paths (rate i)) x)
    (measurableSet_noCollision D.isOpen_interval)] with w hw t
  simp [appendixSafeRow, hw t]

/-- A continuous-on-chamber function composed with the safe row is Borel
on the full row space, even if the original coefficients outside the
state interval have no measurability hypothesis. -/
theorem measurable_comp_appendixSafeRow {n : ℕ} {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (D : DiffusionFamily) (x : Row n) {g : Row n → E}
    (hg : ContinuousOn g (orderedIn D.interval n)) :
    Measurable (fun y => g (appendixSafeRow D x y)) := by
  classical
  have hS : MeasurableSet (orderedIn D.interval n) := (isOpen_orderedIn D.isOpen_interval).measurableSet
  have he : (fun y => g (appendixSafeRow D x y)) = (orderedIn D.interval n).piecewise g (fun _ => g x) := by
    funext y
    by_cases hy : y ∈ orderedIn D.interval n <;> simp [appendixSafeRow,Set.piecewise,hy]
  rw [he]
  exact hg.measurable_piecewise continuous_const.continuousOn hS

theorem DiffusionFamily.IsAdmissible.appendixLampertiDrift_continuousOn
    {n : ℕ} {D : DiffusionFamily} (hD : D.IsAdmissible) (hI : D.interval = Ioi 0)
    (he : EntranceZeroNaturalInfinity D.a D.b)
    (rate x : Row n) (hOrder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hx : x ∈ orderedIn D.interval n) (i : Fin n) :
    ContinuousOn (fun y => appendixLampertiDrift D rate x y i) (orderedIn D.interval n) := by
  let f := scalarLampertiPrimitive D.a (x i)
  have hf := hD.appendix_lampertiPrimitive_smooth (x i) (hx.1 i)
  have hd : ContDiffOn ℝ 1 (deriv f) D.interval := hf.deriv_of_isOpen D.isOpen_interval (by simp)
  have hdd : ContinuousOn (iteratedDeriv 2 f) D.interval := by
    simpa only [show (2 : ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_zero] using
      hd.continuousOn_deriv_of_isOpen D.isOpen_interval le_rfl
  have hreg : orderedIn D.interval n ⊆ appendixRegularDomain D rate := by
    rw [hI]
    exact hD.positiveChamber_subset_appendixRegularDomain hI he rate hOrder hr
  have hb := ((hD.appendix_coefficients_contDiffOn rate hr).1.continuousOn.mono hreg)
  exact ((hD.1.2.1.continuousOn.comp (continuous_apply i).continuousOn (fun _ hy => hy.1 i)).mul
    (hdd.comp (continuous_apply i).continuousOn (fun _ hy => hy.1 i))).add
    (((continuous_apply i).comp_continuousOn hb).mul
      (hd.continuousOn.comp (continuous_apply i).continuousOn (fun _ hy => hy.1 i)))

/-- The normalized physical driving coordinate on the original conditioned
ensemble space. Its definition uses only adapted state observations. -/
def appendixRecoveredBrownian {n : ℕ} (D : DiffusionFamily) (rate x : Row n)
    (i : Fin n) (t : Time) (w : EnsemblePath n) : ℝ :=
  scalarLampertiPrimitive D.a (x i) (appendixSafeRow D x (observe t w) i) -
    appendixTimePrimitive (fun r v => appendixLampertiDrift D rate x
      (appendixSafeRow D x (observe r v)) i) t w

theorem appendix_observe_stronglyProgressive (n : ℕ) :
    IsStronglyProgressive (appendixObservationFiltration n) (observe (n := n)) := by
  have hObs : StronglyAdapted (appendixObservationFiltration n) (observe (n := n)) :=
    fun t => (measurable_observe_naturalPast (n := n) le_rfl).stronglyMeasurable
  exact hObs.isStronglyProgressive_of_continuous (fun w => continuous_pi fun j => (w j).property)

theorem appendixSafeRow_progressively_measurable {n : ℕ} {E : Type*}
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (D : DiffusionFamily) (x : Row n) {g : Row n → E} (hg : ContinuousOn g (orderedIn D.interval n)) :
    IsStronglyProgressive (appendixObservationFiltration n)
      (fun t w => g (appendixSafeRow D x (observe t w))) := by
  intro t
  exact ((measurable_comp_appendixSafeRow D x hg).comp ((appendix_observe_stronglyProgressive n) t).measurable).stronglyMeasurable

theorem DiffusionFamily.IsAdmissible.appendixRecoveredBrownian_adapted
    {n : ℕ} {D : DiffusionFamily} (hD : D.IsAdmissible) (hI : D.interval = Ioi 0)
    (he : EntranceZeroNaturalInfinity D.a D.b)
    (rate x : Row n) (hOrder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hx : x ∈ orderedIn D.interval n) (i : Fin n) :
    StronglyAdapted (appendixObservationFiltration n) (appendixRecoveredBrownian D rate x i) := by
  have hφ : ContinuousOn (fun y : Row n => scalarLampertiPrimitive D.a (x i) (y i))
      (orderedIn D.interval n) :=
    (hD.appendix_lampertiPrimitive_smooth (x i) (hx.1 i)).continuousOn.comp
      (continuous_apply i).continuousOn (fun _ hy => hy.1 i)
  have hβ := hD.appendixLampertiDrift_continuousOn hI he rate x hOrder hr hx i
  exact (appendixSafeRow_progressively_measurable D x hφ).stronglyAdapted.sub
    (appendixTimePrimitive_adapted _ (appendixSafeRow_progressively_measurable D x hβ))

theorem DiffusionFamily.IsAdmissible.appendixRecoveredBrownian_continuous_ae
    {n : ℕ} {D : DiffusionFamily} (hD : D.IsAdmissible) (hI : D.interval = Ioi 0)
    (he : EntranceZeroNaturalInfinity D.a D.b)
    (rate x : Row n) (hOrder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hx : x ∈ orderedIn D.interval n) :
    ∀ᵐ w ∂ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval),
      Continuous (fun t => fun i : Fin n => appendixRecoveredBrownian D rate x i t w) := by
  filter_upwards [ae_cond_mem (μ := independentLaw (fun i => D.paths (rate i)) x)
    (measurableSet_noCollision D.isOpen_interval)] with w hw
  have hObs : Continuous (fun t => observe t w) := continuous_pi fun i => (w i).property
  have hSafe : Continuous (fun t => appendixSafeRow D x (observe t w)) := by
    convert hObs using 1
    funext t
    exact appendixSafeRow_eq_of_mem (hw t)
  apply continuous_pi
  intro i
  have hφ : Continuous (fun t => scalarLampertiPrimitive D.a (x i)
      (appendixSafeRow D x (observe t w) i)) :=
    (hD.appendix_lampertiPrimitive_smooth (x i) (hx.1 i)).continuousOn.comp_continuous
      ((continuous_apply i).comp hSafe) (fun t => (appendixSafeRow_mem hx (observe t w)).1 i)
  have hβ : Continuous (fun t => appendixLampertiDrift D rate x (appendixSafeRow D x (observe t w)) i) :=
    (hD.appendixLampertiDrift_continuousOn hI he rate x hOrder hr hx i).comp_continuous
      hSafe (fun t => appendixSafeRow_mem hx (observe t w))
  exact hφ.sub (appendixTimePrimitive_continuous (fun r _ => appendixLampertiDrift D rate x
    (appendixSafeRow D x (observe r w)) i) (fun _ => hβ) w)

theorem DiffusionFamily.IsAdmissible.appendixRecoveredBrownian_zero_ae
    {n : ℕ} {D : DiffusionFamily} (hD : D.IsAdmissible) (rate x : Row n)
    (hr : ∀ i, 0 ≤ rate i) (hx : x ∈ orderedIn D.interval n) :
    (fun w i => appendixRecoveredBrownian D rate x i 0 w) =ᵐ[
      ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)] 0 := by
  filter_upwards [(independentLaw_ae_start hD hr hx.1).filter_mono
    ProbabilityTheory.cond_absolutelyContinuous.ae_le] with w hw
  funext i
  simp [appendixRecoveredBrownian,appendixTimePrimitive,hw,appendixSafeRow_eq_of_mem hx,
    scalarLampertiPrimitive]

end MatrixBMDrift
