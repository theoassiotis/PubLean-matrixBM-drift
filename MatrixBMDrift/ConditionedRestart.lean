module

public import MatrixBMDrift.ConditionedLimit
public import MatrixBMDrift.MarkovHistory
public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltReferenceKilling
public import InterlacingDiffusions.Kernel.Doob

/-! Deterministic path restart, killing at a chamber boundary, and conditioning on
eternal survival. Whole-path restart is a named intermediate, derived below from
a measurable family of base path laws with one common row Markov semigroup. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace MatrixBMDrift

def shiftEnsemble {n : ℕ} (s : Time) (w : EnsemblePath n) : EnsemblePath n :=
  fun i => ⟨fun t => (w i).val (s + t),
    (w i).property.comp (continuous_const.add continuous_id)⟩

@[simp] theorem observe_shiftEnsemble {n : ℕ} (s t : Time) (w : EnsemblePath n) :
    observe t (shiftEnsemble s w) = observe (s + t) w := rfl

theorem measurable_shiftEnsemble {n : ℕ} (s : Time) :
    Measurable (shiftEnsemble (n := n) s) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.subtype_mk
  exact Measurable.of_eval fun t =>
    (measurable_pi_apply (s + t)).comp
      (measurable_subtype_coe.comp (measurable_pi_apply i))

theorem naturalPast_observe_le {n : ℕ} (s : Time) :
    naturalPast (observe (n := n)) s ≤ (inferInstance : MeasurableSpace (EnsemblePath n)) := by
  exact naturalPast_le observe measurable_observe s

theorem naturalPast_observe_mono {n : ℕ} {s t : Time} (hst : s ≤ t) :
    naturalPast (observe (n := n)) s ≤ naturalPast observe t := by
  apply iSup_le
  intro r
  exact le_iSup_of_le ⟨r.val, r.property.trans hst⟩ le_rfl

theorem measurable_observe_naturalPast {n : ℕ} {s t : Time} (hst : s ≤ t) :
    Measurable[naturalPast (observe (n := n)) t] (observe s) := by
  exact measurable_naturalPast observe hst

theorem measurableSpace_ensemble_eq_comap_observations {n : ℕ} :
    (inferInstance : MeasurableSpace (EnsemblePath n)) =
      MeasurableSpace.comap (fun w t => observe t w) inferInstance := by
  simp only [MeasurableSpace.pi, Subtype.instMeasurableSpace, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp]
  rw [iSup_comm]
  rfl

 
theorem ensembleMeasure_eq_of_finite_observations {n : ℕ}
    (P Q : Measure (EnsemblePath n)) [IsFiniteMeasure P]
    (h : ∀ J : Finset Time,
      P.map (fun w => J.restrict (observe · w)) =
        Q.map (fun w => J.restrict (observe · w))) : P = Q := by
  let obs (w : EnsemblePath n) (t : Time) := observe t w
  have hm : Measurable obs := Measurable.of_eval measurable_observe
  let marg (J : Finset Time) := P.map (fun w => J.restrict (observe · w))
  let (J : Finset Time) : IsFiniteMeasure (marg J) := by dsimp [marg]; infer_instance
  have hP : IsProjectiveLimit (P.map obs) marg := isProjectiveLimit_map hm.aemeasurable
  have hQ : IsProjectiveLimit (Q.map obs) marg := fun J =>
    (isProjectiveLimit_map hm.aemeasurable J).trans (h J).symm
  have heq := hP.unique hQ
  apply Measure.ext
  intro B hB
  have hB' : MeasurableSet[MeasurableSpace.comap obs inferInstance] B :=
    measurableSpace_ensemble_eq_comap_observations ▸ hB
  obtain ⟨U, hU, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB'
  rw [← Measure.map_apply hm hU, heq, Measure.map_apply hm hU]

theorem noCollision_eq_chamberSurvival_inter_shift {n : ℕ} (I : Set ℝ) (s : Time) :
    noCollision (n := n) I = chamberSurvival I s ∩ shiftEnsemble s ⁻¹' noCollision I := by
  ext w
  constructor
  · intro hw
    exact ⟨fun t _ => hw t, fun t => hw (s + t)⟩
  · rintro ⟨hpast, hfuture⟩ t
    by_cases ht : t ≤ s
    · exact hpast t ht
    · have hst : s ≤ t := le_of_not_ge ht
      simpa only [observe_shiftEnsemble, add_tsub_cancel_of_le hst] using hfuture (t - s)

theorem chamberSurvival_add_eq_inter_shift {n : ℕ} (I : Set ℝ) (s t : Time) :
    chamberSurvival (n := n) I (s + t) =
      chamberSurvival I s ∩ shiftEnsemble s ⁻¹' chamberSurvival I t := by
  ext w
  constructor
  · intro hw
    refine ⟨fun u hu => hw u (hu.trans (le_add_of_nonneg_right bot_le)), ?_⟩
    intro u hu
    exact hw (s + u) (add_le_add le_rfl hu)
  · rintro ⟨hpast, hfuture⟩ u hu
    by_cases hus : u ≤ s
    · exact hpast u hus
    · have hsu : s ≤ u := le_of_not_ge hus
      have hut : u - s ≤ t := (tsub_le_iff_right).mpr (by simpa [add_comm] using hu)
      simpa only [observe_shiftEnsemble, add_tsub_cancel_of_le hsu] using hfuture (u - s) hut

/-- Named intermediate prerequisite: the canonical future path has kernel `K`
conditionally on every event in the original deterministic observation history. -/
def HasDeterministicPathRestart {n : ℕ} (P : Measure (EnsemblePath n))
    (K : Kernel (Row n) (EnsemblePath n)) : Prop :=
  ∀ (s : Time) (A : Set (EnsemblePath n)), MeasurableSet[naturalPast observe s] A →
    (P.restrict A).map (shiftEnsemble s) = K ∘ₘ (P.restrict A).map (observe s)

theorem HasDeterministicPathRestart.event {n : ℕ} {P : Measure (EnsemblePath n)}
    {K : Kernel (Row n) (EnsemblePath n)} (hRestart : HasDeterministicPathRestart P K)
    (s : Time) {A B : Set (EnsemblePath n)}
    (hA : MeasurableSet[naturalPast observe s] A) (hB : MeasurableSet B) :
    P (A ∩ shiftEnsemble s ⁻¹' B) = ∫⁻ w in A, K (observe s w) B ∂P := by
  have h := congrArg (fun μ : Measure (EnsemblePath n) => μ B) (hRestart s A hA)
  rw [Measure.map_apply (measurable_shiftEnsemble s) hB,
    Measure.restrict_apply ((measurable_shiftEnsemble s) hB),
    Measure.bind_apply hB K.aemeasurable,
    lintegral_map (K.measurable_coe hB) (measurable_observe s)] at h
  simpa only [Set.inter_comm] using h

/-- Conditional finite-horizon survival, with past survival kept explicitly. -/
theorem HasDeterministicPathRestart.chamberSurvival_event {n : ℕ}
    {P : Measure (EnsemblePath n)} {K : Kernel (Row n) (EnsemblePath n)}
    (hRestart : HasDeterministicPathRestart P K) {I : Set ℝ} (hI : IsOpen I)
    (s t : Time) {A : Set (EnsemblePath n)}
    (hA : MeasurableSet[naturalPast observe s] A) :
    P (A ∩ chamberSurvival I (s + t)) =
      ∫⁻ w in A ∩ chamberSurvival I s, K (observe s w) (chamberSurvival I t) ∂P := by
  rw [chamberSurvival_add_eq_inter_shift, ← Set.inter_assoc]
  exact hRestart.event s
    (hA.inter (measurableSet_chamberSurvival_naturalPast hI s))
    (measurableSet_chamberSurvival hI t)

/-- Conditional eternal survival is the restarted eternal-survival probability
times survival of the observed prefix. -/
theorem HasDeterministicPathRestart.noCollision_event {n : ℕ}
    {P : Measure (EnsemblePath n)} {K : Kernel (Row n) (EnsemblePath n)}
    (hRestart : HasDeterministicPathRestart P K) {I : Set ℝ} (hI : IsOpen I)
    (s : Time) {A : Set (EnsemblePath n)}
    (hA : MeasurableSet[naturalPast observe s] A) :
    P (A ∩ noCollision I) =
      ∫⁻ w in A ∩ chamberSurvival I s, K (observe s w) (noCollision I) ∂P := by
  nth_rw 1 [noCollision_eq_chamberSurvival_inter_shift I s]
  rw [← Set.inter_assoc]
  exact hRestart.event s
    (hA.inter (measurableSet_chamberSurvival_naturalPast hI s))
    (measurableSet_noCollision hI)

noncomputable def survivalProbability {n : ℕ} (K : Kernel (Row n) (EnsemblePath n))
    (I : Set ℝ) (x : Row n) : ℝ≥0∞ := K x (noCollision I)

theorem measurable_survivalProbability {n : ℕ} (K : Kernel (Row n) (EnsemblePath n))
    {I : Set ℝ} (hI : IsOpen I) : Measurable (survivalProbability K I) :=
  K.measurable_coe (measurableSet_noCollision hI)

noncomputable def chamberKilledKernel {n : ℕ} (K : Kernel (Row n) (EnsemblePath n))
    [IsSFiniteKernel K] (I : Set ℝ) (t : Time) : Kernel (Row n) (Row n) :=
  InterlacingDiffusions.Stochastic.killedFuturePathKernel K (chamberSurvival I t) (observe t)

instance chamberKilledKernel_isSFinite {n : ℕ} (K : Kernel (Row n) (EnsemblePath n))
    [IsSFiniteKernel K] (I : Set ℝ) (t : Time) :
    IsSFiniteKernel (chamberKilledKernel K I t) := by
  unfold chamberKilledKernel InterlacingDiffusions.Stochastic.killedFuturePathKernel
  let : IsSFiniteKernel (K.withDensity (fun _ => (chamberSurvival I t).indicator 1)) :=
    Kernel.IsSFiniteKernel.withDensity K (fun _ w => by
      by_cases hw : w ∈ chamberSurvival I t <;> simp [hw])
  infer_instance

theorem chamberKilledKernel_apply {n : ℕ} (K : Kernel (Row n) (EnsemblePath n))
    [IsSFiniteKernel K] {I : Set ℝ} (hI : IsOpen I) (t : Time) (x : Row n) :
    chamberKilledKernel K I t x = ((K x).restrict (chamberSurvival I t)).map (observe t) :=
  InterlacingDiffusions.Stochastic.killedFuturePathKernel_apply K
    (measurableSet_chamberSurvival hI t) (measurable_observe t) x

/-- On every deterministic history event, the surviving current row is weighted
by its own probability of eternal future survival. -/
theorem HasDeterministicPathRestart.noCollision_row_law {n : ℕ}
    {P : Measure (EnsemblePath n)} {K : Kernel (Row n) (EnsemblePath n)}
    (hRestart : HasDeterministicPathRestart P K) {I : Set ℝ} (hI : IsOpen I)
    (s : Time) {A : Set (EnsemblePath n)}
    (hA : MeasurableSet[naturalPast observe s] A) :
    (P.restrict (A ∩ noCollision I)).map (observe s) =
      ((P.restrict (A ∩ chamberSurvival I s)).map (observe s)).withDensity
        (survivalProbability K I) := by
  apply Measure.ext
  intro B hB
  have hpre : MeasurableSet[naturalPast (observe (n := n)) s] (observe s ⁻¹' B) :=
    measurable_observe_naturalPast le_rfl hB
  have h := hRestart.noCollision_event hI s (hA.inter hpre)
  rw [Measure.map_apply (measurable_observe s) hB,
    Measure.restrict_apply ((measurable_observe s) hB), withDensity_apply _ hB,
    setLIntegral_map hB (measurable_survivalProbability K hI) (measurable_observe s),
    Measure.restrict_restrict ((measurable_observe s) hB)]
  simpa only [Set.inter_assoc, Set.inter_left_comm, Set.inter_comm, survivalProbability] using h

theorem HasDeterministicPathRestart.conditioned_history_row_law {n : ℕ}
    {P : Measure (EnsemblePath n)} {K : Kernel (Row n) (EnsemblePath n)}
    (hRestart : HasDeterministicPathRestart P K) {I : Set ℝ} (hI : IsOpen I)
    (s : Time) {A : Set (EnsemblePath n)}
    (hA : MeasurableSet[naturalPast observe s] A) :
    ((ProbabilityTheory.cond P (noCollision I)).restrict A).map (observe s) =
      (P (noCollision I))⁻¹ •
        (((P.restrict (A ∩ chamberSurvival I s)).map (observe s)).withDensity
          (survivalProbability K I)) := by
  rw [ProbabilityTheory.cond, Measure.restrict_smul,
    Measure.map_smul _ (measurable_observe s).aemeasurable,
    Measure.restrict_restrict (naturalPast_observe_le s _ hA)]
  exact congrArg (fun μ : Measure (Row n) => (P (noCollision I))⁻¹ • μ)
    (hRestart.noCollision_row_law hI s hA)

/-- The one-time conditioned law is the killed row law multiplied by h(y)/h(x).
The conclusion holds as a measure identity even when the conditioning mass is zero. -/
theorem conditioned_row_law_of_pathRestart {n : ℕ}
    (K : Kernel (Row n) (EnsemblePath n)) [IsSFiniteKernel K]
    {I : Set ℝ} (hI : IsOpen I) (x : Row n)
    (hRestart : HasDeterministicPathRestart (K x) K) (t : Time) :
    (ProbabilityTheory.cond (K x) (noCollision I)).map (observe t) =
      (survivalProbability K I x)⁻¹ •
        (chamberKilledKernel K I t x).withDensity (survivalProbability K I) := by
  have h := hRestart.conditioned_history_row_law hI t MeasurableSet.univ
  simpa only [Set.univ_inter, Measure.restrict_univ, chamberKilledKernel_apply K hI t x,
    survivalProbability] using h

theorem conditioned_row_law_apply_of_pathRestart {n : ℕ}
    (K : Kernel (Row n) (EnsemblePath n)) [IsSFiniteKernel K]
    {I : Set ℝ} (hI : IsOpen I) (x : Row n)
    (hRestart : HasDeterministicPathRestart (K x) K) (t : Time)
    {B : Set (Row n)} (hB : MeasurableSet B) :
    ((ProbabilityTheory.cond (K x) (noCollision I)).map (observe t)) B =
      ∫⁻ y in B, survivalProbability K I y / survivalProbability K I x
        ∂chamberKilledKernel K I t x := by
  rw [conditioned_row_law_of_pathRestart K hI x hRestart t,
    Measure.smul_apply, withDensity_apply _ hB]
  simp only [smul_eq_mul, div_eq_mul_inv]
  rw [← lintegral_const_mul _ (measurable_survivalProbability K hI)]
  exact lintegral_congr fun _ => mul_comm _ _

/-- Eternal-survival probabilities are harmonic for the actual killed row kernel. -/
theorem survivalProbability_harmonic_of_pathRestart {n : ℕ}
    (K : Kernel (Row n) (EnsemblePath n)) [IsSFiniteKernel K]
    {I : Set ℝ} (hI : IsOpen I) (x : Row n)
    (hRestart : HasDeterministicPathRestart (K x) K) (t : Time) :
    ∫⁻ y, survivalProbability K I y ∂chamberKilledKernel K I t x =
      survivalProbability K I x := by
  rw [chamberKilledKernel_apply K hI t x,
    lintegral_map (measurable_survivalProbability K hI) (measurable_observe t)]
  simpa only [Set.univ_inter, survivalProbability] using
    (hRestart.noCollision_event hI t MeasurableSet.univ).symm

/-- The finite killed transition is derived from the path restart, rather than
assumed as a conditioned transition identity. -/
theorem HasDeterministicPathRestart.killed_row_transition {n : ℕ}
    {P : Measure (EnsemblePath n)} {K : Kernel (Row n) (EnsemblePath n)}
    [IsSFiniteKernel K] (hRestart : HasDeterministicPathRestart P K)
    {I : Set ℝ} (hI : IsOpen I) (s t : Time) {A : Set (EnsemblePath n)}
    (hA : MeasurableSet[naturalPast observe s] A) :
    (P.restrict (A ∩ chamberSurvival I (s + t))).map (observe (s + t)) =
      chamberKilledKernel K I t ∘ₘ
        (P.restrict (A ∩ chamberSurvival I s)).map (observe s) := by
  have h := InterlacingDiffusions.Stochastic.map_restrict_eq_comp_killedFuturePathKernel
    P (A ∩ chamberSurvival I s) (observe s) (shiftEnsemble s)
    (measurable_shiftEnsemble s) K
    (hRestart s _ (hA.inter (measurableSet_chamberSurvival_naturalPast hI s)))
    (measurableSet_chamberSurvival hI t) (measurable_observe t)
  have hevents : (A ∩ chamberSurvival I s) ∩
      shiftEnsemble s ⁻¹' chamberSurvival I t = A ∩ chamberSurvival I (s + t) := by
    rw [Set.inter_assoc, ← chamberSurvival_add_eq_inter_shift]
  rw [hevents] at h
  simpa only [Function.comp_def, observe_shiftEnsemble, chamberKilledKernel] using h

theorem HasDeterministicPathRestart.conditioned_future_row_law {n : ℕ}
    {P : Measure (EnsemblePath n)} {K : Kernel (Row n) (EnsemblePath n)}
    [IsSFiniteKernel K] (hRestart : HasDeterministicPathRestart P K)
    {I : Set ℝ} (hI : IsOpen I) (s t : Time) {A : Set (EnsemblePath n)}
    (hA : MeasurableSet[naturalPast observe s] A) :
    ((ProbabilityTheory.cond P (noCollision I)).restrict A).map (observe (s + t)) =
      (P (noCollision I))⁻¹ •
        (chamberKilledKernel K I t ∘ₘ
          (P.restrict (A ∩ chamberSurvival I s)).map (observe s)).withDensity
            (survivalProbability K I) := by
  rw [hRestart.conditioned_history_row_law hI (s + t)
    (naturalPast_observe_mono (show s ≤ s + t from le_add_of_nonneg_right bot_le) _ hA),
    hRestart.killed_row_transition hI s t hA]

/-- The measure algebra behind the h-transform, including states where h vanishes. -/
theorem withDensity_comp_of_kernel_balance {E : Type*} [MeasurableSpace E]
    (κ Q : Kernel E E) [IsSFiniteKernel κ] (h : E → ℝ≥0∞) (hh : Measurable h)
    (hbalance : ∀ x, (κ x).withDensity h = h x • Q x) (ν : Measure E) :
    (κ ∘ₘ ν).withDensity h = Q ∘ₘ ν.withDensity h := by
  rw [Measure.withDensity_comp hh]
  apply Measure.ext
  intro B hB
  rw [Measure.bind_apply hB (Kernel.withDensity κ (fun _ y => h y)).aemeasurable,
    Measure.bind_apply hB Q.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hh (Q.measurable_coe hB)]
  apply lintegral_congr
  intro x
  have hm : Measurable (Function.uncurry (fun (_ : E) y => h y)) := hh.comp measurable_snd
  rw [Kernel.withDensity_apply κ hm, hbalance x,
    Measure.smul_apply, smul_eq_mul]
  rfl

/-- The h-transform on positive-survival states, with zero-survival states made
absorbing. This completion gives a kernel on the whole original state space. -/
noncomputable def completedDoobKernel {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) [IsSFiniteKernel κ] (h : E → ℝ≥0∞) (hh : Measurable h) :
    Kernel E E := by
  classical
  exact Kernel.piecewise (measurableSet_eq_fun hh
    (measurable_const : Measurable (fun (_ : E) => (0 : ℝ≥0∞))))
    Kernel.id (InterlacingDiffusions.weightedKernel κ 1 h h)

theorem completedDoobKernel_apply_of_zero {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) [IsSFiniteKernel κ] {h : E → ℝ≥0∞} (hh : Measurable h)
    {x : E} (hx : h x = 0) : completedDoobKernel κ h hh x = Measure.dirac x := by
  classical
  simp only [completedDoobKernel, Kernel.piecewise_apply, Set.mem_ofPred_eq, hx,
    ite_true, Kernel.id_apply]

theorem completedDoobKernel_apply_of_ne_zero {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) [IsSFiniteKernel κ] {h : E → ℝ≥0∞} (hh : Measurable h)
    {x : E} (hx : h x ≠ 0) :
    completedDoobKernel κ h hh x = (κ x).withDensity (fun y => h y / h x) := by
  classical
  simp only [completedDoobKernel, Kernel.piecewise_apply, Set.mem_ofPred_eq, hx, ite_false]
  rw [InterlacingDiffusions.weightedKernel,
    Kernel.withDensity_apply _ (InterlacingDiffusions.measurable_weight hh hh 1)]
  simp only [one_mul]

theorem completedDoobKernel_isMarkov {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) [IsSFiniteKernel κ] {h : E → ℝ≥0∞} (hh : Measurable h)
    (hfinite : ∀ x, h x ≠ ∞) (hharmonic : ∀ x, ∫⁻ y, h y ∂κ x = h x) :
    IsMarkovKernel (completedDoobKernel κ h hh) := by
  classical
  constructor
  intro x
  constructor
  by_cases hx : h x = 0
  · rw [completedDoobKernel_apply_of_zero κ hh hx]
    simp
  · simp only [completedDoobKernel, Kernel.piecewise_apply, Set.mem_ofPred_eq, hx, ite_false]
    rw [InterlacingDiffusions.weightedKernel_apply_univ κ 1 hh hh x, hharmonic x,
      one_mul, ENNReal.div_self hx (hfinite x)]

theorem completedDoobKernel_balance {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) [IsSFiniteKernel κ] {h : E → ℝ≥0∞} (hh : Measurable h)
    (hfinite : ∀ x, h x ≠ ∞) (hharmonic : ∀ x, ∫⁻ y, h y ∂κ x = h x) (x : E) :
    (κ x).withDensity h = h x • completedDoobKernel κ h hh x := by
  by_cases hx : h x = 0
  · rw [hx, zero_smul]
    apply Measure.measure_univ_eq_zero.mp
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hharmonic x, hx]
  · rw [completedDoobKernel_apply_of_ne_zero κ hh hx]
    apply Measure.ext
    intro B hB
    rw [Measure.smul_apply, withDensity_apply _ hB, withDensity_apply _ hB, smul_eq_mul,
      ← lintegral_const_mul _ (hh.div_const (h x))]
    apply lintegral_congr
    intro y
    simp only [div_eq_mul_inv]
    rw [show h x * (h y * (h x)⁻¹) = h y * (h x * (h x)⁻¹) by ac_rfl,
      ENNReal.mul_inv_cancel hx (hfinite x), mul_one]

/-- Harmonic killed kernels give a Markov semigroup on the whole state space,
including absorbing completion at zero-survival states. The killed time-zero
kernel need only have the correct h-weighted initial law. -/
noncomputable def completedDoobSemigroup {E : Type*} [MeasurableSpace E]
    (κ : Time → Kernel E E) [∀ t, IsSFiniteKernel (κ t)]
    (h : E → ℝ≥0∞) (hh : Measurable h) (hfinite : ∀ x, h x ≠ ∞)
    (hharmonic : ∀ t x, ∫⁻ y, h y ∂κ t x = h x)
    (hzero : ∀ x, (κ 0 x).withDensity h = h x • Measure.dirac x)
    (hadd : ∀ s t, κ (s + t) = (κ t).comp (κ s)) : MarkovSemigroup E where
  kernel t := completedDoobKernel (κ t) h hh
  isMarkov t := completedDoobKernel_isMarkov (κ t) hh hfinite (hharmonic t)
  zero := by
    apply Kernel.ext
    intro x
    by_cases hx : h x = 0
    · simpa only [Kernel.id_apply] using completedDoobKernel_apply_of_zero (κ 0) hh hx
    · have heq := (completedDoobKernel_balance (κ 0) hh hfinite (hharmonic 0) x).symm.trans
        (hzero x)
      have hc := congrArg (fun μ : Measure E => (h x)⁻¹ • μ) heq
      simpa only [smul_smul, ENNReal.inv_mul_cancel hx (hfinite x), one_smul,
        Kernel.id_apply] using hc
  add s t := by
    let : ∀ u, IsMarkovKernel (completedDoobKernel (κ u) h hh) :=
      fun u => completedDoobKernel_isMarkov (κ u) hh hfinite (hharmonic u)
    apply Kernel.ext
    intro x
    by_cases hx : h x = 0
    · rw [completedDoobKernel_apply_of_zero (κ (s + t)) hh hx, Kernel.comp_apply,
        completedDoobKernel_apply_of_zero (κ s) hh hx]
      simpa only [Measure.dirac_bind (Kernel.measurable _)] using
        (completedDoobKernel_apply_of_zero (κ t) hh hx).symm
    · have heq : h x • completedDoobKernel (κ (s + t)) h hh x =
          h x • ((completedDoobKernel (κ t) h hh).comp
            (completedDoobKernel (κ s) h hh)) x := by
        rw [← completedDoobKernel_balance (κ (s + t)) hh hfinite (hharmonic (s + t)) x,
          hadd s t, Kernel.comp_apply,
          withDensity_comp_of_kernel_balance (κ t) (completedDoobKernel (κ t) h hh) h hh
            (completedDoobKernel_balance (κ t) hh hfinite (hharmonic t)),
          completedDoobKernel_balance (κ s) hh hfinite (hharmonic s) x,
          Measure.comp_smul]
        rfl
      have hc := congrArg (fun μ : Measure E => (h x)⁻¹ • μ) heq
      simpa only [smul_smul, ENNReal.inv_mul_cancel hx (hfinite x), one_smul] using hc

/-- A candidate semigroup satisfying the unconditioned killed-kernel balance
has the claimed full deterministic-history law under eternal-survival conditioning.
No conditioned Markov property occurs among the hypotheses. -/
theorem HasDeterministicPathRestart.conditioned_future_transition {n : ℕ}
    {P : Measure (EnsemblePath n)} {K : Kernel (Row n) (EnsemblePath n)}
    [IsSFiniteKernel K] (hRestart : HasDeterministicPathRestart P K)
    {I : Set ℝ} (hI : IsOpen I) (Q : Time → Kernel (Row n) (Row n))
    (hbalance : ∀ t x, (chamberKilledKernel K I t x).withDensity (survivalProbability K I) =
      survivalProbability K I x • Q t x)
    (s t : Time) {A : Set (EnsemblePath n)}
    (hA : MeasurableSet[naturalPast observe s] A) :
    ((ProbabilityTheory.cond P (noCollision I)).restrict A).map (observe (s + t)) =
      Q t ∘ₘ ((ProbabilityTheory.cond P (noCollision I)).restrict A).map (observe s) := by
  rw [hRestart.conditioned_future_row_law hI s t hA,
    hRestart.conditioned_history_row_law hI s hA, Measure.comp_smul]
  congr 1
  exact withDensity_comp_of_kernel_balance _ _ _ (measurable_survivalProbability K hI)
    (hbalance t) _

theorem hasMarkovLaw_conditioned_of_pathRestart {n : ℕ}
    (P : Measure (EnsemblePath n)) [IsFiniteMeasure P]
    (K : Kernel (Row n) (EnsemblePath n)) [IsSFiniteKernel K]
    (hRestart : HasDeterministicPathRestart P K) {I : Set ℝ} (hI : IsOpen I)
    (hpos : P (noCollision I) ≠ 0) (Q : MarkovSemigroup (Row n))
    (hbalance : ∀ t x, (chamberKilledKernel K I t x).withDensity (survivalProbability K I) =
      survivalProbability K I x • Q.kernel t x) :
    HasMarkovLaw (ProbabilityTheory.cond P (noCollision I)) observe Q := by
  refine ⟨ProbabilityTheory.cond_isProbabilityMeasure hpos, measurable_observe, ?_⟩
  intro s t A B hA hB
  have h := congrArg (fun μ : Measure (Row n) => μ B)
    (hRestart.conditioned_future_transition hI Q.kernel hbalance s t hA)
  rw [Measure.map_apply (measurable_observe (s + t)) hB,
    Measure.restrict_apply ((measurable_observe (s + t)) hB),
    Measure.bind_apply hB (Q.kernel t).aemeasurable,
    lintegral_map ((Q.kernel t).measurable_coe hB) (measurable_observe s)] at h
  simpa only [Set.inter_comm] using h

theorem chamberKilledKernel_add_of_pathRestart {n : ℕ}
    (K : Kernel (Row n) (EnsemblePath n)) [IsSFiniteKernel K]
    {I : Set ℝ} (hI : IsOpen I)
    (hRestart : ∀ x, HasDeterministicPathRestart (K x) K) (s t : Time) :
    chamberKilledKernel K I (s + t) =
      (chamberKilledKernel K I t).comp (chamberKilledKernel K I s) := by
  apply Kernel.ext
  intro x
  simpa only [Set.univ_inter, chamberKilledKernel_apply K hI, Kernel.comp_apply] using
    (hRestart x).killed_row_transition hI s t MeasurableSet.univ

theorem chamberKilledKernel_zero_balance_of_pathRestart {n : ℕ}
    (K : Kernel (Row n) (EnsemblePath n)) [IsSFiniteKernel K]
    {I : Set ℝ} (hI : IsOpen I) (x : Row n)
    (hRestart : HasDeterministicPathRestart (K x) K)
    (hstart : ∀ᵐ w ∂K x, observe 0 w = x) :
    (chamberKilledKernel K I 0 x).withDensity (survivalProbability K I) =
      survivalProbability K I x • Measure.dirac x := by
  have hrow : ((K x).restrict (noCollision I)).map (observe 0) =
      (chamberKilledKernel K I 0 x).withDensity (survivalProbability K I) := by
    simpa only [Set.univ_inter, chamberKilledKernel_apply K hI] using
      hRestart.noCollision_row_law hI 0 MeasurableSet.univ
  rw [← hrow, Measure.map_congr (ae_restrict_of_ae hstart), Measure.map_const,
    Measure.restrict_apply_univ]
  rfl

/-- The abstract Proposition 3.5 semigroup obtained from a measurable probability
kernel of continuous base paths, its deterministic restart, and its actual initial state.
The named restart property is discharged below using the common row semigroup. -/
noncomputable def conditionedRestartSemigroup {n : ℕ}
    (K : Kernel (Row n) (EnsemblePath n)) [IsMarkovKernel K]
    {I : Set ℝ} (hI : IsOpen I)
    (hRestart : ∀ x, HasDeterministicPathRestart (K x) K)
    (hstart : ∀ x, ∀ᵐ w ∂K x, observe 0 w = x) : MarkovSemigroup (Row n) :=
  completedDoobSemigroup (chamberKilledKernel K I) (survivalProbability K I)
    (measurable_survivalProbability K hI)
    (fun x => measure_ne_top (K x) (noCollision I))
    (fun t x => survivalProbability_harmonic_of_pathRestart K hI x (hRestart x) t)
    (fun x => chamberKilledKernel_zero_balance_of_pathRestart K hI x (hRestart x) (hstart x))
    (chamberKilledKernel_add_of_pathRestart K hI hRestart)

theorem conditionedRestartSemigroup_kernel_of_ne_zero {n : ℕ}
    (K : Kernel (Row n) (EnsemblePath n)) [IsMarkovKernel K]
    {I : Set ℝ} (hI : IsOpen I)
    (hRestart : ∀ x, HasDeterministicPathRestart (K x) K)
    (hstart : ∀ x, ∀ᵐ w ∂K x, observe 0 w = x)
    (t : Time) {x : Row n} (hx : survivalProbability K I x ≠ 0) :
    (conditionedRestartSemigroup K hI hRestart hstart).kernel t x =
      (chamberKilledKernel K I t x).withDensity
        (fun y => survivalProbability K I y / survivalProbability K I x) :=
  completedDoobKernel_apply_of_ne_zero (chamberKilledKernel K I t)
    (measurable_survivalProbability K hI) hx

/-- The conditioned continuous row process is Markov in the entire original
deterministic observation history, with the semigroup constructed above. -/
theorem hasMarkovLaw_conditionedRestart {n : ℕ}
    (K : Kernel (Row n) (EnsemblePath n)) [IsMarkovKernel K]
    {I : Set ℝ} (hI : IsOpen I)
    (hRestart : ∀ x, HasDeterministicPathRestart (K x) K)
    (hstart : ∀ x, ∀ᵐ w ∂K x, observe 0 w = x)
    (x : Row n) (hx : survivalProbability K I x ≠ 0) :
    HasMarkovLaw (ProbabilityTheory.cond (K x) (noCollision I)) observe
      (conditionedRestartSemigroup K hI hRestart hstart) := by
  apply hasMarkovLaw_conditioned_of_pathRestart (K x) K (hRestart x) hI hx
  intro t y
  exact completedDoobKernel_balance (chamberKilledKernel K I t)
    (measurable_survivalProbability K hI) (fun z => measure_ne_top (K z) (noCollision I))
    (fun z => survivalProbability_harmonic_of_pathRestart K hI z (hRestart z) t) y

/-- A homogeneous semigroup as an ordered two-time transition family. -/
def MarkovSemigroup.transitionFamily {E : Type*} [MeasurableSpace E]
    (Q : MarkovSemigroup E) : InterlacingDiffusions.MarkovTransitionFamily E where
  kernel s t := Q.kernel (t - s)
  markov _ _ := Q.isMarkov _
  identity _ := by simp only [tsub_self, Q.zero]
  composition s t u hst htu := by
    rw [← Q.add, add_comm, tsub_add_tsub_cancel htu hst]

private def ensembleHistory {n : ℕ} :
    Filtration Time (inferInstance : MeasurableSpace (EnsemblePath n)) :=
  ⟨naturalPast observe, fun _ _ h => naturalPast_observe_mono h, naturalPast_observe_le⟩

private def shiftedEnsembleHistory {n : ℕ} (s : Time) :
    Filtration Time (inferInstance : MeasurableSpace (EnsemblePath n)) :=
  ⟨fun t => naturalPast observe (s + t),
    fun _ _ h => naturalPast_observe_mono (add_le_add le_rfl h),
    fun t => naturalPast_observe_le (s + t)⟩

theorem markovFDD_of_hasMarkovLaw {n : ℕ} (P : Measure (EnsemblePath n))
    (Q : MarkovSemigroup (Row n)) (hP : HasMarkovLaw P observe Q) :
    InterlacingDiffusions.HasMarkovFiniteDimensionalLaws P observe (P.map (observe 0))
      Q.transitionFamily := by
  apply InterlacingDiffusions.hasMarkovFiniteDimensionalLaws_of_earlier_event
    P _ Q.transitionFamily ensembleHistory observe
    (fun _ => measurable_observe_naturalPast le_rfl) rfl
  intro s t hst A hA
  exact hP.restrict_map_eq_bind hst A hA

theorem shifted_markovFDD_on_history_event {n : ℕ} (P : Measure (EnsemblePath n))
    (Q : MarkovSemigroup (Row n)) (hP : HasMarkovLaw P observe Q)
    (s : Time) {A : Set (EnsemblePath n)}
    (hA : MeasurableSet[naturalPast observe s] A) :
    InterlacingDiffusions.HasMarkovFiniteDimensionalLaws (P.restrict A)
      (fun t => observe (s + t)) ((P.restrict A).map (observe s)) Q.transitionFamily := by
  apply InterlacingDiffusions.hasMarkovFiniteDimensionalLaws_of_earlier_event
    (P.restrict A) _ Q.transitionFamily (shiftedEnsembleHistory s)
    (fun t => observe (s + t)) (fun _ => measurable_observe_naturalPast le_rfl)
    (by simp only [add_zero])
  intro u v huv B hB
  have hmB : MeasurableSet B := naturalPast_observe_le (s + u) B hB
  rw [Measure.restrict_restrict hmB]
  have hAB : MeasurableSet[naturalPast observe (s + u)] (B ∩ A) :=
    hB.inter (naturalPast_observe_mono (show s ≤ s + u from le_add_of_nonneg_right bot_le) A hA)
  simpa only [MarkovSemigroup.transitionFamily, add_tsub_add_eq_tsub_left] using
    hP.restrict_map_eq_bind (add_le_add le_rfl huv) (B ∩ A) hAB

/-- Mixtures of actual path laws retain their common row transition family. -/
theorem markovFDD_comp_pathKernel {n : ℕ}
    (K : Kernel (Row n) (EnsemblePath n)) (Q : MarkovSemigroup (Row n))
    (hFDD : ∀ x, InterlacingDiffusions.HasMarkovFiniteDimensionalLaws (K x) observe
      (Measure.dirac x) Q.transitionFamily) (ν : Measure (Row n)) :
    InterlacingDiffusions.HasMarkovFiniteDimensionalLaws (K ∘ₘ ν) observe ν
      Q.transitionFamily := by
  intro ts hts t ht U hU
  let D := InterlacingDiffusions.markovCylinder (observe (n := n)) ts U
  have hD : MeasurableSet D :=
    InterlacingDiffusions.measurableSet_markovCylinder observe measurable_observe ts U hU
  let L := InterlacingDiffusions.markovFiniteObservationKernel Q.transitionFamily
    (fun r => (U r).indicator (fun _ => (1 : ℝ≥0))) ts t
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply (measurable_observe t) hB,
    Measure.restrict_apply ((measurable_observe t) hB),
    Measure.bind_apply (((measurable_observe t) hB).inter hD) K.aemeasurable,
    Measure.bind_apply hB L.aemeasurable]
  apply lintegral_congr
  intro x
  have h := congrArg (fun μ : Measure (Row n) => μ B) (hFDD x ts hts t ht U hU)
  rw [Measure.map_apply (measurable_observe t) hB,
    Measure.restrict_apply ((measurable_observe t) hB), Measure.dirac_bind L.measurable x] at h
  exact h

private theorem finiteBox_preimage_eq_markovCylinder {Ω E : Type*}
    (X : Time → Ω → E) (J : Finset Time) (U : J → Set E) (V : Time → Set E)
    (hV : ∀ r : J, V r.val = U r) :
    (fun ω => J.restrict (X · ω)) ⁻¹' (Set.univ.pi U) =
      InterlacingDiffusions.markovCylinder X (J.sort (· ≤ ·)) V := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_univ_pi, Finset.restrict_def,
    InterlacingDiffusions.markovCylinder, Set.mem_ofPred_eq, Finset.mem_sort]
  exact ⟨fun h r hr => (hV ⟨r, hr⟩).symm ▸ h ⟨r, hr⟩,
    fun h r => hV r ▸ h r.val r.property⟩

/-- Finite-measure version of the pinned common-Markov finite-observation
argument, needed because a history restriction has mass smaller than one. -/
theorem finite_observations_eq_of_common_markovFDD {Ω Ξ E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace E]
    (P : Measure Ω) [IsFiniteMeasure P] (R : Measure Ξ) [IsFiniteMeasure R]
    (X : Time → Ω → E) (Y : Time → Ξ → E)
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (ν : Measure E) (Q : InterlacingDiffusions.MarkovTransitionFamily E)
    (hPX : InterlacingDiffusions.HasMarkovFiniteDimensionalLaws P X ν Q)
    (hRY : InterlacingDiffusions.HasMarkovFiniteDimensionalLaws R Y ν Q)
    (J : Finset Time) :
    P.map (fun ω => J.restrict (X · ω)) = R.map (fun ω => J.restrict (Y · ω)) := by
  classical
  let ts := J.sort (· ≤ ·)
  let t := J.sup id
  have hts : ts.Pairwise (· ≤ ·) := J.pairwise_sort _
  have hbefore (r : Time) (hr : r ∈ ts) : r ≤ t :=
    Finset.le_sup (f := id) (by simpa only [ts, Finset.mem_sort] using hr)
  have hmX : Measurable (fun ω => J.restrict (X · ω)) := Measurable.of_eval fun r => hX r.val
  have hmY : Measurable (fun ω => J.restrict (Y · ω)) := Measurable.of_eval fun r => hY r.val
  apply ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi
  · intro B hB
    obtain ⟨U, hU, rfl⟩ := hB
    have hUm (r : J) : MeasurableSet (U r) := hU r (Set.mem_univ _)
    let V (r : Time) : Set E := if hr : r ∈ J then U ⟨r, hr⟩ else Set.univ
    have hVm (r : Time) : MeasurableSet (V r) := by
      by_cases hr : r ∈ J
      · simpa only [V, dite_eq_left hr] using hUm ⟨r, hr⟩
      · simp only [V, dite_eq_right hr, MeasurableSet.univ]
    have hV (r : J) : V r.val = U r := by simp only [V, dite_eq_left r.property]
    rw [Measure.map_apply hmX (MeasurableSet.univ_pi hUm),
      Measure.map_apply hmY (MeasurableSet.univ_pi hUm),
      finiteBox_preimage_eq_markovCylinder X J U V hV,
      finiteBox_preimage_eq_markovCylinder Y J U V hV]
    have heq := (hPX ts hts t hbefore V hVm).trans (hRY ts hts t hbefore V hVm).symm
    have hmass := congrArg (fun μ : Measure E => μ Set.univ) heq
    simpa only [Measure.map_apply (hX t) MeasurableSet.univ,
      Measure.map_apply (hY t) MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ] using hmass
  · have hmass := congrArg (fun μ : Measure E => μ Set.univ)
      (hPX.initial.trans hRY.initial.symm)
    simp only [Measure.map_apply (hX 0) MeasurableSet.univ,
      Measure.map_apply (hY 0) MeasurableSet.univ, Set.preimage_univ] at hmass
    simpa only [Measure.map_apply hmX MeasurableSet.univ,
      Measure.map_apply hmY MeasurableSet.univ, Set.preimage_univ] using hmass




theorem hasDeterministicPathRestart_of_common_markovLaw {n : ℕ}
    (P : Measure (EnsemblePath n)) (K : Kernel (Row n) (EnsemblePath n)) [IsMarkovKernel K]
    (Q : MarkovSemigroup (Row n)) (hP : HasMarkovLaw P observe Q)
    (hK : ∀ x, HasMarkovLaw (K x) observe Q)
    (hstart : ∀ x, ∀ᵐ w ∂K x, observe 0 w = x) : HasDeterministicPathRestart P K := by
  let : IsProbabilityMeasure P := hP.1
  have hFDD (x : Row n) : InterlacingDiffusions.HasMarkovFiniteDimensionalLaws (K x) observe
      (Measure.dirac x) Q.transitionFamily := by
    have h := markovFDD_of_hasMarkovLaw (K x) Q (hK x)
    have hi : (K x).map (observe 0) = Measure.dirac x := by
      rw [Measure.map_congr (hstart x), Measure.map_const, measure_univ, one_smul]
    rwa [hi] at h
  intro s A hA
  let ν := (P.restrict A).map (observe s)
  let R := K ∘ₘ ν
  apply ensembleMeasure_eq_of_finite_observations
  intro J
  have hm : Measurable (fun w : EnsemblePath n => J.restrict (observe · w)) :=
    Measurable.of_eval fun r => measurable_observe r.val
  rw [Measure.map_map hm (measurable_shiftEnsemble s)]
  have hleft := shifted_markovFDD_on_history_event P Q hP s hA
  have hright := markovFDD_comp_pathKernel K Q hFDD ν
  simpa only [Function.comp_def, observe_shiftEnsemble] using
    finite_observations_eq_of_common_markovFDD (P.restrict A) R
      (fun t => observe (s + t)) observe (fun t => measurable_observe (s + t))
      measurable_observe ν Q.transitionFamily hleft hright J

/-- Abstract Proposition 3.5 for a measurable family of base continuous path laws.
The conditioned Markov property and the survival-ratio kernel are both conclusions. -/
theorem exists_conditionedSemigroup_of_common_markovLaw {n : ℕ}
    (K : Kernel (Row n) (EnsemblePath n)) [IsMarkovKernel K]
    (Q : MarkovSemigroup (Row n)) (hK : ∀ x, HasMarkovLaw (K x) observe Q)
    (hstart : ∀ x, ∀ᵐ w ∂K x, observe 0 w = x) {I : Set ℝ} (hI : IsOpen I) :
    ∃ Qc : MarkovSemigroup (Row n),
      (∀ x, survivalProbability K I x ≠ 0 →
        HasMarkovLaw (ProbabilityTheory.cond (K x) (noCollision I)) observe Qc) ∧
      ∀ t x, survivalProbability K I x ≠ 0 →
        Qc.kernel t x = (chamberKilledKernel K I t x).withDensity
          (fun y => survivalProbability K I y / survivalProbability K I x) := by
  have hr (x : Row n) : HasDeterministicPathRestart (K x) K :=
    hasDeterministicPathRestart_of_common_markovLaw (K x) K Q (hK x) hK hstart
  refine ⟨conditionedRestartSemigroup K hI hr hstart, ?_, ?_⟩
  · exact fun x hx => hasMarkovLaw_conditionedRestart K hI hr hstart x hx
  · exact fun t _ hx => conditionedRestartSemigroup_kernel_of_ne_zero K hI hr hstart t hx

end MatrixBMDrift
