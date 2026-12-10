module

public import MatrixBMDrift.AppendixBDeterminantalTimeSlices
public import InfiniteDyson.FiniteGridFactorialMeasure
public import Mathlib.Data.Fintype.CardEmbedding

/-! Actual finite-grid factorial moment measures for the deterministic-start
time slices. This reuses the pinned InfiniteDyson labelled-atom definition and
retains its exact factorial multiplicities. It does not assert that the resulting
marginals are determinants of a common extended kernel. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory InfiniteDyson
open scoped BigOperators ENNReal

namespace MatrixBMDrift.AppendixB

/-- Measurability of every labelled row in the recursive finite history carrier. -/
theorem measurable_rowAt {n : ℕ} (m : ℕ) (a : Fin m) :
    Measurable (fun z : SliceState n m => rowAt m z a) := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
    induction a using Fin.lastCases with
    | last => simpa only [rowAt, Fin.snoc_last] using measurable_snd
    | cast a =>
      simpa only [SliceState, measurableSpace_sliceState, rowAt, Fin.snoc_castSucc, Function.comp_def]
        using (ih a).comp measurable_fst

/-- The literal strictly positive finite set of observed real times. -/
def observationTimes (dt : ℕ → Time) (m : ℕ) : Finset ℝ :=
  Finset.univ.image (fun a : Fin m => (observationTime dt (a.val+1) : ℝ))

/-- Exact chronological bijection to the finite time-mark set. -/
def observationTimeEquiv (dt : ℕ → Time) (hdt : ∀ a, 0 < dt a) (m : ℕ) :
    Fin m ≃ observationTimes dt m :=
  Equiv.ofBijective (fun a => ⟨(observationTime dt (a.val+1) : ℝ),
    Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩) (by
      constructor
      · intro a b hab
        have hreal : (observationTime dt (a.val+1) : ℝ) = (observationTime dt (b.val+1) : ℝ) :=
          congrArg (fun t : observationTimes dt m => t.val) hab
        have ht : observationTime dt (a.val+1) = observationTime dt (b.val+1) := Subtype.ext hreal
        have hv := (observationTime_strictMono dt hdt).injective ht
        exact Fin.ext (Nat.add_right_cancel hv)
      · intro t
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp t.property
        exact ⟨a, Subtype.ext ha⟩)

/-- The observed labelled rows, with real time marks rather than artificial level names. -/
def markedRows {n m : ℕ} {J : Finset ℝ} (τ : Fin m ≃ J) (z : SliceState n m) :
    J → Fin n → ℝ := fun t => rowAt m z (τ.symm t)

theorem measurable_markedRows {n m : ℕ} {J : Finset ℝ} (τ : Fin m ≃ J) :
    Measurable (markedRows (n := n) τ) :=
  measurable_pi_iff.mpr fun t => measurable_rowAt m (τ.symm t)

/-- The actual finite marked point-process law obtained from the labelled path observations. -/
def timeSliceConfigurationLaw {n m : ℕ} (P : Measure (EnsemblePath n))
    (dt : ℕ → Time) {J : Finset ℝ} (τ : Fin m ≃ J) : ConfigurationLaw :=
  (P.map (timeSliceObservation dt m)).map
    (fun z => finiteGridConfigurationPath J (markedRows τ z))

/-- A literal injective choice of labelled time-particle slots. -/
def factorialSlotObservation {n m k : ℕ} {J : Finset ℝ} (τ : Fin m ≃ J)
    (e : Fin k ↪ J × Fin n) (z : SliceState n m) : Fin k → J × ℝ :=
  fun i => ((e i).1, markedRows τ z (e i).1 (e i).2)

theorem measurable_factorialSlotObservation {n m k : ℕ} {J : Finset ℝ}
    (τ : Fin m ≃ J) (e : Fin k ↪ J × Fin n) :
    Measurable (factorialSlotObservation τ e) := by
  apply measurable_pi_iff.mpr
  intro i
  exact measurable_const.prodMk ((measurable_pi_apply (e i).2).comp
    (measurable_rowAt m (τ.symm (e i).1)))

/-- All factorial moment measures are exactly the finite sum of actual labelled
marginal laws. Coincident spatial values retain their separate labels. -/
theorem expectedFactorialMeasure_timeSlices_eq_sum {n m : ℕ}
    (P : Measure (EnsemblePath n)) (dt : ℕ → Time) {J : Finset ℝ} (τ : Fin m ≃ J) (k : ℕ) :
    expectedFactorialMeasure (timeSliceConfigurationLaw P dt τ) J k =
      ∑ e : Fin k ↪ J × Fin n,
        (P.map (timeSliceObservation dt m)).map (factorialSlotObservation τ e) := by
  classical
  apply Measure.ext
  intro A hA
  rw [expectedFactorialMeasure_apply _ _ _ hA]
  unfold timeSliceConfigurationLaw
  have hm : Measurable (fun z : SliceState n m => finiteGridConfigurationPath J (markedRows τ z)) := by
    exact (measurable_finiteGridConfigurationPath J n).comp (measurable_markedRows τ)
  rw [lintegral_map (measurable_factorialCount J k hA) hm]
  simp_rw [factorialCount_finiteGrid_eq_sum]
  rw [lintegral_finsetSum _ (fun e _ => by
    have he : Measurable (fun z : SliceState n m =>
        fun i : Fin k => ((e i).1, markedRows τ z (e i).1 (e i).2)) := by
      apply measurable_pi_iff.mpr
      intro i
      exact measurable_const.prodMk ((measurable_pi_apply (e i).2).comp
        (measurable_rowAt m (τ.symm (e i).1)))
    exact measurable_const.ite (hA.preimage he) measurable_const)]
  rw [Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro e _
  rw [Measure.map_apply (measurable_factorialSlotObservation τ e) hA]
  rw [← lintegral_indicator_one (hA.preimage (measurable_factorialSlotObservation τ e))]
  rfl

/-- The fixed grid has exactly `m*n` labelled particles, so every factorial moment
has the literal falling-factorial total mass. -/
theorem expectedFactorialMeasure_timeSlices_univ {n m : ℕ}
    (P : Measure (EnsemblePath n)) [IsProbabilityMeasure P] (dt : ℕ → Time)
    {J : Finset ℝ} (τ : Fin m ≃ J) (k : ℕ) :
    expectedFactorialMeasure (timeSliceConfigurationLaw P dt τ) J k Set.univ =
      ((m*n).descFactorial k : ℝ≥0∞) := by
  rw [expectedFactorialMeasure_timeSlices_eq_sum, Measure.finsetSum_apply]
  simp only [Measure.map_apply (measurable_factorialSlotObservation τ _) MeasurableSet.univ,
    Set.preimage_univ, measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [Fintype.card_embedding_eq, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hcard : Fintype.card J = m := (Fintype.card_congr τ).symm.trans (Fintype.card_fin m)
  rw [hcard]

/-- Factorial moments above the total fixed grid size vanish as measures. -/
theorem expectedFactorialMeasure_timeSlices_eq_zero_of_lt {n m : ℕ}
    (P : Measure (EnsemblePath n)) [IsProbabilityMeasure P] (dt : ℕ → Time)
    {J : Finset ℝ} (τ : Fin m ≃ J) {k : ℕ} (hk : m*n < k) :
    expectedFactorialMeasure (timeSliceConfigurationLaw P dt τ) J k = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  rw [expectedFactorialMeasure_timeSlices_univ P dt τ k,
    Nat.descFactorial_eq_zero_iff_lt.mpr hk, Nat.cast_zero]

/-- The marked configuration at each scheduled time is precisely the corresponding
actual coordinate configuration of the path law. -/
theorem markedRows_timeSliceObservation {n : ℕ} (dt : ℕ → Time) (hdt : ∀ a, 0 < dt a)
    (m : ℕ) (w : EnsemblePath n) (a : Fin m) :
    markedRows (observationTimeEquiv dt hdt m) (timeSliceObservation dt m w)
      (observationTimeEquiv dt hdt m a) = observe (observationTime dt (a.val+1)) w := by
  simp only [markedRows, Equiv.symm_apply_apply]
  exact rowAt_timeSliceObservation dt m w a

end MatrixBMDrift.AppendixB
