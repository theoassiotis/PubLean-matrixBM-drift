module

public import MatrixBMDrift.AppendixBMixedTimeTheorem
public import InfiniteDyson.FiniteGridFactorialAssembly
public import Mathlib.Data.Finset.Sort

/-! One configuration law and one kernel on every finite positive-time grid. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory InfiniteDyson
open scoped BigOperators ENNReal NNReal

namespace MatrixBMDrift.AppendixB

/-- The configuration at every actual time is the counting measure of the
continuous conditioned coordinates at that time. -/
def observedConfigurationLaw {n : ℕ} (P : Measure (EnsemblePath n)) : ConfigurationLaw :=
  P.map (fun w t => Configuration.ofTuple (observe t.toNNReal w))

theorem measurable_observedConfigurations {n : ℕ} :
    Measurable (fun w : EnsemblePath n => fun t : ℝ => Configuration.ofTuple (observe t.toNNReal w)) :=
  measurable_pi_iff.mpr fun t =>
    (Configuration.continuous_ofTuple n).measurable.comp (measurable_observe t.toNNReal)

/-- Repeated extension of arbitrary positive increments gives exactly any
prescribed finite set of strictly positive ordered observation times. -/
theorem exists_positive_schedule_of_grid (J : Finset ℝ)
    (hJ : ∀ t ∈ J, 0 < t) :
    ∃ dt : ℕ → Time, (∀ a, 0 < dt a) ∧ observationTimes dt J.card = J := by
  classical
  let θ (i : Fin J.card) : Time := (J.orderIsoOfFin rfl i).val.toNNReal
  have hθpos (i : Fin J.card) : 0 < θ i :=
    Real.toNNReal_pos.mpr (hJ _ (J.orderIsoOfFin rfl i).property)
  have hθmono : StrictMono θ := by
    intro i j hij
    exact (Real.toNNReal_lt_toNNReal_iff (hJ _ (J.orderIsoOfFin rfl j).property)).mpr
      ((J.orderIsoOfFin rfl).strictMono hij)
  let dt (a : ℕ) : Time :=
    if ha : a < J.card then
      θ ⟨a,ha⟩ - (if h : 0 < a then θ ⟨a-1,by omega⟩ else 0)
    else 1
  have hdt (a : ℕ) : 0 < dt a := by
    by_cases ha : a < J.card
    · by_cases h : 0 < a
      · dsimp only [dt]
        rw [dite_eq_left ha, dite_eq_left h]
        exact tsub_pos_of_lt (hθmono (show (⟨a-1,by omega⟩ : Fin J.card) < ⟨a,ha⟩ by
          change a-1<a
          omega))
      · dsimp only [dt]
        rw [dite_eq_left ha, dite_eq_right h, tsub_zero]
        exact hθpos _
    · dsimp only [dt]
      rw [dite_eq_right ha]
      exact zero_lt_one
  have hsum (a : ℕ) (ha : a < J.card) : observationTime dt (a+1) = θ ⟨a,ha⟩ := by
    induction a with
    | zero => simp [observationTime, dt, ha]
    | succ a ih =>
      have ha' : a < J.card := by omega
      rw [observationTime, ih ha']
      dsimp only [dt]
      rw [dite_eq_left ha, dite_eq_left (Nat.succ_pos a)]
      simp only [Nat.succ_sub_one]
      exact add_tsub_cancel_of_le (hθmono.monotone (show (⟨a,ha'⟩ : Fin J.card) ≤ ⟨a+1,ha⟩ by
        exact Nat.le_succ _))
  have hco (i : Fin J.card) : ((θ i) : ℝ) = (J.orderIsoOfFin rfl i).val := by
    exact Real.coe_toNNReal _ (hJ _ (J.orderIsoOfFin rfl i).property).le
  refine ⟨dt,hdt,?_⟩
  ext t
  constructor
  · intro ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    rw [hsum i.val i.isLt, hco]
    exact (J.orderIsoOfFin rfl i).property
  · intro ht
    obtain ⟨i,hi⟩ := (J.orderIsoOfFin rfl).surjective ⟨t,ht⟩
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_univ i, ?_⟩
    rw [hsum i.val i.isLt, hco, hi]

/-- Factorial measures of the one configuration law are exactly the measures
of the finite scheduled carrier on each observed grid. -/
theorem expectedFactorialMeasure_observedConfigurationLaw_eq_timeSlice {n m : ℕ}
    (P : Measure (EnsemblePath n)) (dt : ℕ → Time) (hdt : ∀ a, 0 < dt a) (k : ℕ) :
    let J := observationTimes dt m
    expectedFactorialMeasure (observedConfigurationLaw P) J k =
      expectedFactorialMeasure (timeSliceConfigurationLaw P dt (observationTimeEquiv dt hdt m)) J k := by
  dsimp only
  let J := observationTimes dt m
  let τ := observationTimeEquiv dt hdt m
  have hm : Measurable (fun z : SliceState n m => finiteGridConfigurationPath J (markedRows τ z)) :=
    (measurable_finiteGridConfigurationPath J n).comp (measurable_markedRows τ)
  ext A hA
  have hf : Measurable (fun z : SliceState n m =>
      factorialCount J (finiteGridConfigurationPath J (markedRows τ z)) k A) :=
    (measurable_factorialCount J k hA).comp hm
  rw [expectedFactorialMeasure_apply _ _ _ hA, expectedFactorialMeasure_apply _ _ _ hA,
    observedConfigurationLaw, timeSliceConfigurationLaw,
    lintegral_map (measurable_factorialCount J k hA) measurable_observedConfigurations,
    lintegral_map (measurable_factorialCount J k hA) hm,
    lintegral_map hf (measurable_timeSliceObservation dt m)]
  apply lintegral_congr
  intro w
  apply factorialCount_congr_observations J _ k A
  intro t
  rw [finiteGridConfigurationPath_at]
  unfold markedRows
  rw [rowAt_timeSliceObservation]
  have ht (i : Fin m) : (τ i).val.toNNReal = observationTime dt (i.val+1) := Real.toNNReal_coe
  have he := ht (τ.symm t)
  rw [τ.apply_symm_apply] at he
  rw [he]

/-- For a deterministic strict start, one scalar density version and its
extended kernel give the factorial correlations of the actual configuration
law on every nonempty finite grid of strictly positive observation times. -/
theorem expectedFactorialMeasure_conditionedConfigurations {n : ℕ}
    (D : DiffusionFamily) (rate x : Row n) (hD : D.IsAdmissible)
    (hAO : D.AsymptoticallyOrdered) (hstrict : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hx : x ∈ orderedIn D.interval n) :
    ∃ p : Time → ℝ → ℝ → ℝ,
      (∀ t, Measurable (Function.uncurry (p t))) ∧
      (∀ t u, 0 < t → u ∈ D.interval → D.p t u =ᵐ[volume.restrict D.interval] p t u) ∧
      ∀ (J : Finset ℝ), J.Nonempty → (∀ t ∈ J, 0 < t) → ∀ k,
        let P := cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
        let K := gridExtendedKernel ({ D with p := p } : DiffusionFamily) rate x (J:=J)
        (∀ᵐ z ∂spaceTimeReference J k, 0 ≤ markedKernelDeterminant K z) ∧
          expectedFactorialMeasure (observedConfigurationLaw P) J k =
            (spaceTimeReference J k).withDensity (fun z => ENNReal.ofReal (markedKernelDeterminant K z)) := by
  obtain ⟨p,hp,hae,h⟩ := expectedFactorialMeasure_conditionedTimeSlices_of_admissible D rate x hD
    hAO hstrict hr hx
  refine ⟨p,hp,hae,?_⟩
  intro J hJ hpos k
  obtain ⟨dt,hdt,he⟩ := exists_positive_schedule_of_grid J hpos
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hJ)
  have he' : observationTimes dt (m+1) = J := by simpa only [hm] using he
  rw [← he']
  obtain ⟨hn,hd⟩ := h dt hdt m k
  refine ⟨hn,?_⟩
  exact (expectedFactorialMeasure_observedConfigurationLaw_eq_timeSlice _ dt hdt k).trans hd

end MatrixBMDrift.AppendixB
