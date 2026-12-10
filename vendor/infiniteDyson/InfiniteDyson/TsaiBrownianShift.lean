module

public import InfiniteDyson.BesselGapParity

/-! The measure-preserving integer shifts on the canonical Brownian path
space and transport from an arbitrary supplied common Brownian space.
These implement the stationarity step in Tsai's Lemma 5.2. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal

namespace InfiniteDyson

noncomputable section

abbrev TsaiBrownianSample := CountableBrownianBasis.Sample

def tsaiBrownianProduct : Measure TsaiBrownianSample :=
  CountableBrownianBasis.productMeasure scalarWienerLaw

instance : IsProbabilityMeasure tsaiBrownianProduct :=
  CountableBrownianBasis.productMeasure_isProbabilityMeasure _

def tsaiBrownianShift (k : ℤ) (ω : TsaiBrownianSample) : TsaiBrownianSample :=
  fun i => ω (i+k)

theorem tsaiBrownianShift_measurePreserving (k : ℤ) :
    MeasurePreserving (tsaiBrownianShift k) tsaiBrownianProduct tsaiBrownianProduct := by
  let μ : ℤ → Measure C(Time, ℝ) := fun _ => scalarWienerLaw
  have hm (i : ℤ) : Measurable (fun ω : TsaiBrownianSample => ω (i+k)) :=
    measurable_pi_apply _
  have hIndep : iIndepFun (fun i (ω : TsaiBrownianSample) => ω i) (Measure.infinitePi μ) :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have hI := hIndep.precomp (g := fun i : ℤ => i+k) (add_left_injective k)
  have hmap := hI.map_fun_eq_infinitePi_map hm
  refine ⟨Measurable.of_eval hm, ?_⟩
  change (Measure.infinitePi μ).map (fun ω i => ω (i+k)) = Measure.infinitePi μ
  rw [hmap]
  exact congrArg Measure.infinitePi (funext fun i => Measure.infinitePi_map_eval μ (i+k))

/-- The law of a scalar continuous Brownian path agrees with the canonical
law on a possibly different probability space. -/
private theorem map_eq_scalarWienerLaw_of_brownianPath {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → C(Time,ℝ)} (hU : Measurable U)
    (hB : IsBrownianReal (fun t ω => U ω t) P) : P.map U = scalarWienerLaw := by
  have hID : IdentDistrib U id P scalarWienerLaw := by
    apply identDistrib_continuousMap_of_eval hU measurable_id
    have hX : Measurable (fun ω t => U ω t) := Measurable.of_eval fun t =>
      (ContinuousMap.measurable_eval t).comp hU
    have hY : Measurable (fun (ω : C(Time, ℝ)) t => ω t) :=
      Measurable.of_eval fun t => ContinuousMap.measurable_eval t
    refine ⟨hX.aemeasurable,hY.aemeasurable,?_⟩
    have hEq (I : Finset Time) :
        P.map (fun ω => I.restrict (U ω : Time → ℝ)) =
          scalarWienerLaw.map (fun ω : C(Time, ℝ) => I.restrict (ω : Time → ℝ)) :=
      ((hB.hasLaw I).identDistrib (scalarWienerLaw_isBrownianReal.hasLaw I)).map_eq
    have hproj := isProjectiveLimit_map (P := P) (X := fun t ω => U ω t) hX.aemeasurable
    simp_rw [hEq] at hproj
    exact hproj.unique (isProjectiveLimit_map (P := scalarWienerLaw)
      (X := fun t (ω : C(Time, ℝ)) => ω t) hY.aemeasurable)
  simpa only [Measure.map_id] using hID.map_eq

/-- Brownian coordinate processes on any supplied space can be packaged as
continuous paths in a measure-preserving map, with simultaneous agreement. -/
theorem BrownianFamily.exists_tsaiBrownianSample
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B) :
    ∃ U : Ω → TsaiBrownianSample, MeasurePreserving U P tsaiBrownianProduct ∧
      ∀ᵐ ω ∂P, ∀ i t, U ω i t = B i t ω := by
  classical
  have hex (i : ℤ) := exists_measurable_continuousMap_version (B i)
    (fun t => ((hB.stronglyAdapted i t).measurable.mono (F.le t) le_rfl)) (hB.1 i).1.cont
  choose U hUm hUeq using hex
  have hUi : iIndepFun U P := iIndepFun_continuousMap_iff.mpr
    (hB.2.1.process_congr (fun i t => (hUeq i).mono (fun ω hω => (hω t).symm)))
  have hUB (i : ℤ) : IsBrownianReal (fun t ω => U i ω t) P :=
    ⟨(hB.1 i).1.toIsPreBrownianReal.congr
      (fun t => (hUeq i).mono (fun ω hω => (hω t).symm)),
      Eventually.of_forall (fun ω => (U i ω).continuous)⟩
  refine ⟨fun ω i => U i ω, ⟨Measurable.of_eval hUm, ?_⟩, ae_all_iff.mpr hUeq⟩
  rw [hUi.map_fun_eq_infinitePi_map hUm]
  exact congrArg Measure.infinitePi (funext fun i =>
    map_eq_scalarWienerLaw_of_brownianPath (hUm i) (hUB i))

end
end InfiniteDyson
