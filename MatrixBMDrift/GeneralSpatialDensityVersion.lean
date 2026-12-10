module

public import MatrixBMDrift.GeneralSpatialStrictStart
public import MatrixBMDrift.Section4GeneralKilledDual

/-! Positive-time spatial correlations only need measurable density sections
at a fixed start. Such representatives come directly from the actual
rate-zero transition density and preserve all finite-rate inputs. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory InfiniteDyson
open scoped ENNReal

namespace MatrixBMDrift.AppendixB

/-- The zero-rate law supplies a Borel version of every positive-time
density section. The choice is made once for all starts and times. -/
theorem exists_spatialBaseDensityVersion (D : DiffusionFamily) (h0 : D.IsAdmissibleAt 0) :
    ∃ p : Time → ℝ → ℝ → ℝ, (∀ t x, Measurable (p t x)) ∧
      ∀ t x, 0 < t → x ∈ D.interval → D.p t x =ᵐ[volume.restrict D.interval] p t x := by
  classical
  obtain ⟨c,hc,hφ⟩ := h0.1 rfl
  have hm (t : Time) (x : ℝ) (ht : 0 < t) (hx : x ∈ D.interval) :
      AEMeasurable (D.p t x) (volume.restrict D.interval) := by
    have hd := (h0.2.2.2 x hx).2.2.2 t ht
    apply hd.1.congr
    filter_upwards [ae_restrict_mem D.isOpen_interval.measurableSet] with y hy
    simp [hφ x hx,hφ y hy,hc.ne']
  let p (t : Time) (x : ℝ) := if h : 0 < t ∧ x ∈ D.interval then (hm t x h.1 h.2).mk (D.p t x)
    else fun _ => 0
  refine ⟨p,?_,?_⟩
  · intro t x
    unfold p
    split_ifs
    · exact AEMeasurable.measurable_mk _
    · exact measurable_const
  · intro t x ht hx
    simp only [p,dite_eq_left (And.intro ht hx)]
    exact (hm t x ht hx).ae_eq_mk

private theorem replaceSpatialBaseDensity_admissibleAt {D : DiffusionFamily} {r : ℝ}
    (h : D.IsAdmissibleAt r) (p : Time → ℝ → ℝ → ℝ)
    (hp : ∀ t x, 0 < t → x ∈ D.interval → D.p t x =ᵐ[volume.restrict D.interval] p t x) :
    ({D with p := p} : DiffusionFamily).IsAdmissibleAt r := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro x hx
  have hs := h.2.2.2 x hx
  refine ⟨hs.1,hs.2.1,hs.2.2.1,fun t ht => ?_⟩
  apply (hs.2.2.2 t ht).congr_ae
  filter_upwards [hp t x ht hx] with y hy
  rw [hy]

namespace GeneralSpatialDiffusionData

/-- Replacing the scalar density by a spatial version preserves
all actual coefficient, path and kernel data. -/
theorem replaceBaseDensity {n : ℕ} {D : DiffusionFamily} {rate : Row n}
    (H : GeneralSpatialDiffusionData D rate) (p : Time → ℝ → ℝ → ℝ)
    (hp : ∀ t x, 0 < t → x ∈ D.interval → D.p t x =ᵐ[volume.restrict D.interval] p t x) :
    GeneralSpatialDiffusionData ({D with p := p} : DiffusionFamily) rate where
  interval := H.interval
  smooth := H.smooth
  zero := replaceSpatialBaseDensity_admissibleAt H.zero p hp
  entrance := H.entrance
  strict := H.strict
  nonnegative := H.nonnegative
  admissible i := replaceSpatialBaseDensity_admissibleAt (H.admissible i) p hp

/-- Fixed-start terminal functions are measurable for the chosen density
sections and the actual smooth positive eigenfunction. -/
theorem terminalTest_measurable_of_sections {j : ℕ} {D : DiffusionFamily} {rate : Row (j+1)}
    (H : GeneralSpatialDiffusionData D rate) (t : Time) (start : Chamber (j+1))
    (hp : ∀ i, Measurable (D.p t (start.val i))) (k : Fin (j+1)) :
    Measurable (generalSpatialTerminalTest D rate t start k) := by
  let r := rate (Fin.last j)
  have hψ := H.eigenfunction_continuousOn (H.nonnegative (Fin.last j)) (H.admissible (Fin.last j))
  have hG : Measurable (spatialPropagation_positiveExtension (D.eigenfunction r)) :=
    spatialPropagation_positiveExtension_measurable hψ
  have he : generalSpatialTerminalTest D rate t start k =
      fun y => D.p t (start.val k) y * spatialPropagation_positiveExtension (D.eigenfunction r) y := by
    funext y
    by_cases hy : 0 < y <;> simp [generalSpatialTerminalTest,spatialPropagation_positiveExtension,hy,r]
  rw [he]
  exact (hp k).mul hG

/-- Appendix B for the actual general Section-4 array with deterministic
strict top start. A single family of measurable base-density sections gives
the physical kernel at every positive horizon and correlation order. -/
theorem exists_expectedFactorialMeasure_strictStart_supplied
    {j : ℕ} {D : DiffusionFamily} {rate : Row (j+1)} (H : GeneralSpatialDiffusionData D rate)
    {Ω : Type*} [MeasurableSpace Ω]
    (hYW : ∀ i, let b := wideDrift D.a D.b (D.eigenfunction (rate i))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z))
    (P : Measure Ω) (X W LP UP : Time → Ω → HalfArray (j+1)) (start : Chamber (j+1))
    (hInit : P.map (X 0) = gibbsLaw (by omega) D.a D.b D.eigenfunction rate (Measure.dirac start.val))
    (hRef : IsReflectedHalfArray P X W LP UP D.a (levelDrift D.a D.b D.eigenfunction rate)) :
    ∃ p : Time → ℝ → ℝ → ℝ,
      (∀ t x, Measurable (p t x)) ∧
      (∀ t x, 0 < t → x ∈ D.interval → D.p t x =ᵐ[volume.restrict D.interval] p t x) ∧
      ∀ (t : Time), 0 < t → ∀ k : ℕ,
        let J := arrayLevelMarks (j+1)
        let K := generalDiffusionSpatialMarkedKernel ({D with p := p} : DiffusionFamily) rate t start
        (∀ᵐ u ∂spaceTimeReference J k, 0 ≤ markedKernelDeterminant K u) ∧
        InfiniteDyson.expectedFactorialMeasure (arrayConfigurationLaw (P.map (X t))
          (arrayLevelMarksEquiv (j+1))) J k =
        (spaceTimeReference J k).withDensity (fun u => ENNReal.ofReal (markedKernelDeterminant K u)) := by
  obtain ⟨p,hp,hpe⟩ := exists_spatialBaseDensityVersion D H.zero
  obtain ⟨dualP,hdual⟩ := H.smooth.exists_section4GeneralKilledDualDensities H.interval H.entrance
    rate H.nonnegative H.admissible (fun i => (hYW i).1)
  have H' := H.replaceBaseDensity p hpe
  refine ⟨p,hp,hpe,fun t ht k => ?_⟩
  exact H'.expectedFactorialMeasure_strictStart_supplied hYW dualP hdual P X W LP UP start hInit hRef t ht
    (fun i => H'.terminalTest_measurable_of_sections t start (fun j => hp t (start.val j)) i) k

end GeneralSpatialDiffusionData
end MatrixBMDrift.AppendixB
