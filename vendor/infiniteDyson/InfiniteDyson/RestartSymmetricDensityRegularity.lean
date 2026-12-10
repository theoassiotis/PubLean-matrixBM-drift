module

public import InfiniteDyson.RestartCriterion
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! Regularity and symmetry cancellation of the actual first density. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace InfiniteDyson
noncomputable section

/-- A continuous determinantal diagonal is pointwise nonnegative, not
merely almost everywhere nonnegative in the factorial specification. -/
theorem Determinantal.diagonal_re_nonneg_of_continuous
    {S : Set ℝ} {P : ConfigurationLaw} {K : CorrelationKernel}
    (h : Determinantal S P K) {t : ℝ} (ht : t ∈ S)
    (hc : Continuous (fun x => (K t x t x).re)) :
    ∀ x, 0 ≤ (K t x t x).re := by
  letI : IsProbabilityMeasure (Measure.count : Measure ({t} : Finset ℝ)) := ⟨by simp⟩
  have hmp : MeasurePreserving
      (fun u : Fin 1 → ({t} : Finset ℝ) × ℝ => (u 0).2)
      (spaceTimeReference {t} 1) volume :=
    measurePreserving_snd.comp
      (measurePreserving_funUnique ((Measure.count : Measure ({t} : Finset ℝ)).prod volume) (Fin 1))
  have hpos : ∀ᵐ u ∂spaceTimeReference {t} 1, 0 ≤ (K t (u 0).2 t (u 0).2).re := by
    filter_upwards [(h.2.2 {t} (by simpa) 1).1] with u hu
    have he : ((u 0).1 : ℝ) = t := Finset.mem_singleton.mp (u 0).1.property
    simpa [correlationDet, he] using hu.2
  have hm : MeasurableSet {x : ℝ | 0 ≤ (K t x t x).re} :=
    measurableSet_le measurable_const hc.measurable
  have hp : ∀ᵐ x ∂volume, 0 ≤ (K t x t x).re := by
    rw [← hmp.map_eq]
    exact (ae_map_iff hmp.measurable.aemeasurable hm).mpr hpos
  have he : (fun x => max 0 (K t x t x).re) = (fun x => (K t x t x).re) :=
    ((continuous_const.max hc).ae_eq_iff_eq volume hc).mp
      (hp.mono fun x hx => max_eq_right hx)
  intro x
  rw [← congrFun he x]
  exact le_max_left _ _

set_option maxHeartbeats 1000000 in
theorem ExtendedInitial.continuous_diagonal_re {b : ℝ} (v : ExtendedInitial b)
    (hb : 0 < b) {t : ℝ} (ht : t ∈ v.times) :
    Continuous (fun x => (extendedKernel v t x t x).re) := by
  let f : ℝ × ℝ → ℂ := fun p => extendedKernel v t p.1 t p.2
  change Continuous (fun x : ℝ => (f (x, x)).re)
  have hc : Continuous f :=
    continuous_extendedKernel_fixed_times hb v ht ht
  have hd : Continuous (fun x : ℝ => (x, x)) := continuous_id.prodMk continuous_id
  have hr : Continuous (fun p : ℝ × ℝ => (f p).re) := Complex.continuous_re.comp hc
  exact hr.comp hd

theorem ExtendedInitial.locallyIntegrable_diagonal_re {b : ℝ} (v : ExtendedInitial b)
    (hb : 0 < b) {t : ℝ} (ht : t ∈ v.times) :
    LocallyIntegrable (fun x => (extendedKernel v t x t x).re) volume :=
  (v.continuous_diagonal_re hb ht).locallyIntegrable

/-- Actual finite and limiting densities in the closed-truncation family
have the regularity required for the source mean-tail estimates. -/
theorem RestartClosedFamily.density_regular
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (F : RestartClosedFamily ξ v) {t : ℝ} (ht : 0 < t) :
    (∀ j, LocallyIntegrable (restartLawDensity F.kernels t j) volume) ∧
      (∀ j x, 0 ≤ restartLawDensity F.kernels t j x) := by
  have hc (j : Option ℕ) : Continuous (restartLawDensity F.kernels t j) := by
    cases j with
    | none =>
      exact v.continuous_diagonal_re hv.1.1 (by rw [hv.times_eq_positive]; exact ht)
    | some n =>
      exact (F.parameter n).continuous_diagonal_re hv.1.1
        (by rw [(F.natural n).times_eq_positive]; exact ht)
  refine ⟨fun j => (hc j).locallyIntegrable, fun j => ?_⟩
  exact (F.determinantal_laws hXi hv j).diagonal_re_nonneg_of_continuous ht (hc j)

end
end InfiniteDyson
