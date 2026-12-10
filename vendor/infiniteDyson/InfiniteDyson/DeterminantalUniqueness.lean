module

public import InfiniteDyson.ConfigurationVoidDetermination
public import InfiniteDyson.ConfigurationSimple






@[expose] public section

open MeasureTheory MeasurableSpace Set Filter Topology TopologicalSpace
open scoped Classical ENNReal BigOperators

namespace InfiniteDyson
noncomputable section

/-- Collect finitely many spatial windows at each of the finitely many times. -/
def rationalVoidUnion (J : Finset ℝ) (I : Finset (J × (ℚ × ℚ))) (t : J) : Set ℝ :=
  ⋃ a : I, if a.val.1 = t then Icc (a.val.2.1 : ℝ) (a.val.2.2 : ℝ) else ∅

theorem measurableSet_rationalVoidUnion (J : Finset ℝ) (I : Finset (J × (ℚ × ℚ))) (t : J) :
    MeasurableSet (rationalVoidUnion J I t) := by
  apply MeasurableSet.iUnion
  intro a
  by_cases ha : a.val.1 = t <;> simp [ha, measurableSet_Icc]

theorem isBounded_rationalVoidUnion (J : Finset ℝ) (I : Finset (J × (ℚ × ℚ))) (t : J) :
    Bornology.IsBounded (rationalVoidUnion J I t) := by
  apply Bornology.isBounded_iUnion.mpr
  intro a
  by_cases ha : a.val.1 = t <;> simp [ha, Metric.isBounded_Icc]

theorem rationalVoidUnion_zero_iff (J : Finset ℝ) (I : Finset (J × (ℚ × ℚ)))
    (x : J → Configuration) :
    (∀ t : J, (x t).mass (rationalVoidUnion J I t) = 0) ↔
      ∀ a ∈ I, (x a.1).mass (Icc (a.2.1 : ℝ) (a.2.2 : ℝ)) = 0 := by
  constructor
  · intro h a ha
    apply measure_mono_null _ (h a.1)
    intro y hy
    exact mem_iUnion.mpr ⟨⟨a, ha⟩, by simpa using hy⟩
  · intro h t
    apply measure_iUnion_null
    intro a
    by_cases ha : a.val.1 = t
    · simpa only [ha, ite_true] using h a.val a.property
    · simp [ha]

/-- Same-kernel correlations imply every joint rational-window void probability,
including repeated observations of a time and overlapping windows. -/
theorem Determinantal.joint_rational_void_probability_eq {S : Set ℝ} {P Q : ConfigurationLaw}
    {K : CorrelationKernel} (hP : Determinantal S P K) (hQ : Determinantal S Q K)
    (J : Finset ℝ) (hJ : ↑J ⊆ S) (I : Finset (J × (ℚ × ℚ))) :
    P {x | ∀ a ∈ I, (x a.1).mass (Icc (a.2.1 : ℝ) (a.2.2 : ℝ)) = 0} =
      Q {x | ∀ a ∈ I, (x a.1).mass (Icc (a.2.1 : ℝ) (a.2.2 : ℝ)) = 0} := by
  have h := hP.mixed_window_void_probability_eq hQ J hJ (rationalVoidUnion J I)
    (measurableSet_rationalVoidUnion J I) (isBounded_rationalVoidUnion J I)
  simpa only [rationalVoidUnion_zero_iff] using h

/-- Simplicity is derived from the two-point correlations and remains a common
probability-one event after taking any finite time marginal. -/
theorem Determinantal.ae_simple_marginals {S : Set ℝ} {P : ConfigurationLaw} {K : CorrelationKernel}
    (h : Determinantal S P K) (J : Finset ℝ) (hJ : ↑J ⊆ S) :
    ∀ᵐ x ∂marginals J P, ∀ t : J, (x t).Simple := by
  have hmeas : MeasurableSet {x : J → Configuration | ∀ t : J, (x t).Simple} := by
    convert MeasurableSet.iInter (fun t : J =>
      (measurable_pi_apply t) Configuration.measurableSet_simple) using 1
    ext x
    simp
  have hm : Measurable (fun x : ℝ → Configuration => fun t : J => x t) :=
    measurable_pi_iff.mpr fun t => measurable_pi_apply (t : ℝ)
  exact (ae_map_iff hm.aemeasurable hmeas).mpr (h.ae_simple_finite J hJ)





theorem Determinantal.sameLawOn {S : Set ℝ} {P Q : ConfigurationLaw} {K : CorrelationKernel}
    (hP : Determinantal S P K) (hQ : Determinantal S Q K) : SameLawOn S P Q := by
  have : IsProbabilityMeasure P := hP.1
  have : IsProbabilityMeasure Q := hQ.1
  intro J hJ
  have : IsProbabilityMeasure (marginals J P) := isProbabilityMeasure_marginals J P
  have : IsProbabilityMeasure (marginals J Q) := isProbabilityMeasure_marginals J Q
  apply configuration_product_law_eq_of_joint_rational_voids J (marginals J P) (marginals J Q)
    (hP.ae_simple_marginals J hJ) (hQ.ae_simple_marginals J hJ)
  intro I
  have hmeas : MeasurableSet {x : J → Configuration |
      ∀ a ∈ I, (x a.1).mass (Icc (a.2.1 : ℝ) (a.2.2 : ℝ)) = 0} := by
    have hEval (a : J × (ℚ × ℚ)) : Measurable (fun x : J → Configuration =>
        (x a.1).mass (Icc (a.2.1 : ℝ) (a.2.2 : ℝ))) :=
      (measurable_configuration_mass_apply (A := Icc (a.2.1 : ℝ) (a.2.2 : ℝ)) measurableSet_Icc).comp
        (measurable_pi_apply a.1)
    convert Finset.measurableSet_biInter I (fun a _ =>
      hEval a (measurableSet_singleton (0 : ℝ≥0∞))) using 1
    ext x
    simp
  have hm : Measurable (fun x : ℝ → Configuration => fun t : J => x t) :=
    measurable_pi_iff.mpr fun t => measurable_pi_apply (t : ℝ)
  rw [marginals, marginals, Measure.map_apply hm hmeas, Measure.map_apply hm hmeas]
  exact hP.joint_rational_void_probability_eq hQ J hJ I

end
end InfiniteDyson
