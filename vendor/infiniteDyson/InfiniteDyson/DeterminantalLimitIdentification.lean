module

public import InfiniteDyson.WeakLimitIntegrals
public import InfiniteDyson.FactorialExpectedMeasure
public import InfiniteDyson.DeterminantalLimitAssembly

/-! Identification of the actual finite marginal weak limits through their
expected factorial measures and compact tensor tests. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Topology TopologicalSpace
open scoped Classical ENNReal NNReal BigOperators CompactlySupported BoundedContinuousFunction

namespace InfiniteDyson
noncomputable section

set_option backward.isDefEq.respectTransparency.types false

theorem WeakLimit.restrict_marginals
    {I J : Finset ℝ} (hJI : J ⊆ I) {P : ℕ → ConfigurationLaw} {Q : ConfigurationLaw}
    (hw : WeakLimit atTop (fun N => marginals I (P N)) (marginals I Q)) :
    WeakLimit atTop (fun N => marginals J (P N)) (marginals J Q) := by
  let r := Finset.restrict₂ (π := fun _ : ℝ => Configuration) hJI
  have hr : Continuous r := continuous_pi fun t => continuous_apply _
  have hm : Measurable r := Finset.measurable_restrict₂ hJI
  intro f
  have h := hw (f.compContinuous ⟨r, hr⟩)
  have he (R : ConfigurationLaw) : (∫ x, f x ∂marginals J R) =
      ∫ x, f.compContinuous ⟨r, hr⟩ x ∂marginals I R := by
    rw [← marginals_restrict₂ R hJI, integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
    rfl
  simpa only [he] using h

/-- Compact-window count moments make the actual expected factorial measure
locally finite, retaining all multiplicity labels. -/
theorem expectedFactorialMeasure_finiteOnCompacts_of_window_moments
    (Q : ConfigurationLaw) (J : Finset ℝ) (n : ℕ)
    (hmom : ∀ W : J → Set ℝ, (∀ t, IsCompact (W t)) →
      (∫⁻ x, (finiteWindowCount W x : ℝ≥0∞) ^ n ∂marginals J Q) < ⊤) :
    IsFiniteMeasureOnCompacts (expectedFactorialMeasure Q J n) := by
  constructor
  intro A hA
  let T : Set ℝ := ⋃ i : Fin n, (fun u : Fin n → J × ℝ => (u i).2) '' A
  have hT : IsCompact T := isCompact_iUnion fun i => hA.image ((continuous_apply i).snd)
  obtain ⟨R, hR⟩ := hT.isBounded.exists_norm_le
  let W : J → Set ℝ := fun _ => Icc (-|R|) |R|
  have hW : ∀ t, IsCompact (W t) := fun _ => isCompact_Icc
  have hWm : ∀ t, MeasurableSet (W t) := fun _ => measurableSet_Icc
  have hWb : ∀ t, Bornology.IsBounded (W t) := fun _ => Metric.isBounded_Icc _ _
  have hsub : A ⊆ windowTuples W n := by
    intro u hu i
    apply abs_le.mp
    have h := hR (u i).2 (mem_iUnion.mpr ⟨i, mem_image_of_mem _ hu⟩)
    exact (show |(u i).2| ≤ R by simpa only [Real.norm_eq_abs] using h).trans (le_abs_self R)
  calc
    _ ≤ expectedFactorialMeasure Q J n (windowTuples W n) := measure_mono hsub
    _ = ∫⁻ x, factorialCount J x n (windowTuples W n) ∂Q :=
      expectedFactorialMeasure_apply Q J n (measurableSet_windowTuples W hWm n)
    _ ≤ ∫⁻ x, (spaceTimeWindowCount W x : ℝ≥0∞) ^ n ∂Q := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [factorialCount_windowTuples_eq_descFactorial W hWm hWb]
      exact_mod_cast Nat.descFactorial_le_pow (spaceTimeWindowCount W x) n
    _ = ∫⁻ x, (finiteWindowCount W x : ℝ≥0∞) ^ n ∂marginals J Q :=
      (lintegral_windowCount_pow_marginals J Q W hWm n).symm
    _ < ⊤ := hmom W hW

theorem weakLimit_marginals_compact_count_moments
    (J : Finset ℝ) (P : ℕ → ConfigurationLaw) (KN : ℕ → CorrelationKernel) (K : CorrelationKernel)
    (hD : ∀ᶠ N in atTop, Determinantal (↑J : Set ℝ) (P N) (KN N))
    (hK : ∀ s t : J, Continuous (fun q : ℝ × ℝ => K s q.1 t q.2))
    (hconv : ∀ s t : J, TendstoLocallyUniformly
      (fun N (q : ℝ × ℝ) => KN N s q.1 t q.2)
      (fun q : ℝ × ℝ => K s q.1 t q.2) atTop)
    {Q : ConfigurationLaw} (hQ : IsProbabilityMeasure Q)
    (hw : WeakLimit atTop (fun N => marginals J (P N)) (marginals J Q))
    (W : J → Set ℝ) (hW : ∀ t, IsCompact (W t)) (n : ℕ) :
    (∫⁻ x, (finiteWindowCount W x : ℝ≥0∞) ^ n ∂marginals J Q) < ⊤ := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hD
  have hDt (N) : Determinantal (↑J : Set ℝ) (P (N + N₀)) (KN (N + N₀)) := hN₀ _ (by omega)
  have hconvt (s t : J) : TendstoLocallyUniformly
      (fun N (q : ℝ × ℝ) => KN (N + N₀) s q.1 t q.2)
      (fun q : ℝ × ℝ => K s q.1 t q.2) atTop := by
    intro U hU q
    obtain ⟨V, hV, hN⟩ := hconv s t U hU q
    exact ⟨V, hV, (tendsto_add_atTop_nat N₀).eventually hN⟩
  let : IsProbabilityMeasure Q := hQ
  have hQJ : IsProbabilityMeasure (marginals J Q) := isProbabilityMeasure_marginals J Q
  obtain ⟨B, hB, hb⟩ := determinantal_weakLimit_compactWindowCount_moments
    J (fun N => P (N + N₀)) (fun _ => (↑J : Set ℝ)) (fun N => KN (N + N₀)) K hDt
    (Eventually.of_forall fun _ => Subset.rfl) hK hconvt id strictMono_id hQJ
    (fun f => (hw f).comp (tendsto_add_atTop_nat N₀)) W hW
  exact (hb n).trans_lt (hB n)

/-- The actual expected factorial measure of every weak finite marginal limit
has exactly the limiting determinant density. -/
theorem weakLimit_expectedFactorialMeasure_eq_withDensity
    (J : Finset ℝ) (P : ℕ → ConfigurationLaw) (KN : ℕ → CorrelationKernel) (K : CorrelationKernel)
    (hD : ∀ᶠ N in atTop, Determinantal (↑J : Set ℝ) (P N) (KN N))
    (hK : ∀ s t : J, Continuous (fun q : ℝ × ℝ => K s q.1 t q.2))
    (hconv : ∀ s t : J, TendstoLocallyUniformly
      (fun N (q : ℝ × ℝ) => KN N s q.1 t q.2)
      (fun q : ℝ × ℝ => K s q.1 t q.2) atTop)
    {Q : ConfigurationLaw} (hQ : IsProbabilityMeasure Q)
    (hw : WeakLimit atTop (fun N => marginals J (P N)) (marginals J Q)) (n : ℕ) :
    expectedFactorialMeasure Q J n = (spaceTimeReference J n).withDensity
      (fun u => ENNReal.ofReal (correlationDet K J n u).re) := by
  let : IsFiniteMeasureOnCompacts (expectedFactorialMeasure Q J n) :=
    expectedFactorialMeasure_finiteOnCompacts_of_window_moments Q J n
      (fun W hW => weakLimit_marginals_compact_count_moments J P KN K hD hK hconv hQ hw W hW n)
  let : IsFiniteMeasureOnCompacts ((spaceTimeReference J n).withDensity
      (fun u => ENNReal.ofReal (correlationDet K J n u).re)) :=
    correlationDet_withDensity_finiteOnCompacts hK n
  have hρ : Measurable (fun u => ENNReal.ofReal (correlationDet K J n u).re) :=
    ((Complex.continuous_re.comp (continuous_correlationDet_of_slices hK n)).measurable).ennreal_ofReal
  apply measure_eq_of_compact_tensor_lintegrals
  intro f hf
  let : IsProbabilityMeasure Q := hQ
  have hQJ : IsProbabilityMeasure (marginals J Q) := isProbabilityMeasure_marginals J Q
  have hmap : (∫⁻ x, ENNReal.ofReal (factorialCompactTest f x) ∂marginals J Q) =
      ∫⁻ x, ENNReal.ofReal (factorialCompactTest f (fun t : J => x t)) ∂Q :=
    lintegral_map (continuous_factorialCompactTest f |>.measurable.ennreal_ofReal)
      (Finset.measurable_restrict J)
  rw [lintegral_expectedFactorialMeasure_tupleCompactProduct Q J f hf, ← hmap]
  rw [lintegral_withDensity_eq_lintegral_mul _ hρ (measurable_tupleCompactProduct f)]
  simpa only [Pi.mul_apply, mul_comm] using
    determinantal_weakLimit_factorialCompactTest_expectation J P KN K hD hK hconv hQJ hw f hf



theorem finiteWeakLimitDeterminantalIdentificationInput :
    FiniteWeakLimitDeterminantalIdentificationInput := by
  intro J P KN K hD hK hconv Q hQ hw
  refine ⟨hQ, ?_, ?_⟩
  · intro s hs t ht
    have hc := hK ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨hc.measurable, fun C hC => ?_⟩
    obtain ⟨M, hM⟩ := (hC.image hc).isBounded.exists_norm_le
    exact ⟨M, fun q hq => hM _ (mem_image_of_mem _ hq)⟩
  · intro I hIJ n
    have hDI : ∀ᶠ N in atTop, Determinantal (↑I : Set ℝ) (P N) (KN N) :=
      hD.mono fun N h => h.restrict_times hIJ
    have hKI : ∀ s t : I, Continuous (fun q : ℝ × ℝ => K s q.1 t q.2) :=
      fun s t => hK ⟨s, hIJ s.property⟩ ⟨t, hIJ t.property⟩
    have hconvI : ∀ s t : I, TendstoLocallyUniformly
        (fun N (q : ℝ × ℝ) => KN N s q.1 t q.2)
        (fun q : ℝ × ℝ => K s q.1 t q.2) atTop :=
      fun s t => hconv ⟨s, hIJ s.property⟩ ⟨t, hIJ t.property⟩
    have hweakI := hw.restrict_marginals hIJ
    have he := weakLimit_expectedFactorialMeasure_eq_withDensity I P KN K hDI hKI hconvI hQ hweakI n
    refine ⟨ae_correlationDet_nonnegative_of_kernel_limit I P KN K hDI hconvI n, ?_⟩
    intro A hA
    refine ⟨(measurable_factorialCount I n hA).aemeasurable, ?_⟩
    rw [← expectedFactorialMeasure_apply Q I n hA, he, withDensity_apply _ hA]



theorem determinantalKernelLimitInput : DeterminantalKernelLimitInput :=
  determinantalKernelLimitInput_of_finite_identification finiteWeakLimitDeterminantalIdentificationInput

end
end InfiniteDyson
