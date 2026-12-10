module

public import InfiniteDyson.FiniteDysonSimpleLawUniqueness
public import InfiniteDyson.DeterminantalLimitIdentification
public import InfiniteDyson.ContourKernelConvergence
public import InfiniteDyson.FiniteRootArrays

/-! Simple-to-repeated finite natural kernel identification. The law-theoretic
assembly uses the actual finite entrance representation and checked weak-limit
factorial-measure identification; deterministic natural perturbations are
constructed separately on the fixed admissible cutoff. -/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal BigOperators

namespace InfiniteDyson
noncomputable section

 
def SimpleFiniteNaturalDysonKernelInput : Prop :=
  ∀ {b : ℝ} (v : ExtendedInitial b) (ξ : Configuration),
    NaturalData ξ v → IsFiniteMeasure ξ.mass → ξ.Simple →
    ∃ P : ConfigurationLaw, FiniteDysonLaw ξ P ∧ Determinantal v.times P (extendedKernel v)

/-- Once simple natural perturbations with fixed cardinality and convergent
parameters are supplied, the repeated-root determinantal identification has
no remaining stochastic or weak-limit hypothesis. -/
theorem finiteNaturalDysonKernel_of_simple_approximation
    (hSimple : SimpleFiniteNaturalDysonKernelInput)
    {b : ℝ} (v : ExtendedInitial b) (ξ : Configuration) (hNat : NaturalData ξ v)
    (hfin : IsFiniteMeasure ξ.mass)
    (u : ℕ → ExtendedInitial b) (ξN : ℕ → Configuration) {n : ℕ}
    (hn : HasCardinality ξ n)
    (hN : ∀ N, NaturalData (ξN N) (u N) ∧ IsFiniteMeasure (ξN N).mass ∧
      (ξN N).Simple ∧ HasCardinality (ξN N) n)
    (hξlim : Tendsto ξN atTop (𝓝 ξ)) (hconv : ExtendedInitial.Converges u v) :
    ∃ P : ConfigurationLaw, FiniteDysonLaw ξ P ∧ Determinantal v.times P (extendedKernel v) := by
  have hb : 0 < b := hNat.1.1
  choose PN hPN using fun N => hSimple (u N) (ξN N) (hN N).1 (hN N).2.1 (hN N).2.2.1
  let : IsFiniteMeasure ξ.mass := hfin
  obtain ⟨P, hP⟩ := exists_finiteDysonLaw_of_finite_mass ξ
  obtain ⟨m, hm, hs, he, hweak⟩ := hP.2.2
  have hmn : m = n := by exact_mod_cast hm.symm.trans hn
  subst m
  have hPNsimple (N : ℕ) : FiniteSimpleDysonLaw (ξN N) (PN N) :=
    (hPN N).1.2.2.choose_spec.2.1 ((hN N).2.2.1)
  have hweakP := hweak ξN PN (fun N => ⟨(hN N).2.2.2, hPNsimple N⟩) hξlim
  have hK := kernelConvergesAtTimes_of_converges hb hconv
  have hDJ (J : Finset ℝ) (hJ : (↑J : Set ℝ) ⊆ v.times) :
      Determinantal (↑J : Set ℝ) P (extendedKernel v) := by
    apply finiteWeakLimitDeterminantalIdentificationInput J PN
      (fun N => extendedKernel (u N)) (extendedKernel v)
      (((hK J hJ).1).mono fun N hdom => (hPN N).2.mono_time hdom)
      (fun s t => continuous_extendedKernel_fixed_times hb v (hJ s.property) (hJ t.property))
      (fun s t => (hK J hJ).2 s s.property t t.property) P hP.1
    exact hweakP J (fun t ht => (hJ ht).1)
  refine ⟨P, hP, hP.1, ?_, ?_⟩
  · intro s hs t ht
    have hc := continuous_extendedKernel_fixed_times hb v hs ht
    refine ⟨hc.measurable, fun C hC => ?_⟩
    obtain ⟨M, hM⟩ := (hC.image hc).isBounded.exists_norm_le
    exact ⟨M, fun z hz => hM _ (Set.mem_image_of_mem _ hz)⟩
  · intro J hJ
    exact (hDJ J hJ).2.2 J Subset.rfl

/-- The exact finite natural determinantal input, including arbitrary repeated
initial particles, follows from its simple case. The perturbations retain the
original cutoff, cardinality, canonical zero convention, and parameter limit. -/
theorem finiteNaturalDysonKernelInput_of_simple
    (hSimple : SimpleFiniteNaturalDysonKernelInput) : FiniteNaturalDysonKernelInput := by
  intro b v ξ hNat hfin
  let : IsFiniteMeasure ξ.mass := hfin
  obtain ⟨hp, hn⟩ := v.eventually_zero_of_rootMeasure_univ_lt_top (by
    rw [hNat.2.2.1.1]
    exact measure_lt_top ξ.mass univ)
  have hroot : v.rootConfiguration = ξ := by
    apply Configuration.ext_mass
    rw [ExtendedInitial.rootConfiguration_mass]
    exact hNat.2.2.1.1
  apply finiteNaturalDysonKernel_of_simple_approximation hSimple v ξ hNat hfin
    (v.strictifyFinite hp hn) (fun N => (v.strictifyFinite hp hn N).rootConfiguration)
    (n := Fintype.card (FiniteRootArrayIndex v hp hn))
  · rw [← hroot]
    exact v.rootConfiguration_hasCardinality hp hn
  · intro N
    refine ⟨v.strictifyFinite_naturalData hp hn N, ?_,
      v.strictifyFinite_rootConfiguration_simple hp hn N,
      v.strictifyFinite_hasCardinality hp hn N⟩
    rw [ExtendedInitial.rootConfiguration_mass]
    obtain ⟨hpN, hnN⟩ := v.strictifyFinite_eventually_zero hp hn N
    exact (v.strictifyFinite hp hn N).rootMeasure_isFiniteMeasure_of_eventually_zero hpN hnN
  · rw [← hroot]
    exact v.strictifyFinite_rootConfiguration_tendsto hp hn
  · exact v.strictifyFinite_converges ξ hNat hfin hp hn

end
end InfiniteDyson
