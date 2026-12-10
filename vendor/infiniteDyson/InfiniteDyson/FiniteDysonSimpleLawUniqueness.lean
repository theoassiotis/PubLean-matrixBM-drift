module

public import InfiniteDyson.FiniteDysonGaussianTransition
public import InfiniteDyson.FiniteDysonEntranceLaw




@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions
open scoped NNReal ENNReal

namespace InfiniteDyson

private theorem countingMeasure_univ (I : Finset ℤ) (x : ℤ → ℝ) :
    countingMeasure I x univ = (I.card : ℝ≥0∞) := by
  simp [countingMeasure, Measure.finsetSum_apply]

/-- The ordered initial tuple is independent of the choice of active labels. -/
theorem ordered_countingMeasure_tuple_eq {I J : Finset ℤ} {x z : ℤ → ℝ} {n : ℕ}
    (e : Fin n ≃o I) (d : Fin n ≃o J)
    (hx : StrictMonoOn x (↑I : Set ℤ)) (hz : StrictMonoOn z (↑J : Set ℤ))
    (h : countingMeasure I x = countingMeasure J z) :
    (fun i => x (e i)) = (fun i => z (d i)) := by
  apply Configuration.ofTuple_inj_of_monotone
  · exact (show StrictMono (fun i => x (e i)) from
      fun i j hij => hx (e i).property (e j).property (e.strictMono hij)).monotone
  · exact (show StrictMono (fun i => z (d i)) from
      fun i j hij => hz (d i).property (d j).property (d.strictMono hij)).monotone
  · apply Configuration.ext_mass
    exact (configuration_ofTuple_mass_of_orderIso e x).trans
      (h.trans (configuration_ofTuple_mass_of_orderIso d z).symm)

/-- Simple configuration laws agree whenever the finite strong solutions have
the actual Gaussian Dyson transitions. -/
theorem FiniteSimpleDysonLaw.sameLawOn_of_gaussian_transitions
    (hG : ∀ {μ : Measure (ℤ → C(Time, ℝ))} [IsProbabilityMeasure μ]
      {F : Filtration Time inferInstance} {X : Particles (ℤ → C(Time, ℝ))}
      {I : Finset ℤ} {x : ℤ → ℝ} {n : ℕ},
      FiniteDysonSolution μ F (fun i t ω => ω i t) 2 I x X →
      BrownianFamily μ F (fun i t ω => ω i t) →
      ∀ e : Fin n ≃o I, HasGaussianDysonTransitions μ F (finiteChamberProcess X e))
    {ξ : Configuration} {P Q : ConfigurationLaw}
    (hP : FiniteSimpleDysonLaw ξ P) (hQ : FiniteSimpleDysonLaw ξ Q) :
    SameLawOn (Ici 0) P Q := by
  obtain ⟨_, _, I, x, hx, hxm, μ, hμ, F, X, f, hB, hX, hf, hfc, hfp⟩ := hP
  obtain ⟨_, _, J, z, hz, hzm, ν, hν, G, Z, g, hC, hZ, hg, hgc, hgq⟩ := hQ
  let : IsProbabilityMeasure μ := hμ
  let : IsProbabilityMeasure ν := hν
  have hm := hxm.symm.trans hzm
  have hc := congrArg (fun η : Measure ℝ => η univ) hm
  change countingMeasure I x univ = countingMeasure J z univ at hc
  rw [countingMeasure_univ, countingMeasure_univ] at hc
  have hcard : I.card = J.card := by exact_mod_cast hc
  let e := I.orderIsoOfFin rfl
  let d := J.orderIsoOfFin hcard.symm
  have hrow := ordered_countingMeasure_tuple_eq e d hx hz hm
  have hchamber := gaussianDyson_pathLaw_eq (hX.adapted_finiteChamberProcess e)
    (hZ.adapted_finiteChamberProcess d) (hG hX hB e) (hG hZ hC d)
    (strictDysonState (fun i => x (e i))) (hX.ae_finiteChamberProcess_initial hB e)
    ((hZ.ae_finiteChamberProcess_initial hC d).mono fun ω hω =>
      hω.trans (congrArg strictDysonState hrow.symm))
  have hfC := hX.sameLawOn_finiteChamberConfigurationPath e f hf hfc
  have hgC := hZ.sameLawOn_finiteChamberConfigurationPath d g hg hgc
  intro A hA
  rw [← hfp A hA, hfC A hA, hchamber, ← hgC A hA, hgq A hA]



theorem FiniteSimpleDysonLaw.sameLawOn
    {ξ : Configuration} {P Q : ConfigurationLaw}
    (hP : FiniteSimpleDysonLaw ξ P) (hQ : FiniteSimpleDysonLaw ξ Q) :
    SameLawOn (Ici 0) P Q :=
  FiniteSimpleDysonLaw.sameLawOn_of_gaussian_transitions
    (fun hX hB e => hX.hasGaussianDysonTransitions hB e) hP hQ

/-- Finite configurations, including repeated atoms, have the full entrance
law specified by Proposition 2.21. -/
theorem exists_finiteDysonLaw_of_finite_mass (ξ : Configuration) [IsFiniteMeasure ξ.mass] :
    ∃ P, FiniteDysonLaw ξ P :=
  exists_finiteDysonLaw_of_simple_unique (fun _ _ _ hP hQ => hP.sameLawOn hQ) ξ

end InfiniteDyson
