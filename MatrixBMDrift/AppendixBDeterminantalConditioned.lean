module

public import MatrixBMDrift.AppendixBDeterminantalConfiguration
public import MatrixBMDrift.Section3Theorem

/-! Single-time Appendix B factorial correlations for the literal conditioned
independent diffusion law, using the proved Section 3 theorem. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory ProbabilityTheory InfiniteDyson
open scoped BigOperators ENNReal

namespace MatrixBMDrift.AppendixB

/-- The actual conditioned path law observed as a point process at positive time. -/
def conditionedSingleTimeConfigurationLaw {n : ℕ} (D : DiffusionFamily) (rate x : Row n)
    (t : Time) : ConfigurationLaw :=
  singleRowConfigurationLaw
    ((cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)).map (observe t))
    (t : ℝ)

/-- All factorial correlations at a positive time, for deterministic strict
interior start under the source's hypotheses. The only density-version
qualification is Borel measurability of the supplied scalar transition density. -/
theorem expectedFactorialMeasure_conditionedSingleTime {n : ℕ}
    (D : DiffusionFamily) (rate x : Row n) (hD : D.IsAdmissible)
    (hAO : D.AsymptoticallyOrdered) (hstrict : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hx : x ∈ orderedIn D.interval n) (t : Time) (ht : 0<t)
    (hp : Measurable (Function.uncurry (D.p t))) (k : ℕ) :
    expectedFactorialMeasure (conditionedSingleTimeConfigurationLaw D rate x t)
        ({(t : ℝ)} : Finset ℝ) k =
      ((Measure.pi (fun _ : Fin k => volume.restrict D.interval)).withDensity
        (fun y => ENNReal.ofReal
          (kernelDeterminant (fun u v => conditionedExtendedKernel D rate x t u t v) y))).map
            (singletonMark (t : ℝ)) := by
  obtain ⟨Q, hQ, hden⟩ := section3 n D rate hD hAO hstrict hr
  have h := hQ x hx
  have hinit : ∀ᵐ w ∂cond (independentLaw (fun i => D.paths (rate i)) x)
      (noCollision D.interval), observe 0 w = x :=
    (independentLaw_ae_start hD hr hx.1).filter_mono cond_absolutelyContinuous.ae_le
  have hd : HasDensityOn
      ((cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)).map (observe t))
      volume (orderedIn D.interval n) (generalConditionedDensity D.eigenfunction D.p rate t x) := by
    rw [h.2.2.map_eq_kernel hinit t]
    exact hden x hx t ht
  exact expectedFactorialMeasure_conditionedTransition D rate x (fun i => hD.2 _ (hr i)) hr
    hx.1 (ne_of_gt h.1) t ht hp _ hd k

end MatrixBMDrift.AppendixB
