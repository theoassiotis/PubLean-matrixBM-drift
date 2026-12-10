module

public import InfiniteDyson.ConfigurationPathSmoothTests
public import InfiniteDyson.DeterminantalWeakSubsequence





@[expose] public section
noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology
namespace InfiniteDyson



theorem exists_configurationPath_weak_subsequence_of_tight
    (P : ℕ → ConfigurationPathLaw) (hP : ∀ n, IsProbabilityMeasure (P n))
    (ht : IsTightMeasureSet (range P)) :
    ∃ Q : ConfigurationPathLaw, IsProbabilityMeasure Q ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ WeakLimit atTop (fun n => P (φ n)) Q := by
  let : MetricSpace Configuration := TopologicalSpace.metrizableSpaceMetric Configuration
  exact exists_weak_subsequence_of_tight P hP ht

end InfiniteDyson
