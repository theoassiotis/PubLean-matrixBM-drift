module

public import InfiniteDyson.ConfigurationTightness
public import InfiniteDyson.FourthMomentPathModulus
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Compactness and tightness on the unchanged compact-open space
`ConfigurationPath = C(Time, Configuration)`, as used after source (4.18).
Local particle counts supply pointwise compact containment; ordinary compact
test equicontinuity supplies the path topology. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology TopologicalSpace
open scoped ENNReal NNReal BigOperators CompactlySupported
namespace InfiniteDyson



@[instance_reducible] def configurationVagueUniformSpace : UniformSpace Configuration :=
  (⨅ f : C_c(ℝ, ℝ), UniformSpace.comap (vagueTest f) inferInstance).replaceTopology (by
    rw [UniformSpace.toTopologicalSpace_iInf]
    rfl)

private theorem equicontinuous_configuration_of_tests {ι X : Type*} [TopologicalSpace X]
    (F : ι → X → Configuration)
    (hF : ∀ f : C_c(ℝ, ℝ), Equicontinuous (fun i x => vagueTest f (F i x))) :
    @Equicontinuous ι X Configuration inferInstance configurationVagueUniformSpace F := by
  change Equicontinuous (uα := ⨅ f : C_c(ℝ, ℝ),
    UniformSpace.comap (vagueTest f) inferInstance) F
  apply equicontinuous_iInf_rng.mpr
  intro f
  let : UniformSpace Configuration := UniformSpace.comap (vagueTest f) inferInstance
  have hu : IsUniformInducing (vagueTest f) := ⟨rfl⟩
  exact hu.equicontinuous_iff.mpr (hF f)

/-- A family of continuous configuration paths has compact closure if all
compact test evaluations are equicontinuous and its local counts are bounded
at each time. Bounds may vary with the time and the spatial window. -/
theorem isCompact_closure_configurationPaths_of_counts_and_tests
    (A : Set ConfigurationPath)
    (hcount : ∀ t : Time, ∃ M : ℕ → ℕ, ∀ x ∈ A, ∀ n,
      (x t).mass (Configuration.countWindow n) ≤ (M n : ℝ≥0∞))
    (heq : ∀ f : C_c(ℝ, ℝ), Equicontinuous (fun x : A => fun t : Time => vagueTest f (x.val t))) :
    IsCompact (closure A) := by
  let : UniformSpace Configuration := configurationVagueUniformSpace
  have heqC : Equicontinuous (fun x : A => fun t : Time => x.val t) :=
    equicontinuous_configuration_of_tests _ heq
  have hclosed : IsClosed (range
      (ContinuousMap.toUniformOnFunIsCompact : ConfigurationPath →
        UniformOnFun Time Configuration {K : Set Time | IsCompact K})) := by
    rw [ContinuousMap.range_toUniformOnFunIsCompact]
    exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith
  have hclemb : IsClosedEmbedding
      (ContinuousMap.toUniformOnFunIsCompact : ConfigurationPath →
        UniformOnFun Time Configuration {K : Set Time | IsCompact K}) :=
    ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, hclosed⟩
  apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (F := fun x : ConfigurationPath => (x : Time → Configuration))
    (𝔖 := {K : Set Time | IsCompact K}) (fun _ h => h) hclemb
  · intro K _
    exact heqC.equicontinuousOn K
  · intro K hK t ht
    obtain ⟨M, hM⟩ := hcount t
    obtain ⟨Q, hQ, hAQ⟩ := Configuration.exists_isCompact_superset_of_counts_le
      ((fun x : ConfigurationPath => x t) '' A) M (by
        rintro ξ ⟨x, hx, rfl⟩ n
        exact hM x hx n)
    exact ⟨Q, hQ, fun x hx => hAQ (mem_image_of_mem _ hx)⟩



@[instance_reducible] def configurationCountUniformSpace : UniformSpace Configuration :=
  (⨅ i : CountTestIndex, UniformSpace.comap (fun ξ => countCoordinates ξ i) inferInstance).replaceTopology (by
    calc
      _ = TopologicalSpace.induced countCoordinates inferInstance :=
        vagueTopology_eq_induced_countCoordinates
      _ = _ := by
        rw [UniformSpace.toTopologicalSpace_iInf]
        change TopologicalSpace.induced countCoordinates
          (⨅ i : CountTestIndex, TopologicalSpace.induced (fun y : CountTestIndex → ℝ => y i) inferInstance) = _
        rw [induced_iInf]
        simp only [induced_compose]
        rfl)

/-- Countably many scalar evaluations suffice for path compactness. This
is the form needed for the countable probability union bound. -/
theorem isCompact_closure_configurationPaths_of_counts_and_coordinates
    (A : Set ConfigurationPath)
    (hcount : ∀ t : Time, ∃ M : ℕ → ℕ, ∀ x ∈ A, ∀ n,
      (x t).mass (Configuration.countWindow n) ≤ (M n : ℝ≥0∞))
    (heq : ∀ i : CountTestIndex, Equicontinuous
      (fun x : A => fun t : Time => countCoordinates (x.val t) i)) :
    IsCompact (closure A) := by
  let : UniformSpace Configuration := configurationCountUniformSpace
  have heqC : Equicontinuous (fun x : A => fun t : Time => x.val t) := by
    change Equicontinuous (uα := ⨅ i : CountTestIndex,
      UniformSpace.comap (fun ξ => countCoordinates ξ i) inferInstance) _
    apply equicontinuous_iInf_rng.mpr
    intro i
    let : UniformSpace Configuration := UniformSpace.comap (fun ξ => countCoordinates ξ i) inferInstance
    have hu : IsUniformInducing (fun ξ => countCoordinates ξ i) := ⟨rfl⟩
    exact hu.equicontinuous_iff.mpr (heq i)
  have hclosed : IsClosed (range
      (ContinuousMap.toUniformOnFunIsCompact : ConfigurationPath →
        UniformOnFun Time Configuration {K : Set Time | IsCompact K})) := by
    rw [ContinuousMap.range_toUniformOnFunIsCompact]
    exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith
  have hclemb : IsClosedEmbedding
      (ContinuousMap.toUniformOnFunIsCompact : ConfigurationPath →
        UniformOnFun Time Configuration {K : Set Time | IsCompact K}) :=
    ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, hclosed⟩
  apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (F := fun x : ConfigurationPath => (x : Time → Configuration))
    (𝔖 := {K : Set Time | IsCompact K}) (fun _ h => h) hclemb
  · intro K _
    exact heqC.equicontinuousOn K
  · intro K hK t ht
    obtain ⟨M, hM⟩ := hcount t
    obtain ⟨Q, hQ, hAQ⟩ := Configuration.exists_isCompact_superset_of_counts_le
      ((fun x : ConfigurationPath => x t) '' A) M (by
        rintro ξ ⟨x, hx, rfl⟩ n
        exact hM x hx n)
    exact ⟨Q, hQ, fun x hx => hAQ (mem_image_of_mem _ hx)⟩

/-- High-probability local-count and countable scalar-equicontinuity
controls imply tightness on the actual compact-open configuration path space. -/
theorem isTight_configurationPathLaws_of_evaluation_envelopes {ι : Type*}
    (P : ι → ConfigurationPathLaw)
    (hcontrol : ∀ ε : ℝ≥0∞, 0 < ε → ∃ A : Set ConfigurationPath,
      (∀ t : Time, ∃ M : ℕ → ℕ, ∀ x ∈ A, ∀ n,
        (x t).mass (Configuration.countWindow n) ≤ (M n : ℝ≥0∞)) ∧
      (∀ i : CountTestIndex, Equicontinuous
        (fun x : A => fun t : Time => countCoordinates (x.val t) i)) ∧
      ∀ i, P i Aᶜ ≤ ε) :
    IsTightMeasureSet (range P) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨A, hc, he, hP⟩ := hcontrol ε hε
  refine ⟨closure A, isCompact_closure_configurationPaths_of_counts_and_coordinates A hc he, ?_⟩
  rintro μ ⟨i, rfl⟩
  exact (measure_mono (compl_subset_compl.mpr subset_closure)).trans (hP i)



theorem isCompact_closure_configurationPathProbabilityMeasures_of_tight {ι : Type*}
    (P : ι → ProbabilityMeasure ConfigurationPath)
    (hP : IsTightMeasureSet (range (fun i => (P i : Measure ConfigurationPath)))) :
    IsCompact (closure (range P)) := by
  apply isCompact_closure_of_isTightMeasureSet
  have he : {((μ : ProbabilityMeasure ConfigurationPath) : Measure ConfigurationPath) |
      μ ∈ range P} = range (fun i => (P i : Measure ConfigurationPath)) := by
    ext μ
    constructor
    · rintro ⟨ν, ⟨i, rfl⟩, rfl⟩
      exact mem_range_self i
    · rintro ⟨i, rfl⟩
      exact ⟨P i, mem_range_self i, rfl⟩
  rw [he]
  exact hP

end InfiniteDyson
