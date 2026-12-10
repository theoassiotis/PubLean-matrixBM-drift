module

public import InfiniteDyson.ConfigurationPathCompactness
public import InfiniteDyson.FiniteDysonContinuousVersion
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Topology.Metrizable.ContinuousMap






@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped Topology NNReal ENNReal Classical
namespace InfiniteDyson

abbrev PositivePathTime := {t : ℝ // 0 < t}

def positivePathEvaluation (x : ConfigurationPath) : PositivePathTime → Configuration :=
  fun t => x t.val.toNNReal

theorem measurable_positivePathEvaluation : Measurable positivePathEvaluation :=
  measurable_pi_iff.mpr (fun t => ContinuousMap.measurable_eval t.val.toNNReal)

def configurationPathEvaluation (J : Finset ℝ) (x : ConfigurationPath) : J → Configuration :=
  fun t => x t.val.toNNReal

theorem continuous_configurationPathEvaluation (J : Finset ℝ) :
    Continuous (configurationPathEvaluation J) :=
  continuous_pi (fun t => continuous_eval_const t.val.toNNReal)

/-- Positive evaluations generate the Borel sigma-field of the actual path
space. Evaluation at zero is their measurable sequential limit. -/
theorem configurationPath_measurableSpace_eq_comap_positive :
    (inferInstance : MeasurableSpace ConfigurationPath) =
      MeasurableSpace.comap positivePathEvaluation inferInstance := by
  let mpos : MeasurableSpace ConfigurationPath :=
    MeasurableSpace.comap positivePathEvaluation inferInstance
  have hpos (t : PositivePathTime) :
      @Measurable ConfigurationPath Configuration mpos inferInstance
        (fun x => x t.val.toNNReal) := by
    have hp : @Measurable ConfigurationPath (PositivePathTime → Configuration)
        mpos inferInstance positivePathEvaluation := comap_measurable _
    exact (measurable_pi_apply t).comp hp
  have heval (t : Time) : @Measurable ConfigurationPath Configuration mpos inferInstance
      (fun x => x t) := by
    by_cases ht : t = 0
    · subst t
      let r : ℕ → PositivePathTime := fun n => ⟨((n : ℝ) + 1)⁻¹, by positivity⟩
      have hr : Tendsto (fun n => (r n).val.toNNReal) atTop (𝓝 (0 : Time)) := by
        apply NNReal.tendsto_coe.mp
        simp only [Real.coe_toNNReal _ (le_of_lt (r _).property), NNReal.coe_zero]
        exact tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      apply measurable_of_tendsto_metrizable (fun n => hpos (r n))
      exact tendsto_pi_nhds.mpr (fun x => x.continuous.continuousAt.tendsto.comp hr)
    · have htpos : 0 < (t : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr ht)
      simpa only [Real.toNNReal_coe] using hpos ⟨(t : ℝ), htpos⟩
  apply le_antisymm
  · change borel ConfigurationPath ≤ mpos
    rw [ContinuousMap.borel_eq_iSup_comap_eval]
    exact iSup_le (fun t => (heval t).comap_le)
  · exact measurable_positivePathEvaluation.comap_le

/-- Finite positive-time evaluations determine any finite continuous-path law. -/
theorem configurationPathLaw_eq_of_positive_marginals
    {μ ν : ConfigurationPathLaw} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ J : Finset ℝ, (↑J : Set ℝ) ⊆ Ioi 0 →
      μ.map (configurationPathEvaluation J) = ν.map (configurationPathEvaluation J)) : μ = ν := by
  have hfinite (I : Finset PositivePathTime) :
      μ.map (fun x => I.restrict (positivePathEvaluation x)) =
        ν.map (fun x => I.restrict (positivePathEvaluation x)) := by
    let J : Finset ℝ := I.image Subtype.val
    let g : (J → Configuration) → I → Configuration := fun z i =>
      z ⟨i.val.val, Finset.mem_image.mpr ⟨i.val, i.property, rfl⟩⟩
    have hg : Measurable g := measurable_pi_iff.mpr (fun i => measurable_pi_apply _)
    have hJ : (↑J : Set ℝ) ⊆ Ioi 0 := by
      intro t ht
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
      exact u.property
    have hh := congrArg (Measure.map g) (h J hJ)
    rw [Measure.map_map hg (continuous_configurationPathEvaluation J).measurable,
      Measure.map_map hg (continuous_configurationPathEvaluation J).measurable] at hh
    exact hh
  have hproject : μ.map positivePathEvaluation = ν.map positivePathEvaluation := by
    have hμ := isProjectiveLimit_map measurable_positivePathEvaluation.aemeasurable (P := μ)
    have hν := isProjectiveLimit_map measurable_positivePathEvaluation.aemeasurable (P := ν)
    simp_rw [hfinite] at hμ
    exact hμ.unique hν
  ext A hA
  have hA' : MeasurableSet[MeasurableSpace.comap positivePathEvaluation inferInstance] A := by
    rwa [← configurationPath_measurableSpace_eq_comap_positive]
  obtain ⟨S, hS, hSA⟩ := MeasurableSpace.measurableSet_comap.mp hA'
  rw [← hSA, ← Measure.map_apply measurable_positivePathEvaluation hS,
    ← Measure.map_apply measurable_positivePathEvaluation hS, hproject]

/-- The path-space finite evaluation is exactly the finite marginal appearing
in the unchanged continuous-version predicate. -/
theorem ContinuousVersion.pathEvaluation_eq {P : ConfigurationLaw} {Q : ConfigurationPathLaw}
    {η : Configuration} (hQ : ContinuousVersion P Q η) (J : Finset ℝ)
    (hJ : (↑J : Set ℝ) ⊆ Ioi 0) :
    Q.map (configurationPathEvaluation J) = marginals J P := by
  have hm : Measurable (fun x : ConfigurationPath => fun t : ℝ => x t.toNNReal) :=
    measurable_pi_iff.mpr (fun t => ContinuousMap.measurable_eval t.toNNReal)
  have hh := hQ.2.2 J hJ
  have hmJ : Measurable (fun x : ℝ → Configuration => fun t : J => x t.val) :=
    measurable_pi_iff.mpr (fun t => measurable_pi_apply t.val)
  unfold marginals at hh
  rw [Measure.map_map hmJ hm] at hh
  exact hh

/-- Positive deterministic FDD already give uniqueness of a continuous
version, including its initial-time distribution through continuity. -/
theorem ContinuousVersion.unique_path_law {P : ConfigurationLaw} {Q R : ConfigurationPathLaw}
    {η ζ : Configuration} (hQ : ContinuousVersion P Q η) (hR : ContinuousVersion P R ζ) : Q = R := by
  let : IsProbabilityMeasure Q := hQ.1
  let : IsProbabilityMeasure R := hR.1
  apply configurationPathLaw_eq_of_positive_marginals
  intro J hJ
  exact (hQ.pathEvaluation_eq J hJ).trans (hR.pathEvaluation_eq J hJ).symm

/-- Tight probability path laws converge once their positive deterministic
finite-dimensional marginals converge. Prokhorov compactness and marginal
uniqueness identify every cluster point; no path-space completeness premise
or separately assumed initial-time marginal convergence is needed. -/
theorem tendsto_configurationPathProbabilityMeasures_of_tight_positive_marginals
    (QN : ℕ → ProbabilityMeasure ConfigurationPath) (Q : ProbabilityMeasure ConfigurationPath)
    (htight : IsTightMeasureSet (range (fun N => (QN N : ConfigurationPathLaw))))
    (hFDD : ∀ J : Finset ℝ, (↑J : Set ℝ) ⊆ Ioi 0 →
      Tendsto (fun N => (QN N).map (configurationPathEvaluation J)) atTop
        (𝓝 (Q.map (configurationPathEvaluation J)))) :
    Tendsto QN atTop (𝓝 Q) := by
  have hc := isCompact_closure_configurationPathProbabilityMeasures_of_tight QN htight
  apply hc.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall (fun N => subset_closure (mem_range_self N)))
  intro R _hR hcluster
  apply ProbabilityMeasure.toMeasure_injective
  apply configurationPathLaw_eq_of_positive_marginals
  intro J hJ
  have hm : Continuous (fun μ : ProbabilityMeasure ConfigurationPath =>
      μ.map (configurationPathEvaluation J)) :=
    ProbabilityMeasure.continuous_map (continuous_configurationPathEvaluation J)
  have hcl := hcluster.continuousAt_comp hm.continuousAt
  have he : R.map (configurationPathEvaluation J) = Q.map (configurationPathEvaluation J) :=
    eq_of_nhds_neBot (hcl.clusterPt.mono (hFDD J hJ))
  exact congrArg (fun μ : ProbabilityMeasure (J → Configuration) =>
    (μ : Measure (J → Configuration))) he



theorem weakLimit_configurationPathLaws_of_tight_positive_marginals
    (QN : ℕ → ConfigurationPathLaw) (Q : ConfigurationPathLaw)
    (hQN : ∀ N, IsProbabilityMeasure (QN N)) (hQ : IsProbabilityMeasure Q)
    (htight : IsTightMeasureSet (range QN))
    (hFDD : ∀ J : Finset ℝ, (↑J : Set ℝ) ⊆ Ioi 0 →
      WeakLimit atTop (fun N => (QN N).map (configurationPathEvaluation J))
        (Q.map (configurationPathEvaluation J))) :
    WeakLimit atTop QN Q := by
  let pN : ℕ → ProbabilityMeasure ConfigurationPath := fun N => ⟨QN N, hQN N⟩
  let p : ProbabilityMeasure ConfigurationPath := ⟨Q, hQ⟩
  have ht := tendsto_configurationPathProbabilityMeasures_of_tight_positive_marginals pN p
    htight (fun J hJ => ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr (hFDD J hJ))
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht

/-- Final law-identification step for supplied continuous versions of a
convergent positive-FDD family. Tightness is the independent path estimate. -/
theorem ContinuousVersion.weakLimit_of_tight_marginals
    {PN : ℕ → ConfigurationLaw} {P : ConfigurationLaw}
    {QN : ℕ → ConfigurationPathLaw} {Q : ConfigurationPathLaw}
    {ηN : ℕ → Configuration} {η : Configuration}
    (hQN : ∀ N, ContinuousVersion (PN N) (QN N) (ηN N))
    (hQ : ContinuousVersion P Q η) (htight : IsTightMeasureSet (range QN))
    (hFDD : MarginalsConverge atTop (Ioi 0) PN P) : WeakLimit atTop QN Q := by
  apply weakLimit_configurationPathLaws_of_tight_positive_marginals QN Q
    (fun N => (hQN N).1) hQ.1 htight
  intro J hJ f
  have hn (N : ℕ) := (hQN N).pathEvaluation_eq J hJ
  simpa only [hn, hQ.pathEvaluation_eq J hJ] using hFDD J hJ f

/-- A supplied weak path limit has the source positive FDD and the limiting
deterministic initial configuration. This identifies a subsequential limit
as a continuous version without assuming a version in advance. -/
theorem continuousVersion_of_weakLimit_and_marginals
    {PN : ℕ → ConfigurationLaw} {P : ConfigurationLaw}
    {QN : ℕ → ConfigurationPathLaw} {Q : ConfigurationPathLaw}
    {ηN : ℕ → Configuration} {η : Configuration}
    (hQN : ∀ N, ContinuousVersion (PN N) (QN N) (ηN N))
    (hP : IsProbabilityMeasure P) (hQ : IsProbabilityMeasure Q)
    (hweak : WeakLimit atTop QN Q) (hinit : Tendsto ηN atTop (𝓝 η))
    (hFDD : MarginalsConverge atTop (Ioi 0) PN P) : ContinuousVersion P Q η := by
  let : IsProbabilityMeasure P := hP
  let : IsProbabilityMeasure Q := hQ
  let pN : ℕ → ProbabilityMeasure ConfigurationPath := fun N => ⟨QN N, (hQN N).1⟩
  let p : ProbabilityMeasure ConfigurationPath := ⟨Q, hQ⟩
  have ht : Tendsto pN atTop (𝓝 p) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hweak
  have hmap (J : Finset ℝ) (hJ : (↑J : Set ℝ) ⊆ Ioi 0) :
      Q.map (configurationPathEvaluation J) = marginals J P := by
    let r : ProbabilityMeasure (J → Configuration) := ⟨marginals J P, by
      unfold marginals
      apply (Measure.isProbabilityMeasure_map_iff
        (measurable_pi_iff.mpr (fun t : J => measurable_pi_apply t.val)).aemeasurable).mpr
      infer_instance⟩
    have htJ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous pN p ht
      (continuous_configurationPathEvaluation J)
    have hrJ : Tendsto (fun N => (pN N).map (configurationPathEvaluation J)) atTop (𝓝 r) := by
      apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
      intro f
      have hn (N : ℕ) := (hQN N).pathEvaluation_eq J hJ
      change Tendsto (fun N => ∫ ω, f ω ∂(QN N).map (configurationPathEvaluation J)) atTop
        (𝓝 (∫ ω, f ω ∂marginals J P))
      simpa only [hn] using hFDD J hJ f
    exact congrArg (fun μ : ProbabilityMeasure (J → Configuration) =>
      (μ : Measure (J → Configuration))) (tendsto_nhds_unique htJ hrJ)
  have hzeroN (N : ℕ) : (pN N).map (fun x : ConfigurationPath => x 0) = diracProba (ηN N) := by
    let : IsProbabilityMeasure (QN N) := (hQN N).1
    apply ProbabilityMeasure.toMeasure_injective
    change (QN N).map (fun x : ConfigurationPath => x 0) = Measure.dirac (ηN N)
    rw [Measure.map_congr (hQN N).2.1, Measure.map_const, measure_univ, one_smul]
  have ht0 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous pN p ht
    (continuous_eval_const (0 : Time))
  have hη := continuous_diracProba.continuousAt.tendsto.comp hinit
  have he0 : p.map (fun x : ConfigurationPath => x 0) = diracProba η :=
    tendsto_nhds_unique (ht0.congr (fun N => hzeroN N)) hη
  have hm0 : Q.map (fun x : ConfigurationPath => x 0) = Measure.dirac η :=
    congrArg (fun μ : ProbabilityMeasure Configuration => (μ : Measure Configuration)) he0
  refine ⟨hQ, ?_, ?_⟩
  · have ha : ∀ᵐ y ∂Q.map (fun x : ConfigurationPath => x 0), y = η := by
      rw [hm0]
      simp
    exact (ae_map_iff (ContinuousMap.measurable_eval (0 : Time)).aemeasurable
      (measurableSet_eq_fun measurable_id measurable_const)).mp ha
  · intro J hJ
    have hm : Measurable (fun x : ConfigurationPath => fun t : ℝ => x t.toNNReal) :=
      measurable_pi_iff.mpr (fun t => ContinuousMap.measurable_eval t.toNNReal)
    have hmJ : Measurable (fun x : ℝ → Configuration => fun t : J => x t.val) :=
      measurable_pi_iff.mpr (fun t => measurable_pi_apply t.val)
    unfold marginals
    rw [Measure.map_map hmJ hm]
    exact hmap J hJ

/-- Tightness, positive FDD convergence and convergence of the deterministic
initial configurations construct the continuous version and identify the
weak limit of the entire sequence. Path regularity estimates are supplied
solely through tightness, independently of this law-identification argument. -/
theorem exists_continuousVersion_of_tight_marginals
    {PN : ℕ → ConfigurationLaw} {P : ConfigurationLaw}
    {QN : ℕ → ConfigurationPathLaw} {ηN : ℕ → Configuration} {η : Configuration}
    (hQN : ∀ N, ContinuousVersion (PN N) (QN N) (ηN N))
    (hP : IsProbabilityMeasure P) (htight : IsTightMeasureSet (range QN))
    (hinit : Tendsto ηN atTop (𝓝 η))
    (hFDD : MarginalsConverge atTop (Ioi 0) PN P) :
    ∃ Q : ConfigurationPathLaw, ContinuousVersion P Q η ∧ WeakLimit atTop QN Q := by
  let pN : ℕ → ProbabilityMeasure ConfigurationPath := fun N => ⟨QN N, (hQN N).1⟩
  have hc := isCompact_closure_configurationPathProbabilityMeasures_of_tight pN htight
  obtain ⟨p, _hp, φ, hφ, hconv⟩ := hc.tendsto_subseq
    (fun N => subset_closure (mem_range_self N))
  have hw : WeakLimit atTop (fun n => QN (φ n)) (p : ConfigurationPathLaw) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv
  have hsub : MarginalsConverge atTop (Ioi 0) (fun n => PN (φ n)) P :=
    fun J hJ f => (hFDD J hJ f).comp hφ.tendsto_atTop
  have hversion := continuousVersion_of_weakLimit_and_marginals (fun n => hQN (φ n))
    hP p.prop hw (hinit.comp hφ.tendsto_atTop) hsub
  exact ⟨p, hversion, ContinuousVersion.weakLimit_of_tight_marginals hQN hversion htight hFDD⟩

end InfiniteDyson
