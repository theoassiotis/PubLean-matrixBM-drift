module

public import InfiniteDyson.DeterminantalWeakSubsequence
public import InfiniteDyson.DeterminantalUniqueness
public import InfiniteDyson.ConfigurationProjectiveExtension
public import InfiniteDyson.DeterminantalConstruction

/-! Proposition 2.10 assembled from tightness, determinantal uniqueness and
projective extension. Finite weak-limit determinantal identification is the one
explicit remaining input, including the factorial expectation/measurability step. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Topology TopologicalSpace
open scoped Classical ENNReal NNReal BigOperators CompactlySupported

namespace InfiniteDyson
noncomputable section

def emptyConfiguration : Configuration := Configuration.ofTuple (n := 0) Fin.elim0

def padConfiguration (J : Finset ℝ) (x : J → Configuration) (t : ℝ) : Configuration := by
  classical
  exact if ht : t ∈ J then x ⟨t, ht⟩ else emptyConfiguration

theorem measurable_padConfiguration (J : Finset ℝ) : Measurable (padConfiguration J) := by
  classical
  apply Measurable.of_eval
  intro t
  by_cases ht : t ∈ J
  · simpa only [padConfiguration, dite_eq_left ht] using (measurable_pi_apply (⟨t, ht⟩ : J))
  · simpa only [padConfiguration, dite_eq_right ht] using
      (measurable_const : Measurable (fun _ : J → Configuration => emptyConfiguration))

theorem marginals_padConfiguration (J : Finset ℝ) (ν : Measure (J → Configuration)) :
    marginals J (ν.map (padConfiguration J)) = ν := by
  classical
  change (ν.map (padConfiguration J)).map J.restrict = ν
  rw [Measure.map_map (Finset.measurable_restrict J) (measurable_padConfiguration J)]
  have he : J.restrict ∘ padConfiguration J = id := by
    funext x t
    change padConfiguration J x t = x t
    simp only [padConfiguration, dite_eq_left t.property]
  rw [he, Measure.map_id]

/-- The only open input in this module: identify any probability lift of a
finite marginal weak limit as determinantal on that finite time set. This
formulation explicitly includes all factorial-count measurability and expectation
obligations and is independent of values of the lift outside the finite set. -/
def FiniteWeakLimitDeterminantalIdentificationInput : Prop :=
  ∀ (J : Finset ℝ) (P : ℕ → ConfigurationLaw) (KN : ℕ → CorrelationKernel) (K : CorrelationKernel),
    (∀ᶠ N in atTop, Determinantal (↑J : Set ℝ) (P N) (KN N)) →
    (∀ s t : J, Continuous (fun q : ℝ × ℝ => K s q.1 t q.2)) →
    (∀ s t : J, TendstoLocallyUniformly
      (fun N (q : ℝ × ℝ) => KN N s q.1 t q.2)
      (fun q : ℝ × ℝ => K s q.1 t q.2) atTop) →
    ∀ Q : ConfigurationLaw, IsProbabilityMeasure Q →
      WeakLimit atTop (fun N => marginals J (P N)) (marginals J Q) →
      Determinantal (↑J : Set ℝ) Q K

private theorem locallyUniform_comp_atTop
    {E : Type*} [TopologicalSpace E] {fN : ℕ → E → ℂ} {f : E → ℂ}
    (h : TendstoLocallyUniformly fN f atTop) {ψ : ℕ → ℕ}
    (hψ : Tendsto ψ atTop atTop) : TendstoLocallyUniformly (fun N => fN (ψ N)) f atTop := by
  intro U hU q
  obtain ⟨V, hV, hN⟩ := h U hU q
  exact ⟨V, hV, hψ.eventually hN⟩

private theorem exists_finite_padded_limit
    (hID : FiniteWeakLimitDeterminantalIdentificationInput)
    (J : Finset ℝ) (P : ℕ → ConfigurationLaw) (KN : ℕ → CorrelationKernel) (K : CorrelationKernel)
    (hD : ∀ᶠ N in atTop, Determinantal (↑J : Set ℝ) (P N) (KN N))
    (hK : ∀ s t : J, Continuous (fun q : ℝ × ℝ => K s q.1 t q.2))
    (hconv : ∀ s t : J, TendstoLocallyUniformly
      (fun N (q : ℝ × ℝ) => KN N s q.1 t q.2)
      (fun q : ℝ × ℝ => K s q.1 t q.2) atTop) :
    ∃ ν : Measure (J → Configuration), IsProbabilityMeasure ν ∧
      Determinantal (↑J : Set ℝ) (ν.map (padConfiguration J)) K := by
  obtain ⟨N₀, hp, ht⟩ := determinantal_marginals_eventually_tight J P KN K hD hK hconv
  obtain ⟨ν, hν, φ, hφ, hw⟩ := exists_weak_subsequence_of_tight
    (fun n => marginals J (P (n + N₀))) (fun n => hp _ (by omega)) ht
  let ψ := fun n => φ n + N₀
  have hψ : Tendsto ψ atTop atTop := (tendsto_add_atTop_nat N₀).comp hφ.tendsto_atTop
  have hpad : IsProbabilityMeasure (ν.map (padConfiguration J)) := by
    let : IsProbabilityMeasure ν := hν
    exact (Measure.isProbabilityMeasure_map_iff (measurable_padConfiguration J).aemeasurable).mpr hν
  refine ⟨ν, hν, hID J (fun n => P (ψ n)) (fun n => KN (ψ n)) K
    (hψ.eventually hD) hK (fun s t => locallyUniform_comp_atTop (hconv s t) hψ) _ hpad ?_⟩
  rw [marginals_padConfiguration]
  exact hw



theorem finite_marginals_weakLimit_of_identification
    (hID : FiniteWeakLimitDeterminantalIdentificationInput)
    (J : Finset ℝ) (P : ℕ → ConfigurationLaw) (KN : ℕ → CorrelationKernel) (K : CorrelationKernel)
    (hD : ∀ᶠ N in atTop, Determinantal (↑J : Set ℝ) (P N) (KN N))
    (hK : ∀ s t : J, Continuous (fun q : ℝ × ℝ => K s q.1 t q.2))
    (hconv : ∀ s t : J, TendstoLocallyUniformly
      (fun N (q : ℝ × ℝ) => KN N s q.1 t q.2)
      (fun q : ℝ × ℝ => K s q.1 t q.2) atTop)
    {Q : ConfigurationLaw} (hQ : Determinantal (↑J : Set ℝ) Q K) :
    WeakLimit atTop (fun N => marginals J (P N)) (marginals J Q) := by
  intro f
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨N₀, hp, ht⟩ := determinantal_marginals_eventually_tight J
    (fun n => P (ns n)) (fun n => KN (ns n)) K (hns.eventually hD) hK
    (fun s t => locallyUniform_comp_atTop (hconv s t) hns)
  obtain ⟨ν, hν, φ, hφ, hw⟩ := exists_weak_subsequence_of_tight
    (fun n => marginals J (P (ns (n + N₀)))) (fun n => hp _ (by omega)) ht
  let ψ := fun n => φ n + N₀
  have hψ : Tendsto ψ atTop atTop := (tendsto_add_atTop_nat N₀).comp hφ.tendsto_atTop
  let R := ν.map (padConfiguration J)
  have hRprob : IsProbabilityMeasure R := by
    let : IsProbabilityMeasure ν := hν
    exact (Measure.isProbabilityMeasure_map_iff (measurable_padConfiguration J).aemeasurable).mpr hν
  have hR : Determinantal (↑J : Set ℝ) R K := hID J
    (fun n => P (ns (ψ n))) (fun n => KN (ns (ψ n))) K ((hns.comp hψ).eventually hD)
    hK (fun s t => locallyUniform_comp_atTop (hconv s t) (hns.comp hψ)) R hRprob (by
      rw [show marginals J R = ν from marginals_padConfiguration J ν]
      exact hw)
  have he : ν = marginals J Q := by
    rw [← marginals_padConfiguration J ν]
    exact hR.sameLawOn hQ J Subset.rfl
  refine ⟨ψ, ?_⟩
  simpa only [he] using hw f

theorem marginals_restrict₂ (Q : ConfigurationLaw) {I J : Finset ℝ} (hJI : J ⊆ I) :
    (marginals I Q).map (Finset.restrict₂ (π := fun _ : ℝ => Configuration) hJI) =
      marginals J Q := by
  change (Q.map I.restrict).map (Finset.restrict₂ (π := fun _ : ℝ => Configuration) hJI) = Q.map J.restrict
  rw [Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : ℝ => Configuration) hJI)
    (Finset.measurable_restrict I)]
  rfl

/-- Padding outside `S` is coherent under finite restriction. All identities
are identities of pushforwards; no uncountable exceptional-set intersection is used. -/
theorem marginals_padded_filter (S : Set ℝ) (I J : Finset ℝ) (hIJ : I ⊆ J)
    (ν : Measure ({t ∈ J | t ∈ S} → Configuration)) :
    marginals I (ν.map (padConfiguration {t ∈ J | t ∈ S})) =
      (marginals {t ∈ I | t ∈ S} (ν.map (padConfiguration {t ∈ J | t ∈ S}))).map
        (fun x : {t ∈ I | t ∈ S} → Configuration => fun t : I =>
          padConfiguration {t ∈ I | t ∈ S} x t) := by
  classical
  let L := J.filter (fun t => t ∈ S)
  let K := I.filter (fun t => t ∈ S)
  let H : (K → Configuration) → I → Configuration := fun x t => padConfiguration K x t
  have hH : Measurable H :=
    (Finset.measurable_restrict I).comp (measurable_padConfiguration K)
  change (ν.map (padConfiguration L)).map I.restrict =
    ((ν.map (padConfiguration L)).map K.restrict).map H
  rw [Measure.map_map (Finset.measurable_restrict I) (measurable_padConfiguration L),
    Measure.map_map hH (Finset.measurable_restrict K),
    Measure.map_map (hH.comp (Finset.measurable_restrict K)) (measurable_padConfiguration L)]
  congr 1
  funext x t
  change padConfiguration L x t = padConfiguration K (fun s : K => padConfiguration L x s) t
  by_cases ht : (t : ℝ) ∈ S
  · have htK : (t : ℝ) ∈ K := Finset.mem_filter.mpr ⟨t.property, ht⟩
    have htL : (t : ℝ) ∈ L := Finset.mem_filter.mpr ⟨hIJ t.property, ht⟩
    simp only [padConfiguration, dite_eq_left htK, dite_eq_left htL]
  · have htK : (t : ℝ) ∉ K := fun h => ht (Finset.mem_filter.mp h).2
    have htL : (t : ℝ) ∉ L := fun h => ht (Finset.mem_filter.mp h).2
    simp only [padConfiguration, dite_eq_right htK, dite_eq_right htL]

/-- Proposition 2.10 with exactly one explicit finite weak-limit identification
input. Consistency, probability extension, determinantal uniqueness and full
finite-marginal convergence are discharged here. -/
theorem determinantalKernelLimitInput_of_finite_identification
    (hID : FiniteWeakLimitDeterminantalIdentificationInput) : DeterminantalKernelLimitInput := by
  classical
  intro S P KN K hD hK hconv
  let L := fun J : Finset ℝ => J.filter (fun t => t ∈ S)
  have hLS (J : Finset ℝ) : (↑(L J) : Set ℝ) ⊆ S :=
    fun _ ht => (Finset.mem_filter.mp ht).2
  have hex (J : Finset ℝ) : ∃ ν : Measure (L J → Configuration), IsProbabilityMeasure ν ∧
      Determinantal (↑(L J) : Set ℝ) (ν.map (padConfiguration (L J))) K :=
    exists_finite_padded_limit hID (L J) P KN K (hD (L J) (hLS J))
      (fun s t => hK s (hLS J s.property) t (hLS J t.property))
      (fun s t => hconv (L J) (hLS J) s s.property t t.property)
  choose ν hν hνD using hex
  let R := fun J => (ν J).map (padConfiguration (L J))
  have hR (J) : Determinantal (↑(L J) : Set ℝ) (R J) K := hνD J
  let μ := fun J => marginals J (R J)
  let (J : Finset ℝ) : IsProbabilityMeasure (μ J) := by
    let : IsProbabilityMeasure (R J) := (hR J).1
    exact isProbabilityMeasure_marginals J (R J)
  have hcons : IsProjectiveMeasureFamily (α := fun _ : ℝ => Configuration) μ := by
    intro I J hJI
    change marginals J (R J) =
      (marginals I (R I)).map (Finset.restrict₂ (π := fun _ : ℝ => Configuration) hJI)
    rw [marginals_restrict₂]
    have hLJI : L J ⊆ L I := by
      intro t ht
      exact Finset.mem_filter.mpr ⟨hJI (Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2⟩
    have he : marginals (L J) (R J) = marginals (L J) (R I) :=
      (hR J).sameLawOn ((hR I).restrict_times hLJI) (L J) Subset.rfl
    change marginals J ((ν J).map (padConfiguration (L J))) =
      marginals J ((ν I).map (padConfiguration (L I)))
    rw [marginals_padded_filter S J J Subset.rfl (ν J),
      marginals_padded_filter S J I hJI (ν I)]
    exact congrArg (fun ξ => ξ.map (fun x : L J → Configuration => fun t : J =>
      padConfiguration (L J) x t)) he
  obtain ⟨Q, hQprob, hQm⟩ := exists_configurationLaw_of_projectiveFamily μ hcons
  have hQconv : MarginalsConverge atTop S P Q := by
    intro J hJ
    have hL : L J = J := Finset.filter_eq_self.mpr (fun _ ht => hJ ht)
    have hRJ : Determinantal (↑J : Set ℝ) (R J) K := by simpa only [hL] using hR J
    rw [hQm J]
    exact finite_marginals_weakLimit_of_identification hID J P KN K (hD J hJ)
      (fun s t => hK s (hJ s.property) t (hJ t.property))
      (fun s t => hconv J hJ s s.property t t.property) hRJ
  have hQfinite (J : Finset ℝ) (hJ : (↑J : Set ℝ) ⊆ S) :
      Determinantal (↑J : Set ℝ) Q K := hID J P KN K (hD J hJ)
        (fun s t => hK s (hJ s.property) t (hJ t.property))
        (fun s t => hconv J hJ s s.property t t.property) Q hQprob (hQconv J hJ)
  have hQ : Determinantal S Q K := by
    refine ⟨hQprob, ?_, fun J hJ n => (hQfinite J hJ).2.2 J Subset.rfl n⟩
    intro s hs t ht
    have hc := hK s hs t ht
    exact ⟨hc.measurable, fun C hC => by
      obtain ⟨M, hM⟩ := (hC.image hc).isBounded.exists_norm_le
      exact ⟨M, fun q hq => hM _ (mem_image_of_mem _ hq)⟩⟩
  exact ⟨Q, hQ, fun R hR => hR.sameLawOn hQ, hQconv⟩

end
end InfiniteDyson
