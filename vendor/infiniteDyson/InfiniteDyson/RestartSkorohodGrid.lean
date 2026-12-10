module

public import InfiniteDyson.RestartSkorohodSubsequence




@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace InfiniteDyson
noncomputable section




theorem MarginalsConverge.weakLimit_grid
    {T : Type*} [Fintype T] {S : Set ℝ}
    {PN : ℕ → ConfigurationLaw} {P : ConfigurationLaw}
    (h : MarginalsConverge atTop S PN P)
    (times : T → ℝ) (ht : ∀ i, times i ∈ S) :
    WeakLimit atTop (fun n => (PN n).map (fun x i => x (times i)))
      (P.map (fun x i => x (times i))) := by
  classical
  let J : Finset ℝ := Finset.univ.image times
  let e (i : T) : J := ⟨times i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hJS : (↑J : Set ℝ) ⊆ S := by
    intro t htJ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp htJ
    exact ht i
  have hJm : Measurable (fun x : ℝ → Configuration => fun j : J => x j) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply (j : ℝ)
  have hTm : Measurable (fun x : ℝ → Configuration => fun i : T => x (times i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (times i)
  intro φ
  let f : (J → Configuration) →ᵇ ℝ :=
    φ.compContinuous ⟨fun x i => x (e i), continuous_pi fun i => continuous_apply (e i)⟩
  have he (Q : ConfigurationLaw) : (∫ y, f y ∂marginals J Q) =
      ∫ y, φ y ∂Q.map (fun x i => x (times i)) := by
    rw [marginals, integral_map hJm.aemeasurable f.continuous.measurable.aestronglyMeasurable,
      integral_map hTm.aemeasurable φ.continuous.measurable.aestronglyMeasurable]
    rfl
  simpa only [he] using h J hJS f

/-- Genuine vague finite-grid copies converge almost surely along one
strictly increasing subsequence. No auxiliary Polish topology is substituted. -/
theorem MarginalsConverge.exists_subsequence_coupled_grid
    {T : Type} [Fintype T] {S : Set ℝ}
    {PN : ℕ → ConfigurationLaw} {P : ConfigurationLaw}
    [∀ n, IsProbabilityMeasure (PN n)] [IsProbabilityMeasure P]
    (h : MarginalsConverge atTop S PN P)
    (times : T → ℝ) (ht : ∀ i, times i ∈ S) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∃ Y : ℕ → (T → Configuration) × unitInterval → (T → Configuration),
        (∀ n, Measurable (Y n)) ∧
        (∀ n, HasLaw (Y n) ((PN (ns n)).map (fun x i => x (times i)))
          ((P.map (fun x i => x (times i))).prod volume)) ∧
        HasLaw Prod.fst (P.map (fun x i => x (times i)))
          ((P.map (fun x i => x (times i))).prod (volume : Measure unitInterval)) ∧
        ∀ᵐ z ∂(P.map (fun x i => x (times i))).prod (volume : Measure unitInterval),
          Tendsto (fun n => Y n z) atTop (𝓝 z.1) := by
  letI : Nonempty Configuration := ⟨Configuration.ofTuple (fun i : Fin 0 => Fin.elim0 i)⟩
  letI : MetricSpace (T → Configuration) := TopologicalSpace.metrizableSpaceMetric _
  have hm : Measurable (fun x : ℝ → Configuration => fun i : T => x (times i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (times i)
  let Q : ProbabilityMeasure (T → Configuration) :=
    ⟨P.map (fun x i => x (times i)), (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance⟩
  let QN : ℕ → ProbabilityMeasure (T → Configuration) := fun n =>
    ⟨(PN n).map (fun x i => x (times i)), (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance⟩
  have hQ : Tendsto QN atTop (𝓝 Q) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr (h.weakLimit_grid times ht)
  exact exists_subsequence_ae_tendsto_of_probabilityMeasure_tendsto hQ

end
end InfiniteDyson
