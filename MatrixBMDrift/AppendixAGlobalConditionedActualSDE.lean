module

public import MatrixBMDrift.AppendixAGlobalConditionedLampertiPath
public import MatrixBMDrift.AppendixAGlobalConditionedInverseLampertiReceiving
public import MatrixBMDrift.AppendixAGlobalConditionedBrownianCharacterization

/-! Final receiving bridge on the actual conditioned ensemble space.
The sole stochastic input is the Brownian contract of the literal recovered
Lamperti drivers in the original observation filtration. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- The actual safe observed row is adapted, continuous almost surely,
starts at the prescribed state and remains in the chamber on every path.
It agrees with the original observation uniformly in time almost surely. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_safe_observation_data
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hI : D.interval=Ioi 0)
    {n : ℕ} (rate x : Row n) (hr : ∀ i, 0≤rate i) (hx : x∈positiveChamber n) :
    let Q := ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
    let Y := fun t w => appendixSafeRow D x (observe t w)
    StronglyAdapted (appendixObservationFiltration n) Y ∧
      (∀ᵐ w ∂Q, Continuous (fun t => Y t w)) ∧
      (Y 0=ᵐ[Q] (fun _ => x)) ∧ (∀ w t, Y t w∈positiveChamber n) ∧
      (∀ᵐ w ∂Q, ∀ t, Y t w=observe t w) := by
  dsimp only
  have hxI : x∈orderedIn D.interval n := by simpa only [hI,positiveChamber] using hx
  have hEq := appendixSafeRow_ae_observe D rate x
  refine ⟨(appendixSafeRow_progressively_measurable D x
    (continuous_id.continuousOn : ContinuousOn (id : Row n → Row n) (orderedIn D.interval n))).stronglyAdapted,?_,?_,?_,hEq⟩
  · filter_upwards [hEq] with w hw
    have hc : Continuous (fun t => observe t w) := continuous_pi fun i => (w i).property
    convert hc using 1
    funext t
    exact hw t
  · filter_upwards [(independentLaw_ae_start hD hr hxI.1).filter_mono
      ProbabilityTheory.cond_absolutelyContinuous.ae_le] with w hw
    rw [hw,appendixSafeRow_eq_of_mem hxI]
  · intro w t
    simpa only [hI,positiveChamber] using appendixSafeRow_mem hxI (observe t w)

/-- The normalized identity for the actual safe observation and literal
recovered Brownian is algebraic, with no stochastic equation premise. -/
theorem appendixConditioned_normalized_identity
    {D : DiffusionFamily} {n : ℕ} (rate x : Row n)
    (i : Fin n) (t : Time) (w : EnsemblePath n) :
    scalarLampertiPrimitive D.a (x i) (appendixSafeRow D x (observe t w) i)=
      scalarLampertiPrimitive D.a (x i) (x i)+appendixRecoveredBrownian D rate x i t w+
        appendixTimePrimitive (fun r v => appendixLampertiDrift D rate x
          (appendixSafeRow D x (observe r v)) i) t w := by
  simp only [scalarLampertiPrimitive,intervalIntegral.integral_same,zero_add,
    appendixRecoveredBrownian]
  ring

/-- A Brownian contract for the actual recovered driver yields the literal
original-coordinate local-canonical SDE for the safe observed row under the
actual eternally conditioned law. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_localCanonical_of_brownianContract
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (hI : D.interval=Ioi 0) (he : EntranceZeroNaturalInfinity D.a D.b)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0≤rate i)
    (x : Row n) (hx : x∈positiveChamber n)
    (hBrownian : AppendixBrownianDriverContract
      (ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval))
      (appendixObservationFiltration n) (fun t w i => appendixRecoveredBrownian D rate x i t w)) :
    let Q := ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
    let : IsProbabilityMeasure Q := hD.appendixConditioned_probability hAO rate horder hr x (hI ▸ hx)
    IsAppendixLocalCanonicalSolution (appendixRecoveredBrownian D rate x) hBrownian.brownian
      (appendixObservationFiltration n)
      (fun i t => (continuous_apply i).comp_stronglyMeasurable (hBrownian.adapted t))
      hBrownian.increment_past (appendixSingularDrift D rate) (appendixDiffusionCoefficient D)
      (fun _ => x) (fun t w => appendixSafeRow D x (observe t w)) := by
  dsimp only
  let Q := ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
  have hxI : x∈orderedIn D.interval n := by simpa only [hI,positiveChamber] using hx
  let : IsProbabilityMeasure Q := hD.appendixConditioned_probability hAO rate horder hr x hxI
  obtain ⟨hYa,hYc,hY0,hYch,_⟩ := hD.appendixConditioned_safe_observation_data hI rate x hr hx
  exact hD.appendix_localCanonical_of_lampertiTimePrimitive hI he rate horder hr x hx
    (appendixRecoveredBrownian D rate x) hBrownian.brownian (appendixObservationFiltration n)
    (fun i t => (continuous_apply i).comp_stronglyMeasurable (hBrownian.adapted t))
    hBrownian.increment_past _ hYa hYc hY0 hYch
    (fun i => ae_of_all _ fun w t => appendixConditioned_normalized_identity rate x i t w)

/-- The actual eternally conditioned observation is the unique global
strong Appendix-A solution on its original ensemble basis once the literal
recovered driver has the Brownian contract. No supplied Itô/readout premise
is required. The comparison is uniform over all times. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_globalSDE_of_brownianContract
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (hI : D.interval=Ioi 0) (he : EntranceZeroNaturalInfinity D.a D.b)
    {n : ℕ} (hn : 0<n) (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0≤rate i)
    (hYW : ∀ i, YamadaWatanabe D.a (wideDrift D.a D.b (D.eigenfunction (rate i))))
    (x : Row n) (hx : x∈positiveChamber n)
    (hBrownian : AppendixBrownianDriverContract
      (ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval))
      (appendixObservationFiltration n) (fun t w i => appendixRecoveredBrownian D rate x i t w)) :
    let Q := ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
    let : IsProbabilityMeasure Q := hD.appendixConditioned_probability hAO rate horder hr x (hI ▸ hx)
    ∃ S : AppendixMaximalLocalSDE D rate x (appendixRecoveredBrownian D rate x) hBrownian.brownian
      (appendixObservationFiltration n)
      (fun i t => (continuous_apply i).comp_stronglyMeasurable (hBrownian.adapted t)) hBrownian.increment_past,
      StronglyAdapted (appendixObservationFiltration n) S.path ∧
      StronglyAdapted (appendixObservationFiltration n) S.noise ∧
      (∀ᵐ w ∂Q, S.lifetime w=⊤) ∧ (∀ᵐ w ∂Q, ∀ t, S.path t w=observe t w) ∧
      ∀ R : AppendixMaximalLocalSDE D rate x (appendixRecoveredBrownian D rate x) hBrownian.brownian
        (appendixObservationFiltration n)
        (fun i t => (continuous_apply i).comp_stronglyMeasurable (hBrownian.adapted t)) hBrownian.increment_past,
        ∀ᵐ w ∂Q, R.lifetime w=⊤ ∧ ∀ t,
          S.path t w=R.path t w ∧ S.noise t w=R.noise t w := by
  dsimp only
  let Q := ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
  have hxI : x∈orderedIn D.interval n := by simpa only [hI,positiveChamber] using hx
  let : IsProbabilityMeasure Q := hD.appendixConditioned_probability hAO rate horder hr x hxI
  obtain ⟨hYa,hYc,hY0,hYch,hRead⟩ := hD.appendixConditioned_safe_observation_data hI rate x hr hx
  obtain ⟨S,hSa,hNa,hLife,hPath,hUnique⟩ := hD.exists_unique_appendix_globalSDE_of_lampertiTimePrimitive
    hAO hI he hn rate horder hr hYW x hx (appendixRecoveredBrownian D rate x) hBrownian.brownian
    (appendixObservationFiltration n)
    (fun i t => (continuous_apply i).comp_stronglyMeasurable (hBrownian.adapted t))
    hBrownian.increment_past hBrownian.cross_increment
    (fun i j _ s t hst => hBrownian.pair_increment_past i j s t hst)
    _ hYa hYc hY0 hYch
    (fun i => ae_of_all _ fun w t => appendixConditioned_normalized_identity rate x i t w)
  refine ⟨S,hSa,hNa,hLife,?_,hUnique⟩
  filter_upwards [hPath,hRead] with w hp hr t
  exact (hp t).trans (hr t)

end MatrixBMDrift
