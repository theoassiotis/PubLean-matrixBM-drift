module

public import MatrixBMDrift.AppendixAGlobalConditionedLampertiCharacteristic
public import MatrixBMDrift.AppendixAGlobalConditionedSpectralExhaustion
public import MatrixBMDrift.AppendixAGlobalConditionedActualSDE

/-! Identification of the actual conditioned path with the global Appendix-A
SDE, using its original time, filtration, and independent recovered drivers. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open scoped NNReal ENNReal Topology BigOperators

namespace MatrixBMDrift

/-- The drift-corrected Lamperti coordinates on the actual conditioned
space are independent standard Brownian drivers in its original history. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_recoveredBrownian
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (hI : D.interval = Ioi 0) (he : EntranceZeroNaturalInfinity D.a D.b)
    {n : ℕ} (hn : 0 < n) (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x : Row n) (hx : x ∈ positiveChamber n) :
    AppendixBrownianDriverContract
      (ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval))
      (appendixObservationFiltration n) (fun t w i => appendixRecoveredBrownian D rate x i t w) := by
  let B (t : Time) (w : EnsemblePath n) : Row n := fun i => appendixRecoveredBrownian D rate x i t w
  have hxI : x ∈ orderedIn D.interval n := hI ▸ hx
  let := hD.appendixConditioned_probability hAO rate horder hr x hxI
  have hBa : StronglyAdapted (appendixObservationFiltration n) B := by
    intro t
    letI : MeasurableSpace (EnsemblePath n) := (appendixObservationFiltration n) t
    have hBm : Measurable (B t) :=
      Measurable.of_eval fun i =>
        (hD.appendixRecoveredBrownian_adapted hI he rate x horder hr hxI i t).measurable
    exact hBm.stronglyMeasurable
  have hM := hD.appendixBrownianSpectral_martingale_of_chart_exit_versions hAO hI hn rate horder hr x hxI B hBa
  apply appendixBrownianDrivers_of_spectral_martingales (appendixObservationFiltration n) B hBa
    (hD.appendixRecoveredBrownian_continuous_ae hI he rate x horder hr hxI)
    (hD.appendixRecoveredBrownian_zero_ae rate x hr hxI)
  apply hM
  intro T θ
  filter_upwards [eventually_mem_appendixCompactChart x hx] with k hk
  let l : Row n := fun _ => 1 / ((k : ℝ)+1)
  let u : Row n := fun _ => (k : ℝ)+1
  have hlu (i : Fin n) : l i ≤ u i := (hk.1 i).1.trans (hk.1 i).2
  have hseg (i : Fin n) : Icc (l i) (u i) ⊆ D.interval := by
    intro z hz
    rw [hI]
    exact (by positivity : 0 < 1 / ((k : ℝ)+1)).trans_le hz.1
  have hch : appendixCompactChart n k ⊆ orderedIn D.interval n :=
    fun _ hy => hI ▸ appendixCompactChart_subset_positiveChamber n k hy
  exact hD.exists_appendixConditioned_stopped_lamperti_spectral hAO hI he rate horder hr
    x l u θ hlu hseg (appendixCompactChart n k) (isCompact_appendixCompactChart n k) hk
    (fun _ hy i => hy.1 i)
    (hch.trans (hD.orderedIn_subset_appendixRegularDomain hAO rate horder hr)) hch T

/-- The true conditioned path satisfies the original Itô equation with the
literal recovered Brownian drivers, without a supplied martingale premise. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_localCanonical
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (hI : D.interval = Ioi 0) (he : EntranceZeroNaturalInfinity D.a D.b)
    {n : ℕ} (hn : 0 < n) (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x : Row n) (hx : x ∈ positiveChamber n) :
    let Q := ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
    let : IsProbabilityMeasure Q := hD.appendixConditioned_probability hAO rate horder hr x (hI ▸ hx)
    let H := hD.appendixConditioned_recoveredBrownian hAO hI he hn rate horder hr x hx
    IsAppendixLocalCanonicalSolution (appendixRecoveredBrownian D rate x) H.brownian
      (appendixObservationFiltration n)
      (fun i t => (continuous_apply i).comp_stronglyMeasurable (H.adapted t))
      H.increment_past (appendixSingularDrift D rate) (appendixDiffusionCoefficient D)
      (fun _ => x) (fun t w => appendixSafeRow D x (observe t w)) :=
  hD.appendixConditioned_localCanonical_of_brownianContract hAO hI he rate horder hr x hx
    (hD.appendixConditioned_recoveredBrownian hAO hI he hn rate horder hr x hx)

/-- The actual eternally conditioned paths and the global singular SDE from
Appendix A agree on one probability-one event at every time. All Brownian
inputs are constructed on the original conditioned space. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_globalSDE
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (hI : D.interval = Ioi 0) (he : EntranceZeroNaturalInfinity D.a D.b)
    {n : ℕ} (hn : 0 < n) (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hYW : ∀ i, YamadaWatanabe D.a (wideDrift D.a D.b (D.eigenfunction (rate i))))
    (x : Row n) (hx : x ∈ positiveChamber n) :
    let Q := ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
    let : IsProbabilityMeasure Q := hD.appendixConditioned_probability hAO rate horder hr x (hI ▸ hx)
    let H := hD.appendixConditioned_recoveredBrownian hAO hI he hn rate horder hr x hx
    ∃ S : AppendixMaximalLocalSDE D rate x (appendixRecoveredBrownian D rate x) H.brownian
      (appendixObservationFiltration n)
      (fun i t => (continuous_apply i).comp_stronglyMeasurable (H.adapted t)) H.increment_past,
      StronglyAdapted (appendixObservationFiltration n) S.path ∧
      StronglyAdapted (appendixObservationFiltration n) S.noise ∧
      (∀ᵐ w ∂Q, S.lifetime w = ⊤) ∧ (∀ᵐ w ∂Q, ∀ t, S.path t w = observe t w) ∧
      ∀ R : AppendixMaximalLocalSDE D rate x (appendixRecoveredBrownian D rate x) H.brownian
        (appendixObservationFiltration n)
        (fun i t => (continuous_apply i).comp_stronglyMeasurable (H.adapted t)) H.increment_past,
        ∀ᵐ w ∂Q, R.lifetime w = ⊤ ∧ ∀ t,
          S.path t w = R.path t w ∧ S.noise t w = R.noise t w :=
  hD.appendixConditioned_globalSDE_of_brownianContract hAO hI he hn rate horder hr hYW x hx
    (hD.appendixConditioned_recoveredBrownian hAO hI he hn rate horder hr x hx)

end MatrixBMDrift
