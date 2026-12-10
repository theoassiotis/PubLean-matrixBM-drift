module

public import InfiniteDyson.DenseWegnerExpectedCount
public import InfiniteDyson.RestartCountConcentrationLawAssembly
public import InfiniteDyson.FiniteDysonChamberProcess
public import InfiniteDyson.FiniteDysonRestart

/-! Actual measurable ordered tuples and the original finite Dyson laws
for the scalar hit-to-expectation passage in APSSS v4 §4. The sole analytic
input here is the explicit interval-hit estimate for the original law. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology
namespace InfiniteDyson
noncomputable section

/-- The original one-time law represented by an actual measurable ordered
finite tuple satisfies the expected-count estimate. Ordering supplies
simplicity; the same constant from the original-law hit estimate is retained. -/
theorem expected_Ioc_count_le_of_ordered_tuple_law
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Q : Measure Configuration)
    {n : ℕ} (X : Fin n → Ω → ℝ) (hX : ∀ j, Measurable (X j))
    (horder : ∀ᵐ ω ∂μ, StrictMono (fun j => X j ω))
    (hLaw : HasLaw (fun ω => Configuration.ofTuple (fun j => X j ω)) Q μ)
    {K : ℝ} (hK : 0 ≤ K)
    (hhit : ∀ a b : ℝ, a < b → Q (wegnerIntervalHit a b) ≤ ENNReal.ofReal (K*(b-a)))
    {a b : ℝ} (hab : a ≤ b) :
    (∫⁻ ξ, ξ.mass (Ioc a b) ∂Q) ≤ ENNReal.ofReal (K*(b-a)) := by
  let Z := fun ω => Configuration.ofTuple (fun j => X j ω)
  have hZ : Measurable Z := measurable_finiteTupleConfiguration hX
  have hf (N : ℕ) : Measurable (fun ω => wegnerPartitionOccupancy (Z ω) a b N) :=
    (measurable_wegnerPartitionOccupancy a b N).comp hZ
  have hconv : ∀ᵐ ω ∂μ, Tendsto (fun N => wegnerPartitionOccupancy (Z ω) a b N)
      atTop (𝓝 ((Z ω).mass (Ioc a b))) := by
    filter_upwards [horder] with ω hω
    exact tendsto_const_nhds.congr'
      ((wegnerPartitionOccupancy_eventually_eq_of_injective (fun j => X j ω)
        hω.injective hab).mono (fun _ h => h.symm))
  have hBound (N : ℕ) : (∫⁻ ω, wegnerPartitionOccupancy (Z ω) a b N ∂μ) ≤
      ENNReal.ofReal (K*(b-a)) := by
    rw [hLaw.lintegral_comp (measurable_wegnerPartitionOccupancy a b N).aemeasurable]
    exact lintegral_wegnerPartitionOccupancy_le_of_hit_bound Q hK hhit hab N
  rw [← hLaw.lintegral_comp (measurable_configuration_mass_apply measurableSet_Ioc).aemeasurable]
  have he : (fun ω => liminf (fun N => wegnerPartitionOccupancy (Z ω) a b N) atTop) =ᵐ[μ]
      (fun ω => (Z ω).mass (Ioc a b)) := hconv.mono (fun _ h => h.liminf_eq)
  rw [← lintegral_congr_ae he]
  exact (lintegral_liminf_le hf).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall hBound))

/-- Native finite simple Dyson laws satisfy the expected-count estimate
from precisely their own one-time interval-hit estimate. The SDE witness
internally supplies the measurable strictly ordered tuple and law identity. -/
theorem FiniteSimpleDysonLaw.expected_Ioc_count_le_of_interval_hit_bound
    {ξ : Configuration} {P : ConfigurationLaw} (hFinite : FiniteSimpleDysonLaw ξ P)
    (T : Time) {K : ℝ} (hK : 0 ≤ K)
    (hhit : ∀ a b : ℝ, a < b → P {η | (η (T:ℝ)).mass (Ioc a b) ≠ 0} ≤
      ENNReal.ofReal (K*(b-a)))
    {a b : ℝ} (hab : a ≤ b) :
    (∫⁻ η, (η (T:ℝ)).mass (Ioc a b) ∂P) ≤ ENNReal.ofReal (K*(b-a)) := by
  obtain ⟨_, _, I, x, _, _, μ, hμ, F, X, f, _, hX, hf, hfc, hfp⟩ := hFinite
  letI : IsProbabilityMeasure μ := hμ
  let e := I.orderIsoOfFin rfl
  have hmeas (j : Fin I.card) : Measurable (fun ω => X (e j) T ω) :=
    (hX.1 _ (e j).property T).mono (F.le T) le_rfl
  have hLaw : HasLaw (fun ω => Configuration.ofTuple (fun j => X (e j) T ω))
      (P.map (fun η => η (T:ℝ))) μ := by
    refine ⟨(measurable_finiteTupleConfiguration hmeas).aemeasurable, ?_⟩
    have he : (fun ω => Configuration.ofTuple (fun j => X (e j) T ω)) =ᵐ[μ]
        (fun ω => f ω (T:ℝ)) := by
      filter_upwards [hfc] with ω hω
      apply Configuration.ext_mass
      exact (configuration_ofTuple_mass_of_orderIso e (fun i => X i T ω)).trans (hω T).symm
    calc
      _ = μ.map (fun ω => f ω (T:ℝ)) := Measure.map_congr he
      _ = (μ.map f).map (fun η => η (T:ℝ)) :=
        (Measure.map_map (measurable_pi_apply (T:ℝ)) hf).symm
      _ = _ := hfp.map_configuration_eval (show (T:ℝ) ∈ Ici 0 from T.property)
  have horder : ∀ᵐ ω ∂μ, StrictMono (fun j : Fin I.card => X (e j) T ω) := by
    filter_upwards [hX.2] with ω hω
    exact fun i j hij => hω.2.1 T _ _ (e i).property (e j).property (e.strictMono hij)
  rw [← lintegral_map (measurable_configuration_mass_apply measurableSet_Ioc) (measurable_pi_apply (T:ℝ))]
  apply expected_Ioc_count_le_of_ordered_tuple_law μ _ _ hmeas horder hLaw hK
    (fun u v huv => ?_) hab
  rw [Measure.map_apply (measurable_pi_apply (T:ℝ)) (measurableSet_wegnerIntervalHit u v)]
  exact hhit u v huv

/-- APSSS (4.3) is stated for closed intervals. Its bound also controls
the disjoint half-open cells, without any endpoint non-atomicity premise. -/
theorem FiniteSimpleDysonLaw.expected_Ioc_count_le_of_closed_interval_hit_bound
    {ξ : Configuration} {P : ConfigurationLaw} (hFinite : FiniteSimpleDysonLaw ξ P)
    (T : Time) {K : ℝ} (hK : 0 ≤ K)
    (hhit : ∀ a b : ℝ, a < b → P {η | (η (T:ℝ)).mass (Icc a b) ≠ 0} ≤
      ENNReal.ofReal (K*(b-a)))
    {a b : ℝ} (hab : a ≤ b) :
    (∫⁻ η, (η (T:ℝ)).mass (Ioc a b) ∂P) ≤ ENNReal.ofReal (K*(b-a)) := by
  apply hFinite.expected_Ioc_count_le_of_interval_hit_bound T hK (fun u v huv => ?_) hab
  have hsub : {η : ℝ → Configuration | (η (T:ℝ)).mass (Ioc u v) ≠ 0} ⊆
      {η | (η (T:ℝ)).mass (Icc u v) ≠ 0} := by
    intro η hη hz
    apply hη
    apply le_antisymm _ bot_le
    calc
      _ ≤ (η (T:ℝ)).mass (Icc u v) := measure_mono Ioc_subset_Icc_self
      _ = 0 := hz
  exact (measure_mono (μ := P) hsub).trans (hhit u v huv)

end
end InfiniteDyson
