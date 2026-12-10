module

public import InfiniteDyson.RestartCountConcentrationLimitTransport

/-! Actual one-time law adapters for the finite count concentration proof,
Assiotis–Li arXiv:2609.26386v1, Lemma 6.11. A determinantal first density
is turned into the finite-coordinate expected-count identity, and the
checked finite moments are transported to the original path laws. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section

theorem measurable_finiteTupleConfiguration
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : ∀ j, Measurable (X j)) :
    Measurable (fun ω => Configuration.ofTuple (fun j => X j ω)) :=
  (Configuration.continuous_ofTuple n).measurable.comp (Measurable.of_eval hX)

theorem integrable_finiteTuple_mass_toReal
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ j, Measurable (X j))
    {A : Set ℝ} (hA : MeasurableSet A) :
    Integrable (fun ω => ((Configuration.ofTuple (fun j => X j ω)).mass A).toReal) μ := by
  classical
  apply Integrable.of_bound
    ((measurable_configuration_mass_apply hA).comp (measurable_finiteTupleConfiguration hX)).ennreal_toReal.aestronglyMeasurable n
  exact Eventually.of_forall (fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    change ((Configuration.ofTuple (fun j => X j ω)).mass A).toReal ≤ (n:ℝ)
    rw [Configuration.ofTuple_mass_eq_card _ hA, ENNReal.toReal_natCast]
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp : (Finset.univ : Finset (Fin n)).card = n))

/-- A supplied actual DPP density gives the defining finite-coordinate
first-density identity, with no additional mean-packing hypothesis. -/
theorem finiteCoordinateFirstDensity_of_determinantal_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ} {S : Set ℝ} {P : ConfigurationLaw} {K : CorrelationKernel}
    (hX : ∀ j, Measurable (X j)) (hP : Determinantal S P K) {t : ℝ} (ht : t ∈ S)
    (hLaw : HasLaw (fun ω => Configuration.ofTuple (fun j => X j ω)) (P.map (fun x => x t)) μ)
    (hi : ∀ u v, IntervalIntegrable (fun y => (K t y t y).re) volume u v)
    (hpos : ∀ y, 0 ≤ (K t y t y).re) :
    FiniteCoordinateFirstDensity μ X (fun y => (K t y t y).re) := by
  intro u v huv
  let A := Icc u v
  have hA : MeasurableSet A := measurableSet_Icc
  have hstat : Measurable (fun ξ : Configuration => ξ.mass A) := measurable_configuration_mass_apply hA
  have hmass : (∫⁻ ω, (Configuration.ofTuple (fun j => X j ω)).mass A ∂μ) =
      ∫⁻ y in A, ENNReal.ofReal (K t y t y).re := by
    rw [hLaw.lintegral_comp hstat.aemeasurable, lintegral_map hstat (measurable_pi_apply t)]
    exact hP.expected_mass_eq_first_intensity ht hA (Metric.isBounded_Icc _ _)
  have hcountInt := integrable_finiteTuple_mass_toReal hX hA (μ := μ)
  have hleft : (∫⁻ ω, (Configuration.ofTuple (fun j => X j ω)).mass A ∂μ) =
      ENNReal.ofReal (∑ j, μ.real {ω | X j ω ∈ A}) := by
    rw [← integral_ofTuple_mass_toReal_eq_sum_prob hX hA,
      ofReal_integral_eq_lintegral_ofReal hcountInt (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))]
    apply lintegral_congr
    intro ω
    exact (ENNReal.ofReal_toReal (by rw [Configuration.ofTuple_mass_eq_card _ hA]; simp)).symm
  have hdi : IntegrableOn (fun y => (K t y t y).re) A :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mp (hi u v)
  have hright : (∫⁻ y in A, ENNReal.ofReal (K t y t y).re) =
      ENNReal.ofReal (∫ y in u..v, (K t y t y).re) := by
    rw [intervalIntegral.integral_of_le huv, ← integral_Icc_eq_integral_Ioc]
    exact (ofReal_integral_eq_lintegral_ofReal hdi (Eventually.of_forall hpos)).symm
  rw [hleft, hright] at hmass
  have hh := congrArg ENNReal.toReal hmass
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun _ _ => measureReal_nonneg)),
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg huv (fun y _ => hpos y))] at hh
  exact hh

/-- A single concentration radius and packing constant control every
finite member, even when the dimensions and coordinate laws vary. -/
theorem uniform_finite_count_moments_of_coordinate_subGaussian
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (P : ι → ConfigurationLaw) (t : ℝ) (n : ι → ℕ) (X : ∀ i, Fin (n i) → Ω → ℝ)
    (density : ι → ℝ → ℝ) {a α C : ℝ}
    (ha : 0 < a) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hC : 0 < C)
    (hX : ∀ i j, Measurable (X i j)) (hsg : ∀ i, FiniteCoordinateSubGaussian (μ i) (X i) a)
    (hi : ∀ i j, Integrable (X i j) (μ i))
    (ho : ∀ i, ∀ᵐ ω ∂μ i, Monotone (fun j => X i j ω))
    (hLaw : ∀ i, HasLaw (fun ω => Configuration.ofTuple (fun j => X i j ω)) (P i |>.map (fun x => x t)) (μ i))
    (hfirst : ∀ i, FiniteCoordinateFirstDensity (μ i) (X i) (density i))
    (hDensityIntegrable : ∀ i u v, IntervalIntegrable (density i) volume u v)
    (hden : ∀ i y, density i y ≤ C*(1+|y|^α)) :
    ∃ D : ℝ, 0 < D ∧ ∀ (p : ℕ), 1 ≤ p → ∀ i L, 1 ≤ L → ∀ s : Bool,
      (∫⁻ x, ENNReal.ofReal (|restartCountDiscrepancy (x t) (density i) s L|^p) ∂P i) ≤
        ENNReal.ofReal (finiteOneSidedMomentConstant p a α D*L^(α*(p:ℝ))) := by
  obtain ⟨R, hR, hsmall⟩ := exists_subGaussian_half_radius ha
  let D := 8*C*(1+R)^(1+α)
  have hD : 0 < D := by dsimp [D]; positivity
  have hpack (i : ι) : FiniteMeanPacking (fun j => ∫ ω, X i j ω ∂μ i) α D :=
    fun x d hd => finite_mean_symmetric_packing_of_subGaussian (hX i) (hsg i) hR hsmall (hfirst i)
      (hDensityIntegrable i) hα hα1 hC.le (hden i) x d hd
  refine ⟨D, hD, ?_⟩
  intro p hp i L hL s
  have hm := measurable_restartCountMoment (density i) s L p
  rw [← lintegral_map hm (measurable_pi_apply t), ← (hLaw i).lintegral_comp hm.aemeasurable]
  exact finite_one_sided_count_moment ha hα hD (hX i) (hsg i) (hi i) (ho i)
    (hpack i) (hfirst i) hp hL s

end
end InfiniteDyson
