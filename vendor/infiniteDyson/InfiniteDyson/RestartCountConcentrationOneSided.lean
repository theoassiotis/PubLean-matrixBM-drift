module

public import InfiniteDyson.RestartCountConcentrationFiniteMoments
public import InfiniteDyson.FiniteConfigurationConvergence

/-! Actual finite one-sided centered counts in Assiotis–Li,
arXiv:2609.26386v1, Lemma 6.11. Endpoint conventions are justified from
the given first density, rather than silently changing a finite count. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section
attribute [local instance] Classical.propDecidable

theorem ofTuple_mass_toReal_eq_sum {n : ℕ} (x : Fin n → ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    ((Configuration.ofTuple x).mass A).toReal = ∑ j, if x j ∈ A then (1:ℝ) else 0 := by
  classical
  rw [Configuration.ofTuple_mass_eq_card x hA, ENNReal.toReal_natCast]
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Finite half-open counts are exact cumulative-count differences. -/
theorem ofTuple_count_Ioc_eq_cumulative_sub {n : ℕ} (x : Fin n → ℝ) {u v : ℝ} (huv : u ≤ v) :
    ((Configuration.ofTuple x).mass (Ioc u v)).toReal =
      (finiteCumulativeCount x v : ℝ)-(finiteCumulativeCount x u : ℝ) := by
  classical
  have he (r : ℝ) : (finiteCumulativeCount x r : ℝ) = ∑ j, if x j ≤ r then (1:ℝ) else 0 := by
    simp only [finiteCumulativeCount, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [ofTuple_mass_toReal_eq_sum x measurableSet_Ioc, he, he, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hju : x j ≤ u
  · have hjv := hju.trans huv
    simp only [mem_Ioc, not_lt_of_ge hju, false_and, ↓reduceIte, hju, hjv, sub_self]
  · have hju' : u < x j := lt_of_not_ge hju
    by_cases hjv : x j ≤ v <;> simp [mem_Ioc, hju, hju', hjv]

/-- A first density forces every fixed coordinate to avoid each fixed
deterministic point, including both half-line endpoints. -/
theorem ae_finite_coordinates_ne_of_firstDensity
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ} {density : ℝ → ℝ}
    (hX : ∀ j, Measurable (X j)) (hden : FiniteCoordinateFirstDensity μ X density) (z : ℝ) :
    ∀ᵐ ω ∂μ, ∀ j, X j ω ≠ z := by
  have hsum := hden z z le_rfl
  rw [intervalIntegral.integral_same] at hsum
  apply ae_all_iff.mpr
  intro j
  have hj : μ.real {ω | X j ω = z} = 0 := by
    have hh := Finset.single_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
      (measureReal_nonneg : 0 ≤ μ.real {ω | X i ω ∈ Icc z z})) (Finset.mem_univ j)
    have he : {ω | X j ω ∈ Icc z z} = {ω | X j ω = z} := by ext ω; simp
    rw [hsum, he] at hh
    exact le_antisymm hh measureReal_nonneg
  have hm : μ {ω | X j ω = z} = 0 := by
    by_contra hμ
    have hp := ENNReal.toReal_pos hμ (measure_ne_top μ _)
    change 0 < μ.real {ω | X j ω = z} at hp
    rw [hj] at hp
    exact lt_irrefl _ hp
  simpa only [ae_iff, not_not] using hm

theorem ofTuple_count_Ico_eq_cumulative_sub_of_no_endpoints
    {n : ℕ} (x : Fin n → ℝ) {u v : ℝ} (huv : u ≤ v)
    (hno : ∀ j, x j ≠ u ∧ x j ≠ v) :
    ((Configuration.ofTuple x).mass (Ico u v)).toReal =
      (finiteCumulativeCount x v : ℝ)-(finiteCumulativeCount x u : ℝ) := by
  rw [ofTuple_mass_toReal_eq_sum x measurableSet_Ico]
  have he := ofTuple_count_Ioc_eq_cumulative_sub x huv
  rw [ofTuple_mass_toReal_eq_sum x measurableSet_Ioc] at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro j _
  have hu : u ≤ x j ↔ u < x j := ⟨fun h => lt_of_le_of_ne h (Ne.symm (hno j).1), fun h => h.le⟩
  have hv : x j ≤ v ↔ x j < v := ⟨fun h => lt_of_le_of_ne h (hno j).2, fun h => h.le⟩
  simp only [mem_Ico, mem_Ioc, hu, hv]

theorem integral_ofTuple_mass_toReal_eq_sum_prob
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ j, Measurable (X j))
    {A : Set ℝ} (hA : MeasurableSet A) :
    (∫ ω, ((Configuration.ofTuple (fun j => X j ω)).mass A).toReal ∂μ) =
      ∑ j, μ.real {ω | X j ω ∈ A} := by
  classical
  simp_rw [ofTuple_mass_toReal_eq_sum _ hA]
  have hi (j : Fin n) : Integrable (fun ω => if X j ω ∈ A then (1:ℝ) else 0) μ := by
    exact (integrable_const (1:ℝ)).indicator ((hX j) hA)
  rw [integral_finsetSum _ (fun j _ => hi j)]
  apply Finset.sum_congr rfl
  intro j _
  simpa [Set.indicator, Set.preimage] using!
    (integral_indicator (μ := μ) (f := fun _ : Ω => (1:ℝ)) ((hX j) hA))

/-- The two exact centered cumulative moments control a centered interval
count; this is the moment form of the source Minkowski argument. -/
theorem lintegral_centered_difference_pow_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hmf : Measurable f) (hmg : Measurable g) (p : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (|(f ω-g ω)-(∫ y, (f y-g y) ∂μ)|^p) ∂μ) ≤
      ENNReal.ofReal ((2:ℝ)^(p-1)) *
        ((∫⁻ ω, ENNReal.ofReal (|f ω-∫ y, f y ∂μ|^p) ∂μ) +
          ∫⁻ ω, ENNReal.ofReal (|g ω-∫ y, g y ∂μ|^p) ∂μ) := by
  have hp (ω : Ω) : |(f ω-g ω)-(∫ y, (f y-g y) ∂μ)|^p ≤
      (2:ℝ)^(p-1)*(|f ω-∫ y, f y ∂μ|^p+|g ω-∫ y, g y ∂μ|^p) := by
    rw [integral_sub hf hg]
    have he : (f ω-g ω)-((∫ y, f y ∂μ)-(∫ y, g y ∂μ)) =
        (f ω-∫ y, f y ∂μ)-(g ω-∫ y, g y ∂μ) := by ring
    rw [he]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) p).trans
      (add_pow_le (abs_nonneg _) (abs_nonneg _) p)
  have hmf' : Measurable (fun ω => ENNReal.ofReal (|f ω-∫ y, f y ∂μ|^p)) := by
    simpa only [Real.norm_eq_abs] using! ((hmf.sub_const _).norm.pow_const p).ennreal_ofReal
  have hmg' : Measurable (fun ω => ENNReal.ofReal (|g ω-∫ y, g y ∂μ|^p)) := by
    simpa only [Real.norm_eq_abs] using! ((hmg.sub_const _).norm.pow_const p).ennreal_ofReal
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((2:ℝ)^(p-1))*
        (ENNReal.ofReal (|f ω-∫ y, f y ∂μ|^p)+ENNReal.ofReal (|g ω-∫ y, g y ∂μ|^p)) ∂μ := by
      apply lintegral_mono
      intro ω
      change ENNReal.ofReal (|(f ω-g ω)-(∫ y, (f y-g y) ∂μ)|^p) ≤ _
      dsimp only
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hp ω)
    _ = _ := by
      have hsum : Measurable (fun ω => ENNReal.ofReal (|f ω-∫ y, f y ∂μ|^p)+
          ENNReal.ofReal (|g ω-∫ y, g y ∂μ|^p)) := by
        simpa only [Pi.add_apply] using! hmf'.add hmg'
      rw [lintegral_const_mul _ hsum, lintegral_add_left hmf']

theorem finiteCumulativeMomentConstant_nonneg (p : ℕ) {a α D : ℝ} (hD : 0 ≤ D) :
    0 ≤ finiteCumulativeMomentConstant p a α D := by
  unfold finiteCumulativeMomentConstant
  exact mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) p) (pow_nonneg hD p))
    (restartStretchedMomentConstant_nonneg p (by positivity))

/-- Both half-open interval conventions satisfy the source centered-count
moment bound. The centering is the supplied first-density integral, and
the endpoint equivalence is proved from that density. -/
theorem finite_interval_count_discrepancy_moment
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ} {density : ℝ → ℝ} {a α D : ℝ}
    (ha : 0 < a) (hα : 0 ≤ α) (hD : 0 < D)
    (hX : ∀ j, Measurable (X j)) (hsg : FiniteCoordinateSubGaussian μ X a)
    (hi : ∀ j, Integrable (X j) μ) (ho : ∀ᵐ ω ∂μ, Monotone (fun j => X j ω))
    (hpack : FiniteMeanPacking (fun j => ∫ ω, X j ω ∂μ) α D)
    (hden : FiniteCoordinateFirstDensity μ X density)
    {u v : ℝ} (huv : u ≤ v) {p : ℕ} (hp : 1 ≤ p) :
    let B := ENNReal.ofReal ((2:ℝ)^(p-1)*finiteCumulativeMomentConstant p a α D*
      ((1+|v|^α)^p+(1+|u|^α)^p))
    (∫⁻ ω, ENNReal.ofReal (|((Configuration.ofTuple (fun j => X j ω)).mass (Ioc u v)).toReal-
      (∫ y in u..v, density y)|^p) ∂μ) ≤ B ∧
    (∫⁻ ω, ENNReal.ofReal (|((Configuration.ofTuple (fun j => X j ω)).mass (Ico u v)).toReal-
      (∫ y in u..v, density y)|^p) ∂μ) ≤ B := by
  let F := fun ω => (finiteCumulativeCount (fun j => X j ω) v : ℝ)
  let G := fun ω => (finiteCumulativeCount (fun j => X j ω) u : ℝ)
  have hF : Integrable F μ := integrable_finiteCumulativeCount_real hX v
  have hG : Integrable G μ := integrable_finiteCumulativeCount_real hX u
  have hnoU := ae_finite_coordinates_ne_of_firstDensity hX hden u
  have hnoV := ae_finite_coordinates_ne_of_firstDensity hX hden v
  have hmean : (∫ ω, F ω-G ω ∂μ) = ∫ y in u..v, density y := by
    calc
      _ = ∫ ω, ((Configuration.ofTuple (fun j => X j ω)).mass (Icc u v)).toReal ∂μ := by
        apply integral_congr_ae
        filter_upwards [hnoU] with ω hω
        rw [← ofTuple_count_Ioc_eq_cumulative_sub _ huv,
          ofTuple_mass_toReal_eq_sum _ measurableSet_Ioc,
          ofTuple_mass_toReal_eq_sum _ measurableSet_Icc]
        apply Finset.sum_congr rfl
        intro j _
        have hju : u < X j ω ↔ u ≤ X j ω :=
          ⟨fun h => h.le, fun h => lt_of_le_of_ne h (Ne.symm (hω j))⟩
        simp only [mem_Ioc, mem_Icc, hju]
      _ = _ := (integral_ofTuple_mass_toReal_eq_sum_prob hX measurableSet_Icc).trans (hden u v huv)
  have hb := lintegral_centered_difference_pow_le hF hG
    (measurable_finiteCumulativeCount_real hX v) (measurable_finiteCumulativeCount_real hX u) p
  have hv := finite_centered_cumulative_count_moment ha hα hD hX hsg hi ho hpack v hp
  have hu := finite_centered_cumulative_count_moment ha hα hD hX hsg hi ho hpack u hp
  have hC := finiteCumulativeMomentConstant_nonneg p (a := a) (α := α) hD.le
  have hbound : (∫⁻ ω, ENNReal.ofReal (|(F ω-G ω)-(∫ y, (F y-G y) ∂μ)|^p) ∂μ) ≤
      ENNReal.ofReal ((2:ℝ)^(p-1)*finiteCumulativeMomentConstant p a α D*
        ((1+|v|^α)^p+(1+|u|^α)^p)) := by
    apply hb.trans
    calc
      _ ≤ ENNReal.ofReal ((2:ℝ)^(p-1)) *
          (ENNReal.ofReal (finiteCumulativeMomentConstant p a α D*(1+|v|^α)^p)+
            ENNReal.ofReal (finiteCumulativeMomentConstant p a α D*(1+|u|^α)^p)) :=
        mul_le_mul' le_rfl (add_le_add hv hu)
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  constructor
  · simpa only [ofTuple_count_Ioc_eq_cumulative_sub _ huv, ← hmean] using hbound
  · apply le_trans _ hbound
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [hnoU, hnoV] with ω hu hv
    rw [ofTuple_count_Ico_eq_cumulative_sub_of_no_endpoints _ huv (fun j => ⟨hu j, hv j⟩), hmean]

end
end InfiniteDyson
