module

public import InfiniteDyson.RestartCountConcentrationOneSided

/-! The finite centered one-sided count conclusion of Assiotis–Li,
arXiv:2609.26386v1, Lemma 6.11, assembled from the explicit coordinate
bound (6.6) and the given first density. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section

def finiteOneSidedMomentConstant (p : ℕ) (a α D : ℝ) : ℝ :=
  (2:ℝ)^(p-1)*finiteCumulativeMomentConstant p a α D*2*(2:ℝ)^p

theorem finiteOneSidedMomentConstant_nonneg (p : ℕ) {a α D : ℝ} (hD : 0 ≤ D) :
    0 ≤ finiteOneSidedMomentConstant p a α D := by
  unfold finiteOneSidedMomentConstant
  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _)
    (finiteCumulativeMomentConstant_nonneg p hD)) (by norm_num)) (pow_nonneg (by norm_num) _)

theorem interval_moment_coefficient_le {a α D L u v : ℝ} (hα : 0 ≤ α)
    (hD : 0 ≤ D) (hL : 1 ≤ L) (hu : |u| ≤ L) (hv : |v| ≤ L) (p : ℕ) :
    (2:ℝ)^(p-1)*finiteCumulativeMomentConstant p a α D*((1+|v|^α)^p+(1+|u|^α)^p) ≤
      finiteOneSidedMomentConstant p a α D*L^(α*(p:ℝ)) := by
  have hL0 := zero_lt_one.trans_le hL
  have hpower : 1 ≤ L^α := Real.one_le_rpow hL hα
  have hu' := Real.rpow_le_rpow (abs_nonneg u) hu hα
  have hv' := Real.rpow_le_rpow (abs_nonneg v) hv hα
  have hC := finiteCumulativeMomentConstant_nonneg p (a := a) (α := α) hD
  have hH : (1+L^α)^p ≤ (2:ℝ)^p*L^(α*(p:ℝ)) := by
    calc
      _ ≤ (2*L^α)^p := pow_le_pow_left₀ (by positivity) (by linarith) p
      _ = _ := by rw [mul_pow, ← Real.rpow_natCast (L^α) p, ← Real.rpow_mul hL0.le]
  have huP : (1+|u|^α)^p ≤ (1+L^α)^p := pow_le_pow_left₀ (by positivity) (by linarith) p
  have hvP : (1+|v|^α)^p ≤ (1+L^α)^p := pow_le_pow_left₀ (by positivity) (by linarith) p
  calc
    _ ≤ (2:ℝ)^(p-1)*finiteCumulativeMomentConstant p a α D*(2*(1+L^α)^p) := by
      apply mul_le_mul_of_nonneg_left (by linarith)
      exact mul_nonneg (pow_nonneg (by norm_num) _) hC
    _ ≤ (2:ℝ)^(p-1)*finiteCumulativeMomentConstant p a α D*(2*((2:ℝ)^p*L^(α*(p:ℝ)))) := by
      gcongr
    _ = _ := by unfold finiteOneSidedMomentConstant; ring

/-- Actual one-sided configuration counts, with centering by the actual
first-density integral. This is the sharp L^(αp) form preceding (6.5). -/
theorem finite_one_sided_count_moment
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ} {density : ℝ → ℝ} {a α D : ℝ}
    (ha : 0 < a) (hα : 0 ≤ α) (hD : 0 < D)
    (hX : ∀ j, Measurable (X j)) (hsg : FiniteCoordinateSubGaussian μ X a)
    (hi : ∀ j, Integrable (X j) μ) (ho : ∀ᵐ ω ∂μ, Monotone (fun j => X j ω))
    (hpack : FiniteMeanPacking (fun j => ∫ ω, X j ω ∂μ) α D)
    (hden : FiniteCoordinateFirstDensity μ X density)
    {p : ℕ} (hp : 1 ≤ p) {L : ℝ} (hL : 1 ≤ L) (s : Bool) :
    (∫⁻ ω, ENNReal.ofReal (|restartCountDiscrepancy
      (Configuration.ofTuple (fun j => X j ω)) density s L|^p) ∂μ) ≤
      ENNReal.ofReal (finiteOneSidedMomentConstant p a α D*L^(α*(p:ℝ))) := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  cases s
  · have hb := (finite_interval_count_discrepancy_moment ha hα hD hX hsg hi ho hpack hden
      (u := -L) (v := 0) (by linarith) hp).2
    apply hb.trans
    exact ENNReal.ofReal_le_ofReal (interval_moment_coefficient_le hα hD.le hL
      (by simp [abs_neg, abs_of_nonneg hL0]) (by simpa using hL0) p)
  · have hb := (finite_interval_count_discrepancy_moment ha hα hD hX hsg hi ho hpack hden
      (u := 0) (v := L) hL0 hp).1
    apply hb.trans
    exact ENNReal.ofReal_le_ofReal (interval_moment_coefficient_le hα hD.le hL
      (by simpa using hL0) (by simp [abs_of_nonneg hL0]) p)

/-- The relaxed exponent (6.5), selected by the source for Chebyshev. -/
theorem finite_one_sided_count_even_moment
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ} {density : ℝ → ℝ} {a α D : ℝ}
    (ha : 0 < a) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hD : 0 < D)
    (hX : ∀ j, Measurable (X j)) (hsg : FiniteCoordinateSubGaussian μ X a)
    (hi : ∀ j, Integrable (X j) μ) (ho : ∀ᵐ ω ∂μ, Monotone (fun j => X j ω))
    (hpack : FiniteMeanPacking (fun j => ∫ ω, X j ω ∂μ) α D)
    (hden : FiniteCoordinateFirstDensity μ X density)
    {k : ℕ} (hk : 1 ≤ k) {L : ℝ} (hL : 1 ≤ L) (s : Bool) :
    (∫⁻ ω, ENNReal.ofReal (|restartCountDiscrepancy
      (Configuration.ofTuple (fun j => X j ω)) density s L|^(2*k)) ∂μ) ≤
      ENNReal.ofReal (finiteOneSidedMomentConstant (2*k) a α D*L^((k:ℝ)*(1+α))) := by
  apply (finite_one_sided_count_moment ha hα hD hX hsg hi ho hpack hden (by omega : 1 ≤ 2*k) hL s).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (finiteOneSidedMomentConstant_nonneg _ hD.le)
  apply Real.rpow_le_rpow_of_exponent_le hL
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- The complete finite Lemma 6.11 from only source (6.6) and the supplied
first density: the concentration radius and packing constant are selected
once from a, α and C and work at every L and every finite dimension. -/
theorem finite_one_sided_moments_of_coordinate_subGaussian
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ} {density : ℝ → ℝ} {a α C : ℝ}
    (ha : 0 < a) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hC : 0 < C)
    (hX : ∀ j, Measurable (X j)) (hsg : FiniteCoordinateSubGaussian μ X a)
    (hi : ∀ j, Integrable (X j) μ) (ho : ∀ᵐ ω ∂μ, Monotone (fun j => X j ω))
    (hdensity : FiniteCoordinateFirstDensity μ X density)
    (hDensityIntegrable : ∀ u v, IntervalIntegrable density volume u v)
    (hden : ∀ y, density y ≤ C*(1+|y|^α)) :
    ∃ D : ℝ, 0 < D ∧ ∀ (p : ℕ), 1 ≤ p → ∀ L : ℝ, 1 ≤ L → ∀ s : Bool,
      (∫⁻ ω, ENNReal.ofReal (|restartCountDiscrepancy
        (Configuration.ofTuple (fun j => X j ω)) density s L|^p) ∂μ) ≤
        ENNReal.ofReal (finiteOneSidedMomentConstant p a α D*L^(α*(p:ℝ))) := by
  obtain ⟨R, hR, hsmall⟩ := exists_subGaussian_half_radius ha
  let D := 8*C*(1+R)^(1+α)
  have hD : 0 < D := by dsimp [D]; positivity
  have hpack : FiniteMeanPacking (fun j => ∫ ω, X j ω ∂μ) α D :=
    fun x d hd => finite_mean_symmetric_packing_of_subGaussian hX hsg hR hsmall hdensity
      hDensityIntegrable hα hα1 hC.le hden x d hd
  exact ⟨D, hD, fun p hp L hL s => finite_one_sided_count_moment ha hα hD hX hsg hi ho hpack hdensity hp hL s⟩

end
end InfiniteDyson
