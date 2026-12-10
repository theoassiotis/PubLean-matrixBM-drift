module

public import InfiniteDyson.RestartCountConcentrationRanks
public import InfiniteDyson.RestartCountConcentrationChebyshev

/-! Actual finite cumulative-count moments from the sole coordinate-tail
input (6.6), Assiotis–Li arXiv:2609.26386v1, Lemma 6.11, (6.7)–(6.10).
Packing and rank tails are checked upstream; layer cake and recentering
give the moments with no dimension-dependent term. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section

theorem measurable_finiteCumulativeCount_real
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : ∀ j, Measurable (X j)) (x : ℝ) :
    Measurable (fun ω => (finiteCumulativeCount (fun j => X j ω) x : ℝ)) := by
  classical
  have he (ω : Ω) : (finiteCumulativeCount (fun j => X j ω) x : ℝ) =
      ∑ j, if X j ω ≤ x then (1:ℝ) else 0 := by
    simp only [finiteCumulativeCount, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp_rw [he]
  apply Finset.measurable_sum
  intro j _
  exact measurable_const.ite (measurableSet_le (hX j) measurable_const) measurable_const

theorem integrable_finiteCumulativeCount_real
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (x : ℝ) :
    Integrable (fun ω => (finiteCumulativeCount (fun j => X j ω) x : ℝ)) μ := by
  apply Integrable.of_bound (measurable_finiteCumulativeCount_real hX x).aestronglyMeasurable n
  exact Eventually.of_forall (fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast finiteCumulativeCount_le_dimension (fun j => X j ω) x)

/-- Normalized (6.9), in the exact form consumed by layer cake. -/
theorem finite_normalized_cumulative_count_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ} {a α D : ℝ}
    (ha : 0 < a) (hα : 0 ≤ α) (hD : 0 < D)
    (hsg : FiniteCoordinateSubGaussian μ X a)
    (hi : ∀ j, Integrable (X j) μ) (ho : ∀ᵐ ω ∂μ, Monotone (fun j => X j ω))
    (hpack : FiniteMeanPacking (fun j => ∫ ω, X j ω ∂μ) α D)
    (x r : ℝ) (hr : 0 ≤ r) :
    μ {ω | r ≤ |((finiteCumulativeCount (fun j => X j ω) x : ℝ)-
      (finiteCumulativeCount (fun j => ∫ ω, X j ω ∂μ) x : ℝ))/(D*(1+|x|^α))|} ≤
      ENNReal.ofReal ((4*Real.exp (1/a))*Real.exp (-(1/(2*a))*r^(2/(1+α)))) := by
  have hA : 0 < D*(1+|x|^α) := mul_pos hD (by positivity)
  have hsub : {ω | r ≤ |((finiteCumulativeCount (fun j => X j ω) x : ℝ)-
      (finiteCumulativeCount (fun j => ∫ ω, X j ω ∂μ) x : ℝ))/(D*(1+|x|^α))|} ⊆
      {ω | r*(D*(1+|x|^α)) ≤ |(finiteCumulativeCount (fun j => X j ω) x : ℝ)-
        (finiteCumulativeCount (fun j => ∫ ω, X j ω ∂μ) x : ℝ)|} := by
    intro ω hω
    change r ≤ |_ / _| at hω
    rw [abs_div, abs_of_pos hA] at hω
    exact (le_div_iff₀ hA).mp hω
  have ht := finite_cumulative_count_stretched_tail ha hα hD hsg hi ho hpack x
    (r*(D*(1+|x|^α))) (mul_nonneg hr hA.le)
  have he : ((r^((1+α)⁻¹))^2) = r^(2/(1+α)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr]
    congr 1
    ring
  have he' : r*(D*(1+|x|^α))/(D*(1+|x|^α)) = r := mul_div_cancel_right₀ r hA.ne'
  rw [he', he] at ht
  have harg : -(r^(2/(1+α)))/(2*a) = -(1/(2*a))*r^(2/(1+α)) := by ring
  exact (measure_mono hsub).trans (by simpa only [harg] using ht)

def finiteCumulativeMomentConstant (p : ℕ) (a α D : ℝ) : ℝ :=
  (2:ℝ)^p*D^p*restartStretchedMomentConstant p (4*Real.exp (1/a)) (1/(2*a)) (2/(1+α))

/-- Source (6.10) for the actual centered finite cumulative count. Its
constant depends only on p, the coordinate variance scale and the packing
constant, and is completely independent of n and the threshold x. -/
theorem finite_centered_cumulative_count_moment
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ} {a α D : ℝ}
    (ha : 0 < a) (hα : 0 ≤ α) (hD : 0 < D)
    (hX : ∀ j, Measurable (X j)) (hsg : FiniteCoordinateSubGaussian μ X a)
    (hi : ∀ j, Integrable (X j) μ) (ho : ∀ᵐ ω ∂μ, Monotone (fun j => X j ω))
    (hpack : FiniteMeanPacking (fun j => ∫ ω, X j ω ∂μ) α D)
    (x : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    (∫⁻ ω, ENNReal.ofReal (|(finiteCumulativeCount (fun j => X j ω) x : ℝ)-
      (∫ ω, (finiteCumulativeCount (fun j => X j ω) x : ℝ) ∂μ)|^p) ∂μ) ≤
      ENNReal.ofReal (finiteCumulativeMomentConstant p a α D*(1+|x|^α)^p) := by
  let F := fun ω => (finiteCumulativeCount (fun j => X j ω) x : ℝ)
  let J : ℝ := finiteCumulativeCount (fun j => ∫ ω, X j ω ∂μ) x
  let A := D*(1+|x|^α)
  let Z := fun ω => F ω-J
  let f := fun ω => Z ω/A
  let M := restartStretchedMomentConstant p (4*Real.exp (1/a)) (1/(2*a)) (2/(1+α))
  have hA : 0 < A := mul_pos hD (by positivity)
  have hM : 0 ≤ M := restartStretchedMomentConstant_nonneg p (by positivity)
  have hF : Integrable F μ := integrable_finiteCumulativeCount_real hX x
  have hZ : Integrable Z μ := hF.sub (integrable_const J)
  have hfm : Measurable f := ((measurable_finiteCumulativeCount_real hX x).sub_const J).div_const A
  have hfn := lintegral_abs_pow_le_of_stretched_tail μ hfm.aemeasurable hp
    (C := 4*Real.exp (1/a)) (c := 1/(2*a)) (q := 2/(1+α))
    (by positivity) (by positivity) (by positivity)
    (finite_normalized_cumulative_count_tail ha hα hD hsg hi ho hpack x)
  have hscale (ω : Ω) : |Z ω|^p = A^p*|f ω|^p := by
    dsimp [f]
    rw [abs_div, abs_of_pos hA, div_pow]
    field_simp
  have hlin : (∫⁻ ω, ENNReal.ofReal (|Z ω|^p) ∂μ) ≤ ENNReal.ofReal (A^p*M) := by
    simp_rw [hscale, ENNReal.ofReal_mul (pow_nonneg hA.le p)]
    have hmp : Measurable (fun ω => ENNReal.ofReal (|f ω|^p)) := by
      simpa only [Real.norm_eq_abs] using! (hfm.norm.pow_const p).ennreal_ofReal
    rw [lintegral_const_mul _ hmp]
    exact mul_le_mul' le_rfl hfn
  have hZpow : Integrable (fun ω => |Z ω|^p) μ := by
    refine ⟨?_, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun ω => pow_nonneg (abs_nonneg (Z ω)) p))).mpr
      (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
    simpa only [Real.norm_eq_abs] using! (hZ.norm.aestronglyMeasurable.pow p)
  have hreal : (∫ ω, |Z ω|^p ∂μ) ≤ A^p*M := by
    rw [← ofReal_integral_eq_lintegral_ofReal hZpow
      (Eventually.of_forall (fun ω => pow_nonneg (abs_nonneg (Z ω)) p))] at hlin
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
    rwa [ENNReal.toReal_ofReal (integral_nonneg (fun ω => pow_nonneg (abs_nonneg (Z ω)) p)),
      ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hA.le p) hM)] at hh
  obtain ⟨hcent, hcentBound⟩ := integral_centered_abs_pow_le hZ hp hZpow
  have he (ω : Ω) : Z ω-(∫ y, Z y ∂μ) = F ω-(∫ y, F y ∂μ) := by
    dsimp [Z]
    rw [integral_sub hF (integrable_const J)]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  simp_rw [he] at hcent hcentBound
  rw [← ofReal_integral_eq_lintegral_ofReal hcent
    (Eventually.of_forall (fun ω => pow_nonneg (abs_nonneg (F ω-∫ y, F y ∂μ)) p))]
  apply ENNReal.ofReal_le_ofReal
  have hb := hcentBound.trans (mul_le_mul_of_nonneg_left hreal (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) p))
  dsimp only [finiteCumulativeMomentConstant, A, M] at hb ⊢
  calc
    _ ≤ _ := hb
    _ = _ := by rw [mul_pow]; ring

end
end InfiniteDyson
