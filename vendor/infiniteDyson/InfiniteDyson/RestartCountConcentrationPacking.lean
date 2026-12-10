module

public import InfiniteDyson.RestartCountConcentrationFinite
public import Mathlib.Analysis.MeanInequalitiesPow

/-! The deterministic packing of the mean eigenvalue locations in
Assiotis–Li, arXiv:2609.26386v1, Lemma 6.11, (6.7).
Only the source coordinate estimate (6.6) is assumed. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- The defining first-density identity for the actual finite coordinates.
It records equality of expected local counts and the supplied density. -/
def FiniteCoordinateFirstDensity {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) (X : I → Ω → ℝ) (density : ℝ → ℝ) : Prop :=
  ∀ u v : ℝ, u ≤ v →
    (∑ j, μ.real {ω | X j ω ∈ Icc u v}) = ∫ y in u..v, density y

theorem density_symmetric_interval_bound {density : ℝ → ℝ} {α C x d : ℝ}
    (hi : ∀ u v, IntervalIntegrable density volume u v)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hden : ∀ y, density y ≤ C*(1+|y|^α)) :
    (∫ y in (x-d)..(x+d), density y) ≤ 4*C*d*(1+|x|^α)*(1+d)^α := by
  let A := 1+|x|^α
  let Q := (1+d)^α
  have hA : 1 ≤ A := by dsimp [A]; linarith [Real.rpow_nonneg (abs_nonneg x) α]
  have hQ : 1 ≤ Q := Real.one_le_rpow (by linarith) hα
  have hdQ : d^α ≤ Q := Real.rpow_le_rpow hd (by linarith) hα
  have hp (y : ℝ) (hy : y ∈ Icc (x-d) (x+d)) : density y ≤ 2*C*A*Q := by
    have habs : |y| ≤ |x|+d := by
      have hh : |y-x| ≤ d := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      calc
        |y| = |(y-x)+x| := by congr 1; ring
        _ ≤ |y-x|+|x| := abs_add_le _ _
        _ ≤ |x|+d := by linarith
    have hyα := (Real.rpow_le_rpow (abs_nonneg y) habs hα).trans
      (Real.rpow_add_le_add_rpow (abs_nonneg x) hd hα hα1)
    have hAQ₁ : A ≤ A*Q := le_mul_of_one_le_right (by linarith) hQ
    have hAQ₂ : Q ≤ A*Q := le_mul_of_one_le_left (by linarith) hA
    have hb : 1+|y|^α ≤ 2*A*Q := by dsimp [A] at hAQ₁ ⊢; linarith
    exact (hden y).trans (by nlinarith)
  calc
    _ ≤ ∫ _y in (x-d)..(x+d), 2*C*A*Q :=
      intervalIntegral.integral_mono_on (by linarith) (hi _ _) intervalIntegrable_const hp
    _ = _ := by simp only [intervalIntegral.integral_const, smul_eq_mul]; dsimp [A,Q]; ring

/-- Source (6.7), in symmetric-interval form, with a single explicit
dimension-independent packing constant. The two one-sided intervals are
subsets of this symmetric interval. -/
theorem finite_mean_symmetric_packing_of_subGaussian
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : I → Ω → ℝ} {density : ℝ → ℝ} {a R α C : ℝ}
    (hX : ∀ j, Measurable (X j)) (hsg : FiniteCoordinateSubGaussian μ X a)
    (hR : 0 ≤ R) (hsmall : 2*Real.exp (-(R^2)/a) ≤ 1/2)
    (hdensity : FiniteCoordinateFirstDensity μ X density)
    (hi : ∀ u v, IntervalIntegrable density volume u v)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (hden : ∀ y, density y ≤ C*(1+|y|^α)) (x d : ℝ) (hd : 0 ≤ d) :
    (finiteMeanIntervalCount (fun j => ∫ ω, X j ω ∂μ) (x-d) (x+d) : ℝ) ≤
      (8*C*(1+R)^(1+α))*(1+|x|^α)*(d+1)^(1+α) := by
  have hp := finite_mean_interval_count_le_expected_enlargement
    (u := x-d) (v := x+d) hX hsg hR hsmall
  rw [hdensity (x-d-R) (x+d+R) (by linarith)] at hp
  have he₁ : x-d-R = x-(d+R) := by ring
  have he₂ : x+d+R = x+(d+R) := by ring
  rw [he₁, he₂] at hp
  have hmass := density_symmetric_interval_bound hi hα hα1 hC (add_nonneg hd hR) hden (x := x)
  have hsum : 1+d+R ≤ (d+1)*(1+R) := by nlinarith
  have hlen : d+R ≤ (d+1)*(1+R) := by nlinarith
  have hpow : (1+(d+R))^α ≤ (d+1)^α*(1+R)^α := by
    rw [← Real.mul_rpow (by linarith : 0 ≤ d+1) (by linarith : 0 ≤ 1+R)]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hα
  have hstep : 8*C*(d+R)*(1+|x|^α)*(1+(d+R))^α ≤
      8*C*((d+1)*(1+R))*(1+|x|^α)*((d+1)^α*(1+R)^α) := by
    gcongr
  have hpowd : (d+1)^(1+α) = (d+1)*(d+1)^α := by
    rw [add_comm (1:ℝ) α, Real.rpow_add_one (by linarith : d+1 ≠ 0), mul_comm]
  have hpowR : (1+R)^(1+α) = (1+R)*(1+R)^α := by
    rw [add_comm (1:ℝ) α, Real.rpow_add_one (by linarith : 1+R ≠ 0), mul_comm]
  rw [hpowd, hpowR]
  nlinarith

/-- The source's deterministic concentration radius can be chosen from the
variance scale alone, independently of all finite dimensions and starts. -/
theorem exists_subGaussian_half_radius {a : ℝ} (ha : 0 < a) :
    ∃ R : ℝ, 0 ≤ R ∧ 2*Real.exp (-(R^2)/a) ≤ 1/2 := by
  have hs : Tendsto (fun R : ℝ => R^2/a) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).atTop_div_const ha
  have he : Tendsto (fun R : ℝ => 2*Real.exp (-(R^2)/a)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, neg_div] using!
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hs)).const_mul 2
  obtain ⟨R, hR, hp⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (he.eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  exact ⟨R, hR, hp.le⟩

end
end InfiniteDyson
