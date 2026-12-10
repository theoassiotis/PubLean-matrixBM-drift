module

public import InfiniteDyson.DenseWegnerResolventGaussian
public import InfiniteDyson.DenseWegnerGaussianQuadraticRankOne
public import InfiniteDyson.DenseWegnerResolventSpectrum

/-! The scalar Gaussian averaging step in APSSS (2.6)–(2.9).
The dimension-free noncentral quadratic estimate is kept as an exact
hypothesis. A positive denominator makes the event the one used in
the nonsingular Schur complement calculation. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal InnerProductSpace

namespace InfiniteDyson

noncomputable section

/-- The real quadratic form of the standard complex Gaussian calculation. -/
def denseWegnerGaussianQuadraticForm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  (inner ℂ z (Q.toEuclideanLin z)).re

theorem continuous_denseWegnerGaussianQuadraticForm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (denseWegnerGaussianQuadraticForm Q) := by
  unfold denseWegnerGaussianQuadraticForm
  exact Complex.continuous_re.comp (continuous_id.inner (LinearMap.continuous_of_finiteDimensional _))

theorem denseWegnerGaussianQuadraticForm_eq_dotProduct {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    denseWegnerGaussianQuadraticForm Q z =
      (star (WithLp.ofLp z) ⬝ᵥ (Q *ᵥ WithLp.ofLp z)).re := by
  unfold denseWegnerGaussianQuadraticForm
  simp only [PiLp.inner_apply, RCLike.inner_apply, dotProduct, Matrix.toLpLin_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (Q *ᵥ WithLp.ofLp z) i * star (WithLp.ofLp z i) = _
  exact mul_comm _ _

/-- The exact complex-quadratic consequence of APSSS Lemma 2.1 used
in the Schur bound, including the trivial zero-matrix case. -/
def DenseWegnerComplexQuadraticTail : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ n (Q : Matrix (Fin n) (Fin n) ℂ), Q.IsHermitian →
    ∀ (b : EuclideanSpace ℂ (Fin n)) (a r : ℝ), 1 ≤ r →
      denseComplexGaussianProbe n {g | 0 < |denseWegnerGaussianQuadraticForm Q (g + b) - a| ∧
          r * |denseWegnerGaussianQuadraticForm Q (g + b) - a| ≤ ‖Q.toEuclideanLin (g + b)‖} ≤
        ENNReal.ofReal (C / r)

private theorem denseGaussian_abs_center_mul_measure_le (a : ℝ) {r : ℝ} (hr : 0 < r) :
    gaussianReal 0 1 {g : ℝ | r * |g - a| ≤ 2} ≤
      ENNReal.ofReal ((4 / Real.sqrt (2 * Real.pi)) / r) := by
  have hSet : {g : ℝ | r * |g - a| ≤ 2} = Icc (a - 2 / r) (a + 2 / r) := by
    ext g
    change (r * |g - a| ≤ 2) ↔ a - 2 / r ≤ g ∧ g ≤ a + 2 / r
    rw [mul_comm, ← le_div_iff₀ hr, abs_le]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [hSet]
  refine (denseGaussian_measure_le_density_volume _).trans_eq ?_
  rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Averaging the independent standard real scalar and complex vector
bounds the Schur cone, uniformly in the dimension and the shifts. -/
theorem exists_denseWegnerGaussian_schur_cone_bound (hAPSS : DenseWegnerComplexQuadraticTail) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n (Q : Matrix (Fin n) (Fin n) ℂ), Q.IsHermitian →
      ∀ (b : EuclideanSpace ℂ (Fin n)) (a r : ℝ), 1 ≤ r →
        ((gaussianReal 0 1).prod (denseComplexGaussianProbe n))
          {p | 0 < |p.1 + a - denseWegnerGaussianQuadraticForm Q (p.2 + b)| ∧
            r * |p.1 + a - denseWegnerGaussianQuadraticForm Q (p.2 + b)| ≤
              1 + ‖Q.toEuclideanLin (p.2 + b)‖} ≤ ENNReal.ofReal (C / r) := by
  obtain ⟨C, hC, hBound⟩ := hAPSS
  let D : ℝ := 4 / Real.sqrt (2 * Real.pi)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨D + 2 * C + 2, by linarith, ?_⟩
  intro n Q hQ b a r hr
  let μ := (gaussianReal 0 1).prod (denseComplexGaussianProbe n)
  by_cases hr₂ : 2 ≤ r
  swap
  · refine (measure_mono (μ := μ) (subset_univ _)).trans ?_
    rw [measure_univ]
    apply ENNReal.one_le_ofReal.mpr
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  let q := fun g => denseWegnerGaussianQuadraticForm Q (g + b)
  let k := fun g => ‖Q.toEuclideanLin (g + b)‖
  let d := fun p : ℝ × EuclideanSpace ℂ (Fin n) => |p.1 + a - q p.2|
  let A : Set (ℝ × EuclideanSpace ℂ (Fin n)) := {p | r * d p ≤ 2}
  let B : Set (ℝ × EuclideanSpace ℂ (Fin n)) := {p | 0 < d p ∧ r / 2 * d p ≤ k p.2}
  have hq : Continuous q := (continuous_denseWegnerGaussianQuadraticForm Q).comp
    (continuous_id.add continuous_const)
  have hk : Continuous k := ((LinearMap.continuous_of_finiteDimensional
    (Q.toEuclideanLin : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))).comp
      (continuous_id.add continuous_const)).norm
  have hd : Continuous d := (continuous_fst.add continuous_const |>.sub
    (hq.comp continuous_snd)).abs
  have hA : MeasurableSet A := measurableSet_le (measurable_const.mul hd.measurable) measurable_const
  have hB : MeasurableSet B := (measurableSet_lt measurable_const hd.measurable).inter
    (measurableSet_le (measurable_const.mul hd.measurable) (hk.measurable.comp measurable_snd))
  have hSub : {p | 0 < d p ∧ r * d p ≤ 1 + k p.2} ⊆ A ∪ B := by
    intro p hp
    change 0 < d p ∧ r * d p ≤ 1 + k p.2 at hp
    by_cases hpA : r * d p ≤ 2
    · exact Or.inl hpA
    right
    exact ⟨hp.1, by linarith [hp.2]⟩
  have hBoundA : μ A ≤ ENNReal.ofReal (D / r) := by
    rw [show μ = (gaussianReal 0 1).prod (denseComplexGaussianProbe n) by rfl,
      Measure.prod_apply_symm hA]
    calc
      _ ≤ ∫⁻ _ : EuclideanSpace ℂ (Fin n), ENNReal.ofReal (D / r) ∂denseComplexGaussianProbe n := by
        apply lintegral_mono
        intro g
        have hShift : (fun x : ℝ => (x, g)) ⁻¹' A = {x : ℝ | r * |x - (q g - a)| ≤ 2} := by
          ext x
          change r * |x + a - q g| ≤ 2 ↔ r * |x - (q g - a)| ≤ 2
          rw [show x + a - q g = x - (q g - a) by ring]
        change gaussianReal 0 1 ((fun x : ℝ => (x, g)) ⁻¹' A) ≤ ENNReal.ofReal (D / r)
        rw [hShift]
        exact denseGaussian_abs_center_mul_measure_le _ (by linarith)
      _ = _ := by simp
  have hBoundB : μ B ≤ ENNReal.ofReal (C / (r / 2)) := by
    rw [show μ = (gaussianReal 0 1).prod (denseComplexGaussianProbe n) by rfl,
      Measure.prod_apply hB]
    calc
      _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (C / (r / 2)) ∂gaussianReal 0 1 := by
        apply lintegral_mono
        intro x
        have hShift : Prod.mk x ⁻¹' B = {g | 0 < |q g - (x + a)| ∧
            r / 2 * |q g - (x + a)| ≤ k g} := by
          ext g
          change (0 < |x + a - q g| ∧ r / 2 * |x + a - q g| ≤ k g) ↔
            (0 < |q g - (x + a)| ∧ r / 2 * |q g - (x + a)| ≤ k g)
          rw [abs_sub_comm (x + a)]
        change (denseComplexGaussianProbe n) (Prod.mk x ⁻¹' B) ≤ ENNReal.ofReal (C / (r / 2))
        rw [hShift]
        exact hBound n Q hQ b (x + a) (r / 2) (by linarith)
      _ = _ := by simp
  change μ {p | 0 < d p ∧ r * d p ≤ 1 + k p.2} ≤ _
  calc
    _ ≤ μ (A ∪ B) := measure_mono hSub
    _ ≤ μ A + μ B := measure_union_le _ _
    _ ≤ ENNReal.ofReal (D / r) + ENNReal.ofReal (C / (r / 2)) := add_le_add hBoundA hBoundB
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hrp : 0 < r := by linarith
      rw [show C / (r / 2) = 2 * C / r by field_simp]
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hrp.le

end

end InfiniteDyson
