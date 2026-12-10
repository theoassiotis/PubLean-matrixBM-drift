module

public import InfiniteDyson.DenseSaddleFiniteHeatBridge
public import InfiniteDyson.ConfigurationStandardBorel

/-! Finite-index transport of the exact vertical heat/dual bridge.
An arbitrary finite pole index is represented by the native `Fin n` tuple. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Polynomial Finset Set
open scoped NNReal BigOperators Polynomial

namespace InfiniteDyson
noncomputable section

theorem finiteLagrangeWeight_reindex
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (a : κ → ℂ) (i : ι) (w : ℂ) :
    finiteLagrangeWeight univ (fun j => a (e j)) i w =
      finiteLagrangeWeight univ a (e i) w := by
  simp only [finiteLagrangeWeight_eq_eval_basis, lagrange_basis_reindex]

/-- The finite native tuple can be enumerated by any finite pole index,
including signed pairs and an optional origin. -/
theorem finiteGaussianHeatDualKernel_diagonal_vertical_reindex
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (e : Fin n ≃ ι) (a : ι → ℝ) (t : ℝ≥0) (ht : t ≠ 0) (x B : ℝ) :
    finiteGaussianHeatDualKernel (fun i => a (e i)) t x t x =
      (((2*Real.pi*(t:ℝ) : ℝ):ℂ))⁻¹ *
        ∑ i : ι, Complex.exp (-(((x-a i : ℝ):ℂ)^2)/(2*(t:ℂ))) *
          ∫ s : ℝ, denseSaddleVerticalGaussian t x B s *
            finiteLagrangeWeight univ (fun j => (a j:ℂ)) i
              ((B:ℂ)+Complex.I*(s:ℂ)) := by
  rw [finiteGaussianHeatDualKernel_diagonal_vertical _ t ht x B]
  congr 1
  apply Fintype.sum_equiv e
  intro i
  simp_rw [finiteLagrangeWeight_reindex e (fun j => (a j:ℂ)) i]

/-- Exact counting measure of the native finite tuple under any finite
enumeration. Multiplicity is preserved, without distinctness premises. -/
theorem configuration_ofTuple_mass_of_equiv
    {ι : Type*} [Fintype ι] {n : ℕ} (e : Fin n ≃ ι) (a : ι → ℝ) :
    (Configuration.ofTuple (fun i => a (e i))).mass = ∑ j : ι, Measure.dirac (a j) := by
  change (∑ i : Fin n, Measure.dirac (a (e i))) = _
  exact e.sum_comp (fun j => Measure.dirac (a j))

/-- Every finite pole summand is absolutely integrable on the chosen line. -/
theorem integrable_verticalGaussian_finiteLagrangeWeight
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (i : ι)
    (t : ℝ≥0) (ht : t ≠ 0) (x B : ℝ) :
    Integrable (fun s : ℝ => denseSaddleVerticalGaussian t x B s *
      finiteLagrangeWeight univ (fun j => (a j:ℂ)) i ((B:ℂ)+Complex.I*(s:ℂ))) volume := by
  simpa only [finiteLagrangeWeight_eq_eval_basis] using
    integrable_verticalGaussian_polynomial t ht x B
      (Lagrange.basis univ (fun j => (a j:ℂ)) i)

theorem integrable_verticalGaussian_finiteLagrangeSum
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (c : ι → ℂ)
    (t : ℝ≥0) (ht : t ≠ 0) (x B : ℝ) :
    Integrable (fun s : ℝ => denseSaddleVerticalGaussian t x B s *
      ∑ i : ι, c i * finiteLagrangeWeight univ (fun j => (a j:ℂ)) i
        ((B:ℂ)+Complex.I*(s:ℂ))) volume := by
  simp_rw [Finset.mul_sum, mul_left_comm (denseSaddleVerticalGaussian t x B _)]
  exact integrable_finsetSum _ fun i _ =>
    (integrable_verticalGaussian_finiteLagrangeWeight a i t ht x B).const_mul (c i)

/-- The exact pole sum may be moved inside the absolutely convergent
vertical integral. This is the interface to finite contour partitions. -/
theorem finiteGaussianHeatDualKernel_diagonal_vertical_integral_sum
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (e : Fin n ≃ ι) (a : ι → ℝ) (t : ℝ≥0) (ht : t ≠ 0) (x B : ℝ) :
    finiteGaussianHeatDualKernel (fun i => a (e i)) t x t x =
      (((2*Real.pi*(t:ℝ) : ℝ):ℂ))⁻¹ *
        ∫ s : ℝ, denseSaddleVerticalGaussian t x B s *
          ∑ i : ι, Complex.exp (-(((x-a i : ℝ):ℂ)^2)/(2*(t:ℂ))) *
            finiteLagrangeWeight univ (fun j => (a j:ℂ)) i
              ((B:ℂ)+Complex.I*(s:ℂ)) := by
  rw [finiteGaussianHeatDualKernel_diagonal_vertical_reindex e a t ht x B]
  congr 1
  simp_rw [Finset.mul_sum, mul_left_comm (denseSaddleVerticalGaussian t x B _)]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro i _
    exact (integrable_verticalGaussian_finiteLagrangeWeight a i t ht x B).const_mul _

/-- Source-facing real positive time and an arbitrary finite index set.
The right vertical line is completely unrestricted in this identity. -/
theorem finiteGaussianHeatDualKernel_diagonal_vertical_real
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (e : Fin n ≃ ι) (a : ι → ℝ) {t : ℝ} (ht : 0 < t) (x B : ℝ) :
    finiteGaussianHeatDualKernel (fun i => a (e i)) t.toNNReal x t.toNNReal x =
      (((2*Real.pi*t : ℝ):ℂ))⁻¹ *
        ∑ i : ι, Complex.exp (-(((x-a i : ℝ):ℂ)^2)/(2*(t:ℂ))) *
          ∫ s : ℝ, Complex.exp (((B:ℂ)+Complex.I*(s:ℂ)-x)^2/(2*(t:ℂ))) *
            finiteLagrangeWeight univ (fun j => (a j:ℂ)) i
              ((B:ℂ)+Complex.I*(s:ℂ)) := by
  simpa only [denseSaddleVerticalGaussian, Real.coe_toNNReal t ht.le] using
    finiteGaussianHeatDualKernel_diagonal_vertical_reindex e a t.toNNReal
      (ne_of_gt (Real.toNNReal_pos.mpr ht)) x B

end
end InfiniteDyson
