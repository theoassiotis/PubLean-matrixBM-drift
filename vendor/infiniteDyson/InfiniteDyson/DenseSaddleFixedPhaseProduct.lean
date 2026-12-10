module

public import InfiniteDyson.DenseSaddleVerticalPhasePairs
public import InfiniteDyson.CanonicalProducts

/-! Uniform minimal quadratic type of the literal paired polynomials.
This is the weaker consequence of (5.7) sufficient on a fixed carrier. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace InfiniteDyson
noncomputable section

private theorem norm_one_sub_sq_le_exp_linear (w : ℂ) :
    ‖1-w^2‖ ≤ Real.exp (2*‖w‖) := by
  have h : 1+‖w‖ ≤ Real.exp ‖w‖ := by linarith [Real.add_one_le_exp ‖w‖]
  calc
    ‖1-w^2‖ ≤ 1+‖w‖^2 := by
      calc ‖1-w^2‖ ≤ ‖(1:ℂ)‖+‖w^2‖ := norm_sub_le _ _
           _ = _ := by rw [norm_one,Complex.norm_pow]
    _ ≤ (1+‖w‖)^2 := by nlinarith [norm_nonneg w]
    _ ≤ (Real.exp ‖w‖)^2 := pow_le_pow_left₀ (by positivity) h 2
    _ = Real.exp (2*‖w‖) := by rw [← Real.exp_nat_mul]; norm_num

private theorem norm_one_sub_sq_le_exp_quadratic (w : ℂ) :
    ‖1-w^2‖ ≤ Real.exp (‖w‖^2) := by
  calc
    ‖1-w^2‖ ≤ 1+‖w‖^2 := by
      calc ‖1-w^2‖ ≤ ‖(1:ℂ)‖+‖w^2‖ := norm_sub_le _ _
           _ = _ := by rw [norm_one,Complex.norm_pow]
    _ ≤ _ := by linarith [Real.add_one_le_exp (‖w‖^2)]

/-- All finite paired products have arbitrarily small Gaussian type, with
one constant uniform in the truncation index and spectral argument. -/
theorem exists_denseSaddlePairedPolynomial_gaussian_bound
    {a : ℕ → ℝ} (hs : Summable (fun j : ℕ => (a (j+1))⁻¹^2))
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N z,
      ‖denseSaddlePairedPolynomial a N z‖ ≤ Real.exp (C+θ*‖z‖^2) := by
  obtain ⟨S,hS⟩ := summable_iff_vanishing_norm.mp hs (θ/2) (by positivity)
  let B := ∑ j ∈ S, 2*|(a (j+1))⁻¹|
  let C := B^2/(2*θ)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro N z
  let r := ‖z‖
  let T := Finset.range N
  have hn (j : ℕ) : ‖z/(a (j+1):ℂ)‖ = r*|(a (j+1))⁻¹| := by
    simp [r, norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv, abs_inv]
  have hf (j : ℕ) : ‖1-z^2/(a (j+1):ℂ)^2‖ ≤
      Real.exp (if j ∈ S then r*(2*|(a (j+1))⁻¹|) else r^2*((a (j+1))⁻¹)^2) := by
    rw [← div_pow]
    split_ifs with hj
    · exact (norm_one_sub_sq_le_exp_linear _).trans (by rw [hn]; ring_nf; exact le_rfl)
    · exact (norm_one_sub_sq_le_exp_quadratic _).trans (by rw [hn]; simp [mul_pow, sq_abs])
  have hhead : (∑ j ∈ T.filter (fun j => j ∈ S), 2*|(a (j+1))⁻¹|) ≤ B := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact fun j hj => (Finset.mem_filter.mp hj).2
    · intro j _ _; positivity
  have htail : (∑ j ∈ T.filter (fun j => j ∉ S), ((a (j+1))⁻¹)^2) ≤ θ/2 := by
    have hd : Disjoint (T.filter (fun j => j ∉ S)) S :=
      Finset.disjoint_left.mpr fun j hj hjS => (Finset.mem_filter.mp hj).2 hjS
    exact (le_abs_self _).trans (hS _ hd).le
  calc
    ‖denseSaddlePairedPolynomial a N z‖ ≤
        Real.exp (∑ j ∈ T, if j ∈ S then r*(2*|(a (j+1))⁻¹|) else r^2*((a (j+1))⁻¹)^2) := by
      rw [denseSaddlePairedPolynomial, norm_prod, Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hf j)
    _ ≤ Real.exp (B*r+(θ/2)*r^2) := by
      apply Real.exp_le_exp.mpr
      rw [Finset.sum_ite]
      have hh := mul_le_mul_of_nonneg_left hhead (show 0 ≤ r from norm_nonneg z)
      have ht := mul_le_mul_of_nonneg_left htail (sq_nonneg r)
      calc
        _ ≤ r*B+r^2*(θ/2) := by simpa only [Finset.mul_sum] using add_le_add hh ht
        _ = _ := by ring
    _ ≤ Real.exp (C+θ*‖z‖^2) := by
      apply Real.exp_le_exp.mpr
      have hC : C*(2*θ)=B^2 := div_mul_cancel₀ _ (by positivity)
      change B*r+θ/2*r^2 ≤ C+θ*r^2
      nlinarith [sq_nonneg (θ*r-B)]

/-- Branch-independent logarithmic form; zero values are harmless for
this upper bound under Lean's totalized real logarithm. -/
theorem exists_denseSaddlePairedPolynomial_log_bound
    {a : ℕ → ℝ} (hs : Summable (fun j : ℕ => (a (j+1))⁻¹^2))
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N z,
      Real.log ‖denseSaddlePairedPolynomial a N z‖ ≤ C+θ*‖z‖^2 := by
  obtain ⟨C,hC,h⟩ := exists_denseSaddlePairedPolynomial_gaussian_bound hs hθ
  refine ⟨C,hC,fun N z => ?_⟩
  by_cases hz : ‖denseSaddlePairedPolynomial a N z‖ = 0
  · rw [hz,Real.log_zero]; positivity
  · exact (Real.log_le_iff_le_exp (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mpr (h N z)

end
end InfiniteDyson
