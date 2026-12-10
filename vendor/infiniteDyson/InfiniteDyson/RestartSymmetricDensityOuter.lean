module

public import InfiniteDyson.RestartSymmetricDensityWegner
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The square-root-rank arithmetic in the outer-region estimate (5.45).
The external Gaussian perturbation estimate remains an exact native-law
expected-count hypothesis. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace InfiniteDyson
noncomputable section

/-- The UC rank bound and the outer-region inequality imply the required
sublinear square-root rank growth. -/
theorem sqrt_le_rpow_growth_of_outer_rank {m e r q A : ℝ}
    (he : 0 ≤ e) (hr : 0 ≤ r) (hq : 1 ≤ q) (hA : 0 ≤ A)
    (hm : m ≤ A * (1+e+e^q)) (houter : e ≤ 16*r) :
    Real.sqrt m ≤ Real.sqrt (A*(17+16^q)) * (1+r^(q/2)) := by
  have hrq : 0 ≤ r^q := Real.rpow_nonneg hr _
  have hr1 : r ≤ 1+r^q := by
    by_cases h : r ≤ 1
    · linarith
    · have hh := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hq
      rw [Real.rpow_one] at hh
      linarith
  have heq : e^q ≤ 16^q*r^q := by
    calc e^q ≤ (16*r)^q := Real.rpow_le_rpow he houter (by linarith)
         _ = 16^q*r^q := Real.mul_rpow (by norm_num) hr
  have hD : 0 ≤ A*(17+16^q) := by positivity
  have hmass : m ≤ (A*(17+16^q))*(1+r^q) := by
    apply hm.trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hA
    have he' : e ≤ 16*(1+r^q) := houter.trans (mul_le_mul_of_nonneg_left hr1 (by norm_num))
    nlinarith [Real.rpow_nonneg (show 0 ≤ (16:ℝ) by norm_num) q]
  have hz : 0 ≤ r^(q/2) := Real.rpow_nonneg hr _
  have hzsq : (r^(q/2))^2 = r^q := by
    calc (r^(q/2))^2 = r^((q/2)*2) := by rw [Real.rpow_mul hr, Real.rpow_two]
         _ = r^q := by congr 1; ring
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hsq := Real.sq_sqrt hD
  nlinarith [mul_nonneg hD hz]

/-- The exact native expected-count input gives the actual finite diagonal
bound uniformly beyond one sixteenth of the finite edge. -/
theorem RestartClosedFamily.exists_outer_density_bound_of_expected_counts
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (F : RestartClosedFamily ξ v) {t q A C : ℝ} (ht : 0 < t)
    (hq : 1 ≤ q) (hA : 0 < A) (hC : 0 < C)
    (m : ℕ → ℕ) (edge : ℕ → ℝ) (hedge : ∀ n, 0 ≤ edge n)
    (hrank : ∀ n, (m n : ℝ) ≤ A*(1+edge n+(edge n)^q))
    (hcount : ∀ n a c, a < c → (∫⁻ z, (z t).mass (Ioc a c) ∂F.law n) ≤
      ENNReal.ofReal ((C*Real.sqrt (m n))*(c-a))) :
    ∃ B : ℝ, 0 < B ∧ ∀ n x, edge n ≤ 16*|x| →
      restartLawDensity F.kernels t (some n) x ≤ B*(1+|x|^(q/2)) := by
  refine ⟨C * Real.sqrt (A*(17+16^q)), by positivity, ?_⟩
  intro n x hx
  have hc := (F.parameter n).continuous_diagonal_re hv.1.1
    (t := t) (by rw [(F.natural n).times_eq_positive]; exact ht)
  have hd := (F.determinantal n).diagonal_re_le_of_expected_interval_count ht hc
    (mul_nonneg hC.le (Real.sqrt_nonneg _)) (hcount n) x
  exact hd.trans (by
    change C*Real.sqrt (m n) ≤ _
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left
      (sqrt_le_rpow_growth_of_outer_rank (hedge n) (abs_nonneg x) hq hA.le (hrank n) hx) hC.le)

end
end InfiniteDyson
