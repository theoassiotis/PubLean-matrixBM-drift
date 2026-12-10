module

public import MatrixBMDrift.WideBesqSemigroup
public import MatrixBMDrift.BesselEntranceNormalization
public import MatrixBMDrift.BesqVandermondeOrigin
import Mathlib.Data.Nat.Choose.Sum

/-! The scalar gamma--Bessel pair integrals in Lemma 5.9. The finite
polynomial in the shifted gamma shape is obtained from the proved
Chu--Vandermonde identity and exponential factorial moments. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators

namespace MatrixBMDrift

/-- The shifted central gamma expectation of the increasing BESQ
eigenfunction, as an explicit polynomial times an exponential. -/
def section5GammaBesselMoment (ν rate r : ℝ) (N : ℕ) : ℝ :=
  ((2:ℝ)^ν)⁻¹ * Real.exp (rate/(2*r)) *
    ∑ k ∈ Finset.range (N+1), (N.choose k : ℝ) * (rate/(2*r))^k /
      Real.Gamma ((ν+1)+(k:ℝ))

private theorem section5_coefficient_gammaMoment {ν rate r : ℝ}
    (hν : 0 ≤ ν) (hr : 0 < r) (N m : ℕ) :
    besselCoefficient ν rate m *
      (Real.Gamma ((N : ℝ)+ν+1+(m:ℝ)) /
        (Real.Gamma ((N:ℝ)+ν+1)*r^m)) =
      ((2:ℝ)^ν)⁻¹ * ((rate/(2*r))^m/(m.factorial:ℝ)) *
        (Real.Gamma ((ν+1)+(N:ℝ)+(m:ℝ)) /
          (Real.Gamma ((ν+1)+(m:ℝ))*Real.Gamma ((ν+1)+(N:ℝ)))) := by
  unfold besselCoefficient
  rw [show (N:ℝ)+ν+1=(ν+1)+(N:ℝ) by ring,
    show (m:ℝ)+ν+1=(ν+1)+(m:ℝ) by ring]
  simp only [div_pow,mul_pow]
  field_simp [hr.ne']

theorem section5_hasSum_gammaBesselMoment {ν rate r : ℝ}
    (hν : 0 ≤ ν) (hr : 0 < r) (N : ℕ) :
    HasSum (fun m : ℕ => besselCoefficient ν rate m *
      (Real.Gamma ((N:ℝ)+ν+1+(m:ℝ)) /
        (Real.Gamma ((N:ℝ)+ν+1)*r^m))) (section5GammaBesselMoment ν rate r N) := by
  let a := rate/(2*r)
  have hterm (m : ℕ) : besselCoefficient ν rate m *
      (Real.Gamma ((N:ℝ)+ν+1+(m:ℝ)) /
        (Real.Gamma ((N:ℝ)+ν+1)*r^m)) =
      ∑ k ∈ Finset.range (N+1),
        (((2:ℝ)^ν)⁻¹ * (N.choose k:ℝ) / Real.Gamma ((ν+1)+(k:ℝ))) *
          (a^m/(m.factorial:ℝ)*(m.descFactorial k:ℝ)) := by
    rw [section5_coefficient_gammaMoment hν hr, gamma_chuVandermonde (by linarith : 0 < ν+1),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    dsimp [a]
    ring
  have hs := hasSum_sum (s := Finset.range (N+1)) (fun k _ =>
    (hasSum_exp_factorialMoment a k).mul_left
      (((2:ℝ)^ν)⁻¹ * (N.choose k:ℝ) / Real.Gamma ((ν+1)+(k:ℝ))))
  have hv : (∑ k ∈ Finset.range (N+1),
      (((2:ℝ)^ν)⁻¹ * (N.choose k:ℝ) / Real.Gamma ((ν+1)+(k:ℝ))) *
        (a^k * Real.exp a)) = section5GammaBesselMoment ν rate r N := by
    unfold section5GammaBesselMoment
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    dsimp [a]
    ring
  rw [hv] at hs
  convert hs using 1
  funext m
  exact hterm m

/-- The shifted gamma--Bessel expectation is finite and explicit for every
integer shift, including spectral rate zero. -/
theorem section5_lintegral_gammaBesselMoment {ν rate r : ℝ}
    (hν : 0 ≤ ν) (hRate : 0 ≤ rate) (hr : 0 < r) (N : ℕ) :
    (∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (besselPhi ν rate y) *
      gammaPDF ((N:ℝ)+ν+1) r y) = ENNReal.ofReal (section5GammaBesselMoment ν rate r N) := by
  rw [lintegral_besselPhi_gamma hν hRate (by positivity) hr]
  have hp (m : ℕ) : 0 ≤ besselCoefficient ν rate m := besselCoefficient_nonneg hν hRate m
  simp_rw [← ENNReal.ofReal_mul (hp _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (hp m) (by positivity))
    (section5_hasSum_gammaBesselMoment hν hr N).summable,
    (section5_hasSum_gammaBesselMoment hν hr N).tsum_eq]

theorem section5_integrable_gammaBesselMoment {ν rate r : ℝ}
    (hν : 0 ≤ ν) (hRate : 0 ≤ rate) (hr : 0 < r) (N : ℕ) :
    IntegrableOn (fun y => gammaPDFReal ((N:ℝ)+ν+1) r y * besselPhi ν rate y) (Ioi (0:ℝ)) := by
  have hn : ∀ᵐ y ∂(volume.restrict (Ioi (0:ℝ))),
      0 ≤ gammaPDFReal ((N:ℝ)+ν+1) r y * besselPhi ν rate y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (gammaPDFReal_nonneg (by positivity) hr y) (besselPhi_pos hν hRate hy.le).le
  refine ⟨((measurable_gammaPDFReal _ _).mul (contDiff_besselPhi hν rate).continuous.measurable).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal hn]
  have he : (∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal
      (gammaPDFReal ((N:ℝ)+ν+1) r y * besselPhi ν rate y)) =
      ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (besselPhi ν rate y) * gammaPDF ((N:ℝ)+ν+1) r y := by
    apply lintegral_congr
    intro y
    rw [ENNReal.ofReal_mul (gammaPDFReal_nonneg (by positivity) hr y)]
    exact mul_comm _ _
  rw [he,section5_lintegral_gammaBesselMoment hν hRate hr N]
  exact ENNReal.ofReal_lt_top

/-- The ordinary integral needed in the Andréief pairing of equation (46). -/
theorem section5_integral_gammaBesselMoment {ν rate r : ℝ}
    (hν : 0 ≤ ν) (hRate : 0 ≤ rate) (hr : 0 < r) (N : ℕ) :
    (∫ y in Ioi (0:ℝ), gammaPDFReal ((N:ℝ)+ν+1) r y * besselPhi ν rate y) =
      section5GammaBesselMoment ν rate r N := by
  have hn : ∀ᵐ y ∂(volume.restrict (Ioi (0:ℝ))),
      0 ≤ gammaPDFReal ((N:ℝ)+ν+1) r y * besselPhi ν rate y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (gammaPDFReal_nonneg (by positivity) hr y) (besselPhi_pos hν hRate hy.le).le
  rw [integral_eq_lintegral_of_nonneg_ae hn
    (section5_integrable_gammaBesselMoment hν hRate hr N).aestronglyMeasurable]
  have he : (∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal
      (gammaPDFReal ((N:ℝ)+ν+1) r y * besselPhi ν rate y)) =
      ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (besselPhi ν rate y) * gammaPDF ((N:ℝ)+ν+1) r y := by
    apply lintegral_congr
    intro y
    rw [ENNReal.ofReal_mul (gammaPDFReal_nonneg (by positivity) hr y)]
    exact mul_comm _ _
  rw [he,section5_lintegral_gammaBesselMoment hν hRate hr N,ENNReal.toReal_ofReal]
  unfold section5GammaBesselMoment
  positivity

/-- Pascal's identity in the shifted Gamma--Bessel moment. This is the
finite difference which cancels all lower-degree terms in equation (47). -/
theorem section5_gammaBesselMoment_succ {ν rate r : ℝ}
    (hr : 0 < r) (N : ℕ) :
    r * (section5GammaBesselMoment ν rate r (N+1) -
      section5GammaBesselMoment ν rate r N) =
      rate * section5GammaBesselMoment (ν+1) rate r N := by
  let a := rate/(2*r)
  have hp := Finset.sum_choose_succ_mul (R := ℝ)
    (fun k _ => a^k / Real.Gamma ((ν+1)+(k:ℝ))) N
  have hs : (∑ k ∈ Finset.range (N+1),
      (N.choose k:ℝ) * (a^(k+1)/Real.Gamma ((ν+1)+((k+1:ℕ):ℝ)))) =
      a * ∑ k ∈ Finset.range (N+1),
        (N.choose k:ℝ)*a^k/Real.Gamma (((ν+1)+1)+(k:ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Nat.cast_add,Nat.cast_one,pow_succ]
    rw [show ν+1+((k:ℝ)+1) = ν+1+1+(k:ℝ) by ring]
    ring
  have hp' : (∑ k ∈ Finset.range (N+1+1),
      ((N+1).choose k:ℝ)*a^k/Real.Gamma ((ν+1)+(k:ℝ))) =
      (∑ k ∈ Finset.range (N+1), (N.choose k:ℝ)*a^k/Real.Gamma ((ν+1)+(k:ℝ))) +
      a * ∑ k ∈ Finset.range (N+1),
        (N.choose k:ℝ)*a^k/Real.Gamma (((ν+1)+1)+(k:ℝ)) := by
    simpa only [hs, Nat.add_assoc, mul_div_assoc, show (1:ℕ)+1=2 by rfl] using hp
  unfold section5GammaBesselMoment
  change r * (((2:ℝ)^ν)⁻¹*Real.exp a* _ - ((2:ℝ)^ν)⁻¹*Real.exp a* _) =
    rate * (((2:ℝ)^(ν+1))⁻¹*Real.exp a* _)
  rw [hp',Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
  dsimp [a]
  field_simp
  ring

end MatrixBMDrift
