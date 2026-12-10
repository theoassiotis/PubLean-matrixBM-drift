module

public import MatrixBMDrift.Section5BesqEntranceTheorem
public import MatrixBMDrift.CentralSpectralTranslationScaling
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Exact dilation of the zero-start central BESQ density, followed by the
rescaled noncentral entrance density used in the small-time collapse argument. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators

namespace MatrixBMDrift

theorem positiveChamber_smul_iff {n : ℕ} {c : ℝ} (hc : 0 < c) (y : Row n) :
    c • y ∈ positiveChamber n ↔ y ∈ positiveChamber n := by
  constructor
  · intro h
    refine ⟨fun i => (mul_pos_iff_of_pos_left hc).mp (h.1 i),?_⟩
    intro i j hij
    exact (mul_lt_mul_iff_right₀ hc).mp (h.2 hij)
  · intro h
    exact ⟨fun i => mul_pos hc (h.1 i),fun i j hij => mul_lt_mul_of_pos_left (h.2 hij) hc⟩

/-- The original zero-start density has the expected n-dimensional dilation,
for every real BESQ index ν≥0. -/
theorem centralSpectralDensity_zero_dilation {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    {t : Time} (ht : 0 < t) {y : Row n} (hy : y ∈ positiveChamber n) :
    (t : ℝ)^n * centralSpectralDensity ν t 0 ((t : ℝ) • y) =
      centralSpectralDensity ν 1 0 y := by
  have ht' : (0 : ℝ) < t := ht
  have hty := (positiveChamber_smul_iff ht' y).mpr hy
  let P : ℝ := ∏ i : Fin n, (t : ℝ)^i.val
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ht'.ne'
  have hV : crossBlockVandermonde ((t : ℝ) • y) = P * crossBlockVandermonde y := by
    change crossBlockVandermonde (fun i => (t : ℝ) * y i) = _
    have he := crossBlockVandermonde_const_mul ht'.ne' y
    simpa only [confluenceOrder_eq_zero_of_injective hy.2.injective,pow_zero,
      Finset.prod_const_one,one_mul,Pi.smul_apply,smul_eq_mul,P] using he
  have hCoeff : (∏ i : Fin n, doubleBesselZeroCoefficient ν i.val / ((t : ℝ)^2)^i.val) =
      (∏ i : Fin n, doubleBesselZeroCoefficient ν i.val) / P^2 := by
    rw [Finset.prod_div_distrib]
    congr 1
    dsimp [P]
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_mul,← pow_mul,Nat.mul_comm]
  have hw (j : Fin n) :
      (2*(t : ℝ))⁻¹ * (((t : ℝ) • y) j/(t : ℝ))^ν *
        Real.exp (-((t : ℝ) • y) j/(2*(t : ℝ))) =
      (t : ℝ)⁻¹ * ((2:ℝ)⁻¹ * (y j)^ν * Real.exp (-y j/2)) := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ ht'.ne',mul_inv_rev]
    have he : -((t : ℝ)*y j)/(2*(t : ℝ)) = -y j/2 := by field_simp
    rw [he]
    ring
  rw [centralSpectralDensity_zero hν t hty.2,centralSpectralDensity_zero hν 1 hy.2,
    hCoeff,hV]
  simp_rw [hw]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  simp only [NNReal.coe_one,one_pow,div_one,mul_one]
  rw [inv_pow]
  field_simp [hP,pow_ne_zero n ht'.ne']

/-- Whole-space density, with its strict-chamber restriction made explicit. -/
def besqEntranceFullDensity {n : ℕ} (ν : ℝ) (μ : ClosedChamber n) (t : Time) : Row n → ℝ :=
  (positiveChamber n).indicator (driftSpectralDensity ν μ.val t 0)

/-- Density after rescaling a positive-time entrance row by its time. -/
def besqEntranceRescaledDensity {n : ℕ} (ν : ℝ) (μ : ClosedChamber n) (t : Time) (y : Row n) : ℝ :=
  (t : ℝ)^n * besqEntranceFullDensity ν μ t ((t : ℝ) • y)

theorem integrable_besqEntranceFullDensity {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) {t : Time} (ht : 0 < t) :
    Integrable (besqEntranceFullDensity ν μ t) :=
  (integrable_indicator_iff (measurableSet_positiveChamber n)).mpr
    (integrableOn_driftSpectralDensity_zero_of_strict hν hμ μ.property.1 t ht)

theorem integral_besqEntranceFullDensity {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) {t : Time} (ht : 0 < t) :
    (∫ y, besqEntranceFullDensity ν μ t y) = 1 := by
  rw [besqEntranceFullDensity,integral_indicator (measurableSet_positiveChamber n),
    integral_driftSpectralDensity_zero_eq_one_of_strict hν hμ μ.property.1 t ht]

theorem integral_besqEntranceRescaledDensity {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) {t : Time} (ht : 0 < t) :
    Integrable (besqEntranceRescaledDensity ν μ t) ∧
      (∫ y, besqEntranceRescaledDensity ν μ t y) = 1 := by
  have ht' : (0 : ℝ) < t := ht
  refine ⟨((integrable_besqEntranceFullDensity hν μ hμ ht).comp_smul ht'.ne').const_mul _,?_⟩
  simp only [besqEntranceRescaledDensity]
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume _ (t : ℝ) (hR := ht'.le),
    Module.finrank_pi,Fintype.card_fin,
    integral_besqEntranceFullDensity hν μ hμ ht,smul_eq_mul,mul_one,
    mul_inv_cancel₀ (pow_ne_zero n ht'.ne')]

end MatrixBMDrift
