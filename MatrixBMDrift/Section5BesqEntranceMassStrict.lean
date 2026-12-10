module

public import MatrixBMDrift.Section5BesqEntranceMassJets
import MatrixBMDrift.FibrePositivity

/-! The exact zero-start entrance mass for every distinct nonnegative drift
spectrum, by the source's scalar-jet Andréief calculation. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Matrix
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

private theorem section5_divided_jet_pair {ν rate : ℝ}
    (hν : 0 ≤ ν) (hRate : 0 ≤ rate) (t : Time) (ht : 0 < t) (j : ℕ) :
    IntegrableOn (fun y => dividedDerivative j (fun x => besqDensity ν t x y) 0 *
      besselPhi ν rate y) (Ioi (0:ℝ)) ∧
    (∫ y in Ioi (0:ℝ), dividedDerivative j (fun x => besqDensity ν t x y) 0 *
      besselPhi ν rate y) = Real.exp (rate*(t:ℝ)) *
        dividedDerivative j (besselPhi ν rate) 0 := by
  have hi := (section5_besq_zero_jet_pair hν hRate t ht j 0).1
  simp only [Nat.cast_zero,add_zero] at hi
  have he : (fun y => dividedDerivative j (fun x => besqDensity ν t x y) 0 *
      besselPhi ν rate y) = (fun y => ((j.factorial:ℝ))⁻¹ *
        (iteratedDeriv j (fun x => besqDensity ν t x y) 0 * besselPhi ν rate y)) := by
    funext y
    unfold dividedDerivative
    ring
  rw [he]
  constructor
  · exact hi.const_mul _
  · rw [integral_const_mul,section5_integral_besq_zero_jet_besselPhi hν hRate t ht j]
    unfold dividedDerivative
    ring

/-- Ordered Andréief pairs the zero-state transition jets against the
Bessel eigenfunctions. The result is the exact confluent eigenfunction
normalizer, multiplied by its scalar time eigenvalue. -/
theorem section5_integral_zero_entrance_alternants {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (μ : Row n) (hμ : ∀ i, 0 ≤ μ i) (t : Time) (ht : 0 < t) :
    IntegrableOn (fun y : Row n =>
      (Matrix.of fun i j : Fin n => dividedDerivative i.val (fun x => besqDensity ν t x (y j)) 0).det *
      (Matrix.of fun i j : Fin n => besselPhi ν (μ i/2) (y j)).det) (positiveChamber n) ∧
    (∫ y in positiveChamber n,
      (Matrix.of fun i j : Fin n => dividedDerivative i.val (fun x => besqDensity ν t x (y j)) 0).det *
      (Matrix.of fun i j : Fin n => besselPhi ν (μ i/2) (y j)).det) =
      Real.exp ((∑ i, μ i)*(t:ℝ)/2) *
        (Matrix.of fun i j : Fin n => dividedDerivative i.val (besselPhi ν (μ j/2)) 0).det := by
  let ρ := volume.restrict (Ioi (0:ℝ))
  let f (i : Fin n) (y : ℝ) := dividedDerivative i.val (fun x => besqDensity ν t x y) 0
  let g (j : Fin n) (y : ℝ) := besselPhi ν (μ j/2) y
  have hp (i j : Fin n) := section5_divided_jet_pair hν (div_nonneg (hμ j) (by norm_num) : 0 ≤ μ j/2) t ht i.val
  have hInt (i j : Fin n) : Integrable (fun y => f i y*g j y) ρ := (hp i j).1
  have hI := InterlacingDiffusions.integrableOn_ordered_andreief ρ f g hInt
  have hE := InterlacingDiffusions.integral_ordered_andreief ρ f g hInt
  have hMeas : (Measure.pi (fun _ : Fin n => ρ)).restrict (InterlacingDiffusions.strictChamber n) =
      (volume : Measure (Row n)).restrict (positiveChamber n) := restrict_pi_orderedIn (Ioi 0) n
  change Integrable _ ((Measure.pi (fun _ : Fin n => ρ)).restrict
    (InterlacingDiffusions.strictChamber n)) at hI
  rw [hMeas] at hI hE
  constructor
  · exact hI
  · rw [hE]
    have he (i j : Fin n) : (∫ y, f i y*g j y ∂ρ) =
        Real.exp ((μ j/2)*(t:ℝ)) * dividedDerivative i.val (besselPhi ν (μ j/2)) 0 := (hp i j).2
    simp_rw [he]
    rw [Matrix.det_mul_row]
    congr 1
    rw [← Real.exp_sum]
    congr 1
    rw [← Finset.sum_mul,← Finset.sum_div]
    ring

/-- The zero-state density as the literal pair of alternants used in
ordered Andréief. -/
theorem section5_driftSpectralDensity_zero_eq_alternants {n : ℕ} {ν : ℝ}
    (hν : 0 ≤ ν) {μ : Row n} (hμ : StrictMono μ) (t : Time)
    {y : Row n} (hy : y ∈ positiveChamber n) :
    driftSpectralDensity ν μ t 0 y =
      Real.exp (-(∑ i,μ i)*(t:ℝ)/2) /
        ((∏ i : Fin n, doubleBesselZeroCoefficient ν i.val)*crossBlockVandermonde μ) *
      ((Matrix.of fun i j : Fin n => dividedDerivative i.val (fun x => besqDensity ν t x (y j)) 0).det *
        (Matrix.of fun i j : Fin n => besselPhi ν (μ i/2) (y j)).det) := by
  have hC : (∏ i : Fin n, doubleBesselZeroCoefficient ν i.val) ≠ 0 :=
    (Finset.prod_pos (fun i _ => doubleBesselZeroCoefficient_pos hν i.val)).ne'
  have hB (a z : ℝ) : besselSeries ν (a*z) = besselPhi ν (a/2) z := by
    unfold besselPhi
    congr 1
    ring
  rw [driftSpectralDensity,doubleAlternant_besselSeries_zero_right hν,
    doubleAlternant_of_strictMono _ hμ hy.2]
  simp only [hB]
  unfold centralSpectralDensity
  simp only [crossBlockVandermonde_zero,confluenceOrder_zero,Pi.zero_apply,div_one]
  field_simp [(crossBlockVandermonde_pos hy.2).ne',hC,(crossBlockVandermonde_pos hμ).ne']

/-- Absolute integrability of the literal zero-entrance density. -/
theorem integrableOn_driftSpectralDensity_zero_of_strict {n : ℕ} {ν : ℝ}
    (hν : 0 ≤ ν) {μ : Row n} (hμ : StrictMono μ) (hμ0 : ∀ i, 0 ≤ μ i)
    (t : Time) (ht : 0 < t) :
    IntegrableOn (driftSpectralDensity ν μ t (0 : Row n)) (positiveChamber n) := by
  refine ((section5_integral_zero_entrance_alternants hν μ hμ0 t ht).1.const_mul
    (Real.exp (-(∑ i,μ i)*(t:ℝ)/2) /
      ((∏ i : Fin n, doubleBesselZeroCoefficient ν i.val)*crossBlockVandermonde μ))).congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_positiveChamber n)] with y hy
  exact (section5_driftSpectralDensity_zero_eq_alternants hν hμ t hy).symm

/-- Distinct drift spectra: the actual confluent density at start zero has
ordinary integral one. This includes a zero drift eigenvalue. -/
theorem integral_driftSpectralDensity_zero_eq_one_of_strict {n : ℕ} {ν : ℝ}
    (hν : 0 ≤ ν) {μ : Row n} (hμ : StrictMono μ) (hμ0 : ∀ i, 0 ≤ μ i)
    (t : Time) (ht : 0 < t) :
    (∫ y in positiveChamber n, driftSpectralDensity ν μ t (0 : Row n) y) = 1 := by
  let C := ∏ i : Fin n, doubleBesselZeroCoefficient ν i.val
  let V := crossBlockVandermonde μ
  have hC : C ≠ 0 := (Finset.prod_pos (fun i _ => doubleBesselZeroCoefficient_pos hν i.val)).ne'
  have hV : V ≠ 0 := (crossBlockVandermonde_pos hμ).ne'
  let F (y : Row n) :=
    (Matrix.of fun i j : Fin n => dividedDerivative i.val (fun x => besqDensity ν t x (y j)) 0).det *
      (Matrix.of fun i j : Fin n => besselPhi ν (μ i/2) (y j)).det
  have hF (y : Row n) (hy : y ∈ positiveChamber n) :
      driftSpectralDensity ν μ t 0 y = Real.exp (-(∑ i,μ i)*(t:ℝ)/2)/(C*V)*F y :=
    section5_driftSpectralDensity_zero_eq_alternants hν hμ t hy
  have hD : (Matrix.of fun i j : Fin n => dividedDerivative i.val (besselPhi ν (μ j/2)) 0).det = C*V := by
    have hA := doubleAlternant_besselSeries_zero_right hν μ
    rw [doubleAlternant,crossBlockVandermonde_zero,mul_one] at hA
    simp only [confluenceOrder_eq_zero_of_injective hμ.injective,confluenceOrder_zero,
      Pi.zero_apply,dividedDerivative_zero] at hA
    have he : (Matrix.of fun i j : Fin n => dividedDerivative j.val
        (fun z => besselSeries ν (μ i*z)) 0) =
        (Matrix.of fun i j : Fin n => dividedDerivative i.val (besselPhi ν (μ j/2)) 0)ᵀ := by
      ext i j
      simp only [Matrix.of_apply,Matrix.transpose_apply]
      congr 2
      funext z
      unfold besselPhi
      congr 1
      ring
    rw [he,Matrix.det_transpose] at hA
    exact (div_eq_iff hV).mp hA
  rw [setIntegral_congr_fun (measurableSet_positiveChamber n) hF,integral_const_mul]
  rw [(section5_integral_zero_entrance_alternants hν μ hμ0 t ht).2,hD]
  rw [show -(∑ i,μ i)*(t:ℝ)/2 = -((∑ i,μ i)*(t:ℝ)/2) by ring,Real.exp_neg]
  field_simp

end MatrixBMDrift
