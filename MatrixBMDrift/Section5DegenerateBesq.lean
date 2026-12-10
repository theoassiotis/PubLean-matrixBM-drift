module

public import MatrixBMDrift.UnitaryBesselConfluenceDouble
public import MatrixBMDrift.BesqFellerConditioning

/-! The BESQ vanishing-rate limit in Remark 5.2. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped NNReal Topology BigOperators
open MatrixBMDrift.CompactHaarSchur

namespace MatrixBMDrift

/-- Along arbitrary strict drift spectra approaching the origin, the
ratio of the BESQ eigenfunction determinants tends to the Vandermonde
ratio in Remark 5.2. -/
theorem tendsto_besq_eigenfunction_determinant_ratio_zeroDrift
    {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν) {x y : Row n} (hx : StrictMono x) (hy : StrictMono y) :
    Tendsto (fun μ : Row n =>
      determinantH (besselPhi ν) (fun i => μ i / 2) y /
        determinantH (besselPhi ν) (fun i => μ i / 2) x)
      (𝓝[{μ : Row n | StrictMono μ}] (0 : Row n))
      (𝓝 (crossBlockVandermonde y / crossBlockVandermonde x)) := by
  let C := ∏ j : Fin n, doubleBesselZeroCoefficient ν j.val
  let B (μ z : Row n) := doubleAlternant (fun a b => besselSeries ν (a*b)) μ z
  have hC : C ≠ 0 := (Finset.prod_pos fun j _ => doubleBesselZeroCoefficient_pos hν j.val).ne'
  have hX := (tendsto_doubleAlternant_besselSeries_left_of_strict hν 0 x).const_mul
    (crossBlockVandermonde x)
  have hY := (tendsto_doubleAlternant_besselSeries_left_of_strict hν 0 y).const_mul
    (crossBlockVandermonde y)
  have hConv := hY.div hX (by
    rw [doubleAlternant_besselSeries_zero_left hν]
    exact mul_ne_zero (crossBlockVandermonde_ne_zero x) hC)
  rw [doubleAlternant_besselSeries_zero_left hν, doubleAlternant_besselSeries_zero_left hν,
    mul_div_mul_right _ _ hC] at hConv
  apply hConv.congr'
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  have hDet (z : Row n) (hz : StrictMono z) :
      determinantH (besselPhi ν) (fun i => μ i / 2) z =
        crossBlockVandermonde μ * (crossBlockVandermonde z * B μ z) := by
    have hentry (i j : Fin n) :
        besselPhi ν (μ i / 2) (z j) = besselSeries ν (μ i * z j) := by
      unfold besselPhi
      congr 1
      ring
    rw [determinantH, show B μ z = _ from doubleAlternant_of_strictMono _ hμ hz]
    simp only [hentry]
    field_simp [crossBlockVandermonde_ne_zero μ, crossBlockVandermonde_ne_zero z]
  rw [hDet y hy, hDet x hx, mul_div_mul_left _ _ (crossBlockVandermonde_ne_zero μ)]
  rfl

/-- The literal noncentral spectral density tends pointwise to the
central density in the same vanishing-drift limit. -/
theorem tendsto_driftSpectralDensity_zeroDrift {n : ℕ} {ν : ℝ}
    (hν : 0 ≤ ν) (t : Time) (x y : Row n) :
    Tendsto (fun μ : Row n => driftSpectralDensity ν μ t x y)
      (𝓝[{μ : Row n | StrictMono μ}] (0 : Row n))
      (𝓝 (centralSpectralDensity ν t x y)) := by
  let B (μ z : Row n) := doubleAlternant (fun a b => besselSeries ν (a*b)) μ z
  have hB : B 0 x ≠ 0 := by
    rw [show B 0 x = ∏ j : Fin n, doubleBesselZeroCoefficient ν j.val from
      doubleAlternant_besselSeries_zero_left hν x]
    exact (Finset.prod_pos fun j _ => doubleBesselZeroCoefficient_pos hν j.val).ne'
  have hX : Tendsto (fun μ => B μ x) (𝓝[{μ : Row n | StrictMono μ}] 0) (𝓝 (B 0 x)) :=
    tendsto_doubleAlternant_besselSeries_left_of_strict hν 0 x
  have hY : Tendsto (fun μ => B μ y) (𝓝[{μ : Row n | StrictMono μ}] 0) (𝓝 (B 0 y)) :=
    tendsto_doubleAlternant_besselSeries_left_of_strict hν 0 y
  have hExp : Continuous (fun μ : Row n => Real.exp (-(∑ i, μ i) * (t : ℝ) / 2)) := by
    fun_prop
  have hQuot : Tendsto (fun μ => B μ y / B μ x)
      (𝓝[{μ : Row n | StrictMono μ}] 0) (𝓝 (B 0 y / B 0 x)) := hY.div hX hB
  have he : B 0 y = B 0 x :=
    (doubleAlternant_besselSeries_zero_left hν y).trans (doubleAlternant_besselSeries_zero_left hν x).symm
  rw [he, div_self hB] at hQuot
  have hE : Tendsto (fun μ : Row n => Real.exp (-(∑ i, μ i) * (t : ℝ) / 2))
      (𝓝[{μ : Row n | StrictMono μ}] 0) (𝓝 1) := by
    have hc := (hExp.continuousAt : ContinuousAt (fun μ : Row n =>
      Real.exp (-(∑ i, μ i) * (t : ℝ) / 2)) 0).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {μ : Row n | StrictMono μ}))
    simpa only [Pi.zero_apply, Finset.sum_const_zero, neg_zero, zero_mul, zero_div,
      Real.exp_zero] using hc
  change Tendsto (fun μ : Row n =>
    Real.exp (-(∑ i, μ i) * (t : ℝ) / 2) * (B μ y / B μ x) * centralSpectralDensity ν t x y)
    (𝓝[{μ : Row n | StrictMono μ}] 0) (𝓝 (centralSpectralDensity ν t x y))
  have h := ((hE.mul hQuot).mul tendsto_const_nhds (b := centralSpectralDensity ν t x y))
  simpa only [one_mul] using h

end MatrixBMDrift
