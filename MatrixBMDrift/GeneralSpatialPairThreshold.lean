module

public import MatrixBMDrift.EntranceEigenfunctionLimits
public import MatrixBMDrift.GeneralSpatialDiffusionData

/-! Integrating successive physical threshold transfers gives the finite
ratio difference at the entrance. The scale and speed normalizations cancel. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Filter Set MeasureTheory
open scoped Topology

namespace MatrixBMDrift

/-- Two physical threshold integrations move a scalar ratio across an
equal and an unequal array edge. Both genuine local products are integrable. -/
theorem DiffusionFamily.HasSmoothCoefficients.entrance_eigenfunctionRatio_pairThreshold
    {D : DiffusionFamily} (hD : D.HasSmoothCoefficients) (hI : D.interval = Ioi 0)
    (he : EntranceZeroNaturalInfinity D.a D.b) (r θ κ : ℝ) (hr : 0 ≤ r) (hrκ : r < κ)
    (hrD : D.IsAdmissibleAt r) (hθD : D.IsAdmissibleAt θ)
    (hκD : D.IsAdmissibleAt κ) :
    let e := fun z => D.eigenfunction κ z * D.eigenfunction θ z * speedDensity D.a D.b z
    let s := fun z => (D.eigenfunction κ z)⁻¹ ^ 2 * scaleDensity D.a D.b z
    let f := fun z => D.eigenfunction r z / D.eigenfunction θ z
    let q := fun z => D.eigenfunction r z / D.eigenfunction κ z
    let J := fun y => ∫ z in Ioo 0 y, f z * e z
    ∃ c : ℝ, 0 < c ∧ Tendsto q (𝓝[>] 0) (𝓝 c) ∧
      ∀ y > 0, IntegrableOn (fun z => f z * e z) (Ioo 0 y) ∧
        IntegrableOn (fun z => J z * s z) (Ioo 0 y) ∧
        (∫ z in Ioo 0 y, J z * s z) = (c - q y) / (κ - r) := by
  dsimp only
  let u := D.eigenfunction r
  let v := D.eigenfunction κ
  let w := D.eigenfunction θ
  let q (z : ℝ) := u z / v z
  let e (z : ℝ) := v z * w z * speedDensity D.a D.b z
  let s (z : ℝ) := (v z)⁻¹ ^ 2 * scaleDensity D.a D.b z
  let f (z : ℝ) := u z / w z
  let J (y : ℝ) := ∫ z in Ioo 0 y, f z * e z
  have hκ : 0 ≤ κ := hr.trans hrκ.le
  have hvpos (z : ℝ) (hz : z ∈ Ioi (0 : ℝ)) : 0 < v z := hκD.2.2.1 z (hI ▸ hz)
  have hwpos (z : ℝ) (hz : z ∈ Ioi (0 : ℝ)) : 0 < w z := hθD.2.2.1 z (hI ▸ hz)
  have ha : ContinuousOn D.a (Ioi 0) := hI ▸ hD.2.1.continuousOn
  have hb : ContinuousOn D.b (Ioi 0) := hI ▸ hD.2.2.1.continuousOn
  have ha0 (z : ℝ) (hz : z ∈ Ioi (0 : ℝ)) : D.a z ≠ 0 := (hD.2.2.2 z (hI ▸ hz)).ne'
  obtain ⟨hu,huL⟩ := hrD.eigenfunction_smooth_generator_on hr isOpen_Ioi hI.ge
  obtain ⟨hv,hvL⟩ := hκD.eigenfunction_smooth_generator_on hκ isOpen_Ioi hI.ge
  have hFlux (y : ℝ) (hy : 0 < y) :=
    entrance_eigenfunctionRatio_integral ha hb (hI ▸ hD.2.2.2) hu hv
      (hI ▸ hrD.2.2.1) hvpos (hI ▸ hrD.eigenfunction_monotoneOn hr) (hI ▸ hκD.eigenfunction_monotoneOn hκ)
      hr hκ huL hvL he hy
  have hProduct (z : ℝ) (hz : 0 < z) :
      v 1 ^ 2 * (q z * speedDensity D.a (wideDrift D.a D.b v) z) = f z * e z := by
    rw [speedDensity_wideDrift isOpen_Ioi ordConnected_Ioi zero_lt_one ha hb ha0 hv hvpos hz]
    dsimp [q,f,e]
    change v 1 ^ 2 * (u z / v z * ((v z / v 1) ^ 2 * speedDensity D.a D.b z)) =
      u z / w z * (v z * w z * speedDensity D.a D.b z)
    field_simp [(hvpos 1 zero_lt_one).ne', (hvpos z hz).ne', (hwpos z hz).ne']
  have hJE (z : ℝ) (hz : 0 < z) :
      J z = v 1 ^ 2 * ∫ y in Ioo 0 z, q y * speedDensity D.a (wideDrift D.a D.b v) y := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun y hy => (hProduct y hy.1).symm
  have hderiv (z : ℝ) (hz : 0 < z) : deriv q z / (r - κ) = J z * s z := by
    have hfz := (hFlux z hz).2.2
    change (r - κ) * (∫ y in Ioo 0 z, q y * speedDensity D.a (wideDrift D.a D.b v) y) =
      deriv q z / scaleDensity D.a (wideDrift D.a D.b v) z at hfz
    have hx := (eq_div_iff (scaleDensity_pos D.a (wideDrift D.a D.b v) z).ne').mp hfz
    rw [← hx,hJE z hz,scaleDensity_wideDrift (v := v) isOpen_Ioi ordConnected_Ioi zero_lt_one ha hb ha0 hv hvpos hz]
    dsimp [s]
    field_simp [(sub_ne_zero.mpr hrκ.ne), (hvpos z hz).ne']
  obtain ⟨c,hc,hcLim,hcFTC⟩ :=
    hD.entrance_eigenfunctionRatio_deriv_integral hI he r κ hr hrκ.le hrD hκD
  refine ⟨c,hc,hcLim,fun y hy => ?_⟩
  have hJint : IntegrableOn (fun z => f z * e z) (Ioo 0 y) := by
    apply IntegrableOn.congr_fun (f := fun z => v 1 ^ 2 * (q z * speedDensity D.a (wideDrift D.a D.b v) z))
    · exact (hFlux y hy).1.const_mul (v 1 ^ 2)
    · exact fun z hz => hProduct z hz.1
    · exact measurableSet_Ioo
  have hSint : IntegrableOn (fun z => J z * s z) (Ioo 0 y) := by
    apply IntegrableOn.congr_fun (f := fun z => deriv q z / (r-κ))
    · exact (hcFTC y hy).1.div_const (r-κ)
    · exact fun z hz => hderiv z hz.1
    · exact measurableSet_Ioo
  refine ⟨hJint,hSint,?_⟩
  change (∫ z in Ioo 0 y, J z * s z) = (c - q y) / (κ-r)
  rw [setIntegral_congr_fun measurableSet_Ioo (fun z hz => (hderiv z hz.1).symm),
    integral_div,(hcFTC y hy).2]
  rw [show r-κ = -(κ-r) by ring,div_neg,← neg_div,neg_sub]

end MatrixBMDrift
