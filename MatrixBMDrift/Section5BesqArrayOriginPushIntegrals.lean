module
public import MatrixBMDrift.Section5BesqArrayOriginPushPair

/-! Ordinary and cross-contact integrations of singular BESQ Gibbs factors. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory InterlacingDiffusions
open InterlacingDiffusions.Stochastic LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology
namespace MatrixBMDrift

theorem besq_pair_speed_integral_zero {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    (∫⁻ y in Ioo 0 x, ENNReal.ofReal
      (speedDensity (fun z => 2 * z) (fun _ => 2 * (ν + 1)) y)) =
        ENNReal.ofReal ((1 / 2) * x ^ (ν + 1) / (ν + 1)) := by
  have heq : (∫⁻ y in Ioo 0 x, ENNReal.ofReal
      (speedDensity (fun z => 2 * z) (fun _ => 2 * (ν + 1)) y)) =
      ∫⁻ y in Ioo 0 x, ENNReal.ofReal ((1 / 2) * y ^ ν) := by
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro y hy
    dsimp only
    rw [speedDensity_bessel hy.1]
  rw [heq]
  have hi : IntegrableOn (fun y : ℝ => (1 / 2) * y ^ ν) (Ioo 0 x) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hx).mpr (by linarith)).const_mul (1 / 2)
  have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 x)] (fun y : ℝ => (1 / 2) * y ^ ν) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg hy.1.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_const_mul]
  have hr := integral_rpow (a := 0) (b := x) (r := ν) (Or.inl (by linarith : -1 < ν))
  rw [intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo,
    Real.zero_rpow (by linarith : ν + 1 ≠ 0), sub_zero] at hr
  rw [hr]
  congr 1
  ring

/-- The singular scale weight cancels the full speed integral exactly. -/
theorem lintegral_besq_speed_scale_pair_eq {ν y : ℝ} (hν : 0 ≤ ν) (hy : 0 < y) :
    (∫⁻ x in Ioo 0 y, ENNReal.ofReal
      (speedDensity (fun z => 2*z) (fun _ => 2*(ν+1)) x *
        scaleDensity (fun z => 2*z) (fun _ => 2*(ν+1)) y)) =
      ENNReal.ofReal (1/(2*(ν+1))) := by
  have hs : 0 ≤ scaleDensity (fun z => 2*z) (fun _ => 2*(ν+1)) y := (scaleDensity_pos _ _ _).le
  simp_rw [ENNReal.ofReal_mul' hs]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,besq_pair_speed_integral_zero hν hy,scaleDensity_bessel hy,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (1/2:ℝ)*y^(ν+1)/(ν+1))]
  congr 1
  rw [show -ν-1 = -(ν+1) by ring,Real.rpow_neg hy.le]
  field_simp [(Real.rpow_pos_of_pos hy (ν+1)).ne',show ν+1 ≠ 0 by linarith]

/-- The complete actual scalar Gibbs pair has bounded total mass, uniformly
at the origin and at coalescing adjacent drift rates. -/
theorem lintegral_besq_gibbs_scalar_pair_le {ν r s y : ℝ}
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hy : 0 < y) :
    (∫⁻ x in Ioo 0 y, ENNReal.ofReal (besqGibbsScalarPairWeight ν r s x y)) ≤
      ENNReal.ofReal (1/(2*(ν+1))) := by
  rw [← lintegral_besq_speed_scale_pair_eq hν hy]
  exact setLIntegral_mono' measurableSet_Ioo (fun x hx => ENNReal.ofReal_le_ofReal
    (besqGibbsScalarPairWeight_le_speed_scale hν hr hrs hx.1 hx.2.le))

/-- Integrating the actual gap bracket against curvature on a bounded
positive interval costs one spatial scale, uniformly in the contact point. -/
theorem lintegral_besq_contact_box_le {R z ε : ℝ} (hR : 0 < R)
    (hz : z ∈ Icc 0 R) (hε : 0 < ε) :
    (∫⁻ y in Ioo 0 R, ENNReal.ofReal (besqGapHalfCurvatureCost ε y z)) ≤
      ENNReal.ofReal (8*R) := by
  calc
    _ ≤ ∫⁻ y in Ioo 0 R, ENNReal.ofReal (softAbsoluteCurvature ε (y-z))*ENNReal.ofReal (4*R) := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro y hy
      rw [← ENNReal.ofReal_mul (softAbsoluteCurvature_nonneg _ _)]
      apply ENNReal.ofReal_le_ofReal
      unfold besqGapHalfCurvatureCost
      have hq := softAbsoluteCurvature_nonneg ε (y-z)
      calc
        _ = softAbsoluteCurvature ε (y-z)*(2*y+2*z) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hy.2,hz.2]) hq
    _ = (∫⁻ y in Ioo 0 R, ENNReal.ofReal (softAbsoluteCurvature ε (y-z)))*ENNReal.ofReal (4*R) :=
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ 2*ENNReal.ofReal (4*R) := mul_le_mul'
      ((lintegral_mono_set Ioo_subset_Icc_self).trans
        (lintegral_softAbsoluteCurvature_shift_le_two hR.le hε z)) le_rfl
    _ = _ := by rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]; congr 1; ring

/-- For a contact with an even particle, integrate its paired odd particle
first. This is uniform at y=0 and for coalescing rates; z may be any other
particle, including a top particle, inside the same maximum-coordinate box. -/
theorem lintegral_besq_gibbs_pair_cross_contact_le {ν r s R z ε : ℝ}
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hR : 0 < R)
    (hz : z ∈ Icc 0 R) (hε : 0 < ε) :
    (∫⁻ y in Ioo 0 R, ∫⁻ x in Ioo 0 y, ENNReal.ofReal
      (besqGapHalfCurvatureCost ε y z*besqGibbsScalarPairWeight ν r s x y)) ≤
      ENNReal.ofReal (8*R)*ENNReal.ofReal (1/(2*(ν+1))) := by
  calc
    _ ≤ ∫⁻ y in Ioo 0 R, ENNReal.ofReal (besqGapHalfCurvatureCost ε y z)*
        ENNReal.ofReal (1/(2*(ν+1))) := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro y hy
      have hcost := besqGapHalfCurvatureCost_nonneg ε hy.1.le hz.1
      simp_rw [ENNReal.ofReal_mul hcost]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul' le_rfl (lintegral_besq_gibbs_scalar_pair_le hν hr hrs hy.1)
    _ = (∫⁻ y in Ioo 0 R, ENNReal.ofReal (besqGapHalfCurvatureCost ε y z))*
        ENNReal.ofReal (1/(2*(ν+1))) := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul' (lintegral_besq_contact_box_le hR hz hε) le_rfl

end MatrixBMDrift
