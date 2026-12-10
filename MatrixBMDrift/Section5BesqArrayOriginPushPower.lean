module
public import MatrixBMDrift.Section5BesqArrayOriginPushScaling
public import MatrixBMDrift.BesselBoundaries

/-! A noncompact one-layer BESQ contact estimate. The singular scale
weight is canceled by the bracket and the interlacing speed weight. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory InterlacingDiffusions
open InterlacingDiffusions.Stochastic LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology
namespace MatrixBMDrift

/-- Uniform cancellation at a BESQ equal-width contact, including ν=0.
There is no lower bound on y and no compact spatial chart. -/
lemma besq_contact_power_weight_le {ν x y : ℝ} (hν : 0 ≤ ν)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 0 < y) :
    ((1/2:ℝ)*(4*x+4*y))*((1/2:ℝ)*x^ν)*y^(-ν-1) ≤ 2 := by
  have hp : 0 < y^(ν+1) := Real.rpow_pos_of_pos hy _
  have hpow := Real.rpow_le_rpow hx hxy hν
  have hpowpos := Real.rpow_nonneg hx ν
  rw [show -ν-1 = -(ν+1) by ring,Real.rpow_neg hy.le,← div_eq_mul_inv]
  apply (div_le_iff₀ hp).mpr
  rw [Real.rpow_add hy,Real.rpow_one]
  calc
    _ ≤ (2*y)*y^ν := by nlinarith
    _ = _ := by ring

/-- The literal speed/scale weights in an actual Gibbs layer satisfy the
same contact bound; the constant is independent of y and ε. -/
theorem lintegral_besq_contact_speed_scale_le_four
    {ν y ε : ℝ} (hν : 0 ≤ ν) (hy : 0 < y) (hε : 0 < ε) :
    (∫⁻ x in Ioo 0 y, ENNReal.ofReal (besqGapHalfCurvatureCost ε x y *
      speedDensity (fun z => 2*z) (fun _ => 2*(ν+1)) x *
      scaleDensity (fun z => 2*z) (fun _ => 2*(ν+1)) y)) ≤ 4 := by
  calc
    _ ≤ ∫⁻ x in Ioo 0 y, ENNReal.ofReal (softAbsoluteCurvature ε (x-y))*2 := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro x hx
      rw [speedDensity_bessel hx.1,scaleDensity_bessel hy]
      have hw := besq_contact_power_weight_le hν hx.1.le hx.2.le hy
      have hq := softAbsoluteCurvature_nonneg ε (x-y)
      rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul hq]
      apply ENNReal.ofReal_le_ofReal
      unfold besqGapHalfCurvatureCost
      nlinarith
    _ = (∫⁻ x in Ioo 0 y, ENNReal.ofReal (softAbsoluteCurvature ε (x-y)))*2 :=
      lintegral_mul_const _ (((continuous_softAbsoluteCurvature ε hε).comp
        (continuous_id.sub continuous_const)).measurable.ennreal_ofReal)
    _ ≤ (2:ℝ≥0∞)*2 := mul_le_mul'
      ((lintegral_mono_set Ioo_subset_Icc_self).trans (lintegral_softAbsoluteCurvature_shift_le_two hy.le hε y)) le_rfl
    _ = 4 := by norm_num

/-- A nonnegative Bessel eigenfunction increases in its rate parameter. -/
lemma besselPhi_monotone_rate {ν x r s : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x)
    (hr : 0 ≤ r) (hrs : r ≤ s) : besselPhi ν r x ≤ besselPhi ν s x := by
  have hs : 0 ≤ s := hr.trans hrs
  have hh := besselPhi_monotone hν (by norm_num : (0:ℝ) ≤ 1)
    (show r*x ∈ Ici 0 from mul_nonneg hr hx)
    (show s*x ∈ Ici 0 from mul_nonneg hs hx) (mul_le_mul_of_nonneg_right hrs hx)
  simpa only [besselPhi,mul_one,mul_assoc] using hh

/-- The literal adjacent-rate eigenfunction factor in `gibbsLayerFactor`
is at most one on its interlacing interval. No rate separation is required. -/
lemma besq_gibbs_equal_pair_eigen_ratio_le_one {ν r s x y : ℝ}
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r ≤ s)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    besselPhi ν s x*besselPhi ν r x*(besselPhi ν s y)⁻¹^2 ≤ 1 := by
  have hs := hr.trans hrs
  have hy := hx.trans hxy
  have hpx := besselPhi_pos hν hs hx
  have hpy := besselPhi_pos hν hs hy
  have hpr := besselPhi_pos hν hr hx
  have hrate := besselPhi_monotone_rate hν hx hr hrs
  have hspace := besselPhi_monotone hν hs hx hy hxy
  have hprod : besselPhi ν s x*besselPhi ν r x ≤ (besselPhi ν s y)^2 := by
    calc
      _ ≤ besselPhi ν s y*besselPhi ν s y :=
        mul_le_mul hspace (hrate.trans hspace) hpr.le hpy.le
      _ = _ := by ring
  calc
    _ ≤ (besselPhi ν s y)^2*(besselPhi ν s y)⁻¹^2 :=
      mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
    _ = 1 := by field_simp [hpy.ne']

end MatrixBMDrift
