module
public import MatrixBMDrift.Section5BesqArrayOriginPushPower

/-! Uniform noncompact contact bound for the literal individual factor
in a BESQ Gibbs odd/even layer, including coalescing adjacent rates. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory InterlacingDiffusions
open InterlacingDiffusions.Stochastic LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology
namespace MatrixBMDrift

/-- Exactly one scalar factor of `gibbsLayerFactor` for BESQ coefficients. -/
def besqGibbsScalarPairWeight (ν r s x y : ℝ) : ℝ :=
  besselPhi ν s x*besselPhi ν r x*
    speedDensity (fun z => 2*z) (fun _ => 2*(ν+1)) x *
    (besselPhi ν s y)⁻¹^2 * scaleDensity (fun z => 2*z) (fun _ => 2*(ν+1)) y

lemma besqGibbsScalarPairWeight_nonneg {ν r s x y : ℝ}
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hx : 0 < x) (hy : 0 < y) :
    0 ≤ besqGibbsScalarPairWeight ν r s x y := by
  unfold besqGibbsScalarPairWeight
  rw [speedDensity_bessel hx,scaleDensity_bessel hy]
  positivity [besselPhi_pos hν (hr.trans hrs) hx.le,besselPhi_pos hν hr hx.le,
    Real.rpow_pos_of_pos hx ν,Real.rpow_pos_of_pos hy (-ν-1)]

/-- The actual adjacent-rate factor is globally bounded by the bare
speed/scale factor on its full interlacing interval. -/
lemma besqGibbsScalarPairWeight_le_speed_scale {ν r s x y : ℝ}
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r ≤ s)
    (hx : 0 < x) (hxy : x ≤ y) :
    besqGibbsScalarPairWeight ν r s x y ≤
      speedDensity (fun z => 2*z) (fun _ => 2*(ν+1)) x *
      scaleDensity (fun z => 2*z) (fun _ => 2*(ν+1)) y := by
  have hy := hx.trans_le hxy
  have hw : 0 ≤ speedDensity (fun z => 2*z) (fun _ => 2*(ν+1)) x *
      scaleDensity (fun z => 2*z) (fun _ => 2*(ν+1)) y := by
    rw [speedDensity_bessel hx,scaleDensity_bessel hy]
    positivity
  calc
    _ = (besselPhi ν s x*besselPhi ν r x*(besselPhi ν s y)⁻¹^2)*
        (speedDensity (fun z => 2*z) (fun _ => 2*(ν+1)) x *
          scaleDensity (fun z => 2*z) (fun _ => 2*(ν+1)) y) := by
      unfold besqGibbsScalarPairWeight
      ring
    _ ≤ 1*(speedDensity (fun z => 2*z) (fun _ => 2*(ν+1)) x *
          scaleDensity (fun z => 2*z) (fun _ => 2*(ν+1)) y) :=
      mul_le_mul_of_nonneg_right (besq_gibbs_equal_pair_eigen_ratio_le_one hν hr hrs hx.le hxy) hw
    _ = _ := one_mul _

/-- A genuinely uniform contact estimate for one literal Gibbs factor.
The bound permits y↓0 and s−r↓0, and uses the actual BESQ bracket. -/
theorem lintegral_besq_gibbs_pair_contact_le_four {ν r s y ε : ℝ}
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hy : 0 < y) (hε : 0 < ε) :
    (∫⁻ x in Ioo 0 y, ENNReal.ofReal
      (besqGapHalfCurvatureCost ε x y*besqGibbsScalarPairWeight ν r s x y)) ≤ 4 := by
  apply le_trans _ (lintegral_besq_contact_speed_scale_le_four hν hy hε)
  apply setLIntegral_mono' measurableSet_Ioo
  intro x hx
  apply ENNReal.ofReal_le_ofReal
  have hh := mul_le_mul_of_nonneg_left
    (besqGibbsScalarPairWeight_le_speed_scale hν hr hrs hx.1 hx.2.le)
    (besqGapHalfCurvatureCost_nonneg ε hx.1.le hy.le)
  simpa only [mul_assoc] using hh

end MatrixBMDrift
