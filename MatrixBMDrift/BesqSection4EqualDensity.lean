module

public import MatrixBMDrift.BesqSection4Equal

/-! The equal-width upper Markov kernel has the paper's killed-dual
determinant density with the exact Doob ratio. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift

theorem wideBesqEqualUpperKernel_hasDensityOn {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row n) (hRate : orderedParametersBelow rate θ)
    {t : Time} (ht : 0 < t) (x : interiorStrictChamber (Ioi 0) n) :
    let W := dualWeight (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) rate θ
    let p := wideBesqKilledDualDensity hν hRate.1
    HasDensityOn ((wideBesqEqualUpperKernel hν hRate.1 rate t x).map
      (Subtype.val : interiorStrictChamber (Ioi 0) n → Row n)) volume (positiveChamber n)
      (fun y => Real.exp (-(∑ i, (rate i - θ))*(t : ℝ)) * (W y / W x.val) *
        (Matrix.of fun i j : Fin n => p t (x.val i) (y j)).det) := by
  classical
  intro W p
  let S := interiorStrictChamber (Ioi (0 : ℝ)) n
  let N := wideBesqEqualNormalizer ν rate θ
  let H (y : Row n) := if hy : y ∈ S then (N ⟨y, hy⟩).toReal else 0
  have hS := wideBesqEqual_static_inputs hν hRate
  have hNm : Measurable N := measurable_kernelNormalizer (wideBesqEqualPhysicalKernel ν θ n)
    (hS.1.comp measurable_liveYProjection)
  have hNp (y : S) : 0 < N y ∧ N y < ∞ := hS.2.2 y
  have hH : Measurable H :=
    hNm.ennreal_toReal.dite measurable_const (isOpen_interiorStrictChamber isOpen_Ioi n).measurableSet
  have hHval (y : S) : H y.val = (N y).toReal := dite_eq_left y.property
  have hs (y : Row n) (hy : y ∈ positiveChamber n) : y ∈ S := by
    change y ∈ interiorStrictChamber (Ioi 0) n
    rwa [← positiveChamber_eq_interiorStrictChamber]
  have hHp (y : Row n) (hy : y ∈ positiveChamber n) : 0 < H y := by
    let z : S := ⟨y, hs y hy⟩
    rw [show H y = (N z).toReal from hHval z]
    exact ENNReal.toReal_pos_iff.mpr (hNp z)
  have hh (y : S) : N y = ENNReal.ofReal (H y.val) := by
    rw [hHval, ENNReal.ofReal_toReal (hNp y).2.ne]
  let C : ℝ := ∏ i, (θ - rate i)
  have hC : C ≠ 0 :=
    (Finset.prod_pos (fun i _ => sub_pos.mpr (hRate.2.2 i).2)).ne'
  have hHreal (y : S) : H y.val = W y.val / C := by
    rw [hHval, show N y = ENNReal.ofReal (W y.val / C) from wideBesqEqualNormalizer_eq hν rate hRate y]
    have hp : 0 < ENNReal.ofReal (W y.val / C) := by
      rw [← show N y = ENNReal.ofReal (W y.val / C) from wideBesqEqualNormalizer_eq hν rate hRate y]
      exact (hNp y).1
    exact ENNReal.toReal_ofReal (ENNReal.ofReal_pos.mp hp).le
  have hD := actualFellerKMDoobKernel_hasDensityOn (wideBesqDualFamily hν hRate.1)
    (wideBesqDual_regularOn hν hRate.1) zero_lt_one (by norm_num : (0 : ℝ) < 1/2)
    H hH hHp N hh ht x (eigenRate := ∑ i, (rate i - θ))
  apply hD.congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_positiveChamber n)] with y hy
  change (Matrix.of fun i j : Fin n => p t (x.val i) (y j)).det *
      (Real.exp (-(∑ i, (rate i - θ))*(t : ℝ)) * (H y / H x.val)) =
    Real.exp (-(∑ i, (rate i - θ))*(t : ℝ)) * (W y / W x.val) *
      (Matrix.of fun i j : Fin n => p t (x.val i) (y j)).det
  rw [hHreal x, show H y = W y / C from hHreal ⟨y, hs y hy⟩,
    div_div_div_cancel_right₀ hC]
  exact mul_comm _ _

end MatrixBMDrift
