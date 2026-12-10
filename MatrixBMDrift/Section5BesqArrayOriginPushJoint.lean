module
public import MatrixBMDrift.Section5BesqArrayOriginPushFubini

/-! Joint measurability of maximum-coordinate box majorants. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory InterlacingDiffusions
open InterlacingDiffusions.Stochastic LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology
namespace MatrixBMDrift

/-- The numerical box radius and both actual pair coordinates vary jointly.
This is the measurable integrand needed when R is twice the top maximum. -/
lemma measurable_besqGibbsPairBoxWeight_joint {ν : ℝ} (hν : 0 ≤ ν) (r s : ℝ) :
    Measurable (fun q : ℝ × (ℝ × ℝ) => besqGibbsPairBoxWeight ν r s q.1 q.2) := by
  let S : Set (ℝ × (ℝ × ℝ)) := {q | 0<q.2.1 ∧ q.2.1<q.2.2 ∧ q.2.2<q.1}
  have hS : MeasurableSet S := by dsimp [S]; measurability
  let f (p : ℝ × ℝ) := besselPhi ν s p.1*besselPhi ν r p.1*
    ((1/2:ℝ)*Real.exp (Real.log p.1*ν)) *
    (besselPhi ν s p.2)⁻¹^2 * Real.exp (Real.log p.2*(-ν-1))
  have hψ (t : ℝ) : Measurable (besselPhi ν t) := (contDiff_besselPhi hν t).continuous.measurable
  have he1 : Measurable (fun p : ℝ × ℝ => Real.exp (Real.log p.1*ν)) :=
    ((Real.measurable_log.comp measurable_fst).mul_const ν).exp
  have he2 : Measurable (fun p : ℝ × ℝ => Real.exp (Real.log p.2*(-ν-1))) :=
    ((Real.measurable_log.comp measurable_snd).mul_const (-ν-1)).exp
  have hfm : Measurable f :=
    (((((hψ s).comp measurable_fst).mul ((hψ r).comp measurable_fst)).mul
      (measurable_const.mul he1)).mul (((hψ s).comp measurable_snd).inv.pow_const 2)).mul he2
  have hm := (hfm.comp measurable_snd).ennreal_ofReal.indicator hS
  convert hm using 1
  funext q
  change (if q ∈ S then ENNReal.ofReal (besqGibbsScalarPairWeight ν r s q.2.1 q.2.2) else 0) =
    S.indicator (fun q => ENNReal.ofReal (f q.2)) q
  by_cases hq : q ∈ S
  · rw [ite_eq_left hq,indicator_of_mem hq]
    have hx : 0<q.2.1 := hq.1
    have hy : 0<q.2.2 := hx.trans hq.2.1
    dsimp [f,besqGibbsScalarPairWeight]
    rw [speedDensity_bessel hx,scaleDensity_bessel hy,Real.rpow_def_of_pos hx,Real.rpow_def_of_pos hy]
  · rw [ite_eq_right hq,indicator_of_notMem hq]

end MatrixBMDrift
