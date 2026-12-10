module

public import MatrixBMDrift.Section5BesqEntranceMassGamma
import Mathlib.Data.Nat.Choose.Sum

/-! Equation (47) and its integrable zero-entrance jets. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- The source's equation (47), with the literal BESQ variance convention. -/
theorem section5_hasDerivAt_besqDensity_start {ν : ℝ} (hν : 0 ≤ ν)
    (t : Time) (ht : 0 < t) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun z => besqDensity ν t z y)
      ((2*(t:ℝ))⁻¹ * (besqDensity (ν+1) t x y - besqDensity ν t x y)) x := by
  have htR : 0 < (t:ℝ) := ht
  have he : HasDerivAt (fun z : ℝ => Real.exp (-(z+y)/(2*(t:ℝ))))
      (Real.exp (-(x+y)/(2*(t:ℝ))) * (-(2*(t:ℝ))⁻¹)) x := by
    convert (((hasDerivAt_id x).add_const y).neg.div_const (2*(t:ℝ))).exp using 1 <;>
      simp only [id_eq, Pi.neg_apply] <;> ring_nf
  have hb : HasDerivAt (fun z : ℝ => besselSeries ν (z*y/(t:ℝ)^2))
      (besselSeries (ν+1) (x*y/(t:ℝ)^2)/2 * (y/(t:ℝ)^2)) x := by
    convert (hasDerivAt_besselSeries hν (x*y/(t:ℝ)^2)).comp x
      (((hasDerivAt_id x).mul_const y).div_const ((t:ℝ)^2)) using 1
    · funext z
      dsimp
    · ring
  convert ((he.const_mul ((2*(t:ℝ))⁻¹*(y/(t:ℝ))^ν)).mul hb) using 1
  · rfl
  · unfold besqDensity
    rw [Real.rpow_add (by positivity : 0 < y/(t:ℝ)), Real.rpow_one]
    field_simp
    ring

theorem section5_iteratedDeriv_besqDensity_start_succ {ν : ℝ} (hν : 0 ≤ ν)
    (t : Time) (ht : 0 < t) (j : ℕ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    iteratedDeriv (j+1) (fun z => besqDensity ν t z y) x =
      (2*(t:ℝ))⁻¹ *
        (iteratedDeriv j (fun z => besqDensity (ν+1) t z y) x -
          iteratedDeriv j (fun z => besqDensity ν t z y) x) := by
  have hd : deriv (fun z => besqDensity ν t z y) =
      fun z => (2*(t:ℝ))⁻¹ * (besqDensity (ν+1) t z y - besqDensity ν t z y) := by
    funext z
    exact (section5_hasDerivAt_besqDensity_start hν t ht z hy).deriv
  rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_sub
      ((contDiff_besqDensity_start (by linarith : 0 ≤ ν+1) t y).contDiffAt.of_le (by exact_mod_cast le_top))
      ((contDiff_besqDensity_start hν t y).contDiffAt.of_le (by exact_mod_cast le_top))]

/-- Every literal start jet of the BESQ kernel, multiplied by its increasing
Bessel eigenfunction, is integrable. The formula also covers integer-shifted
BESQ index, the form needed in the induction from equation (47). -/
theorem section5_besq_zero_jet_pair {ν rate : ℝ}
    (hν : 0 ≤ ν) (hRate : 0 ≤ rate) (t : Time) (ht : 0 < t)
    (j N : ℕ) :
    IntegrableOn (fun y => iteratedDeriv j (fun x => besqDensity (ν+N) t x y) 0 *
      besselPhi ν rate y) (Ioi (0:ℝ)) ∧
    (∫ y in Ioi (0:ℝ), iteratedDeriv j (fun x => besqDensity (ν+N) t x y) 0 *
      besselPhi ν rate y) = rate^j *
        section5GammaBesselMoment (ν+j) rate ((2*(t:ℝ))⁻¹) N := by
  let r : ℝ := (2*(t:ℝ))⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  induction j generalizing N with
  | zero =>
    have he : (fun y => iteratedDeriv 0 (fun x => besqDensity (ν+N) t x y) 0 *
        besselPhi ν rate y) =ᵐ[volume.restrict (Ioi (0:ℝ))]
        (fun y => gammaPDFReal ((N:ℝ)+ν+1) r y * besselPhi ν rate y) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      simp only [iteratedDeriv_zero]
      rw [besqDensity_zero_eq_gammaPDFReal (ν+N) t ht hy]
      congr 2
      ring
    constructor
    · exact (section5_integrable_gammaBesselMoment hν hRate hr N).congr he.symm
    · rw [integral_congr_ae he,section5_integral_gammaBesselMoment hν hRate hr N]
      simp [r]
  | succ j ih =>
    have hindex : (ν+(N:ℝ))+1 = ν+((N+1:ℕ):ℝ) := by push_cast; ring
    have he : (fun y => iteratedDeriv (j+1) (fun x => besqDensity (ν+N) t x y) 0 *
        besselPhi ν rate y) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun y => r * (iteratedDeriv j (fun x => besqDensity (ν+(N+1:ℕ)) t x y) 0 *
        besselPhi ν rate y - iteratedDeriv j (fun x => besqDensity (ν+N) t x y) 0 *
          besselPhi ν rate y)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [section5_iteratedDeriv_besqDensity_start_succ (by positivity : 0 ≤ ν+(N:ℝ)) t ht j 0 hy,hindex]
      dsimp [r]
      ring
    have hi := ((ih (N+1)).1.sub (ih N).1).const_mul r
    constructor
    · exact hi.congr he.symm
    · rw [integral_congr_ae he,integral_const_mul,
        integral_sub (ih (N+1)).1 (ih N).1,(ih (N+1)).2,(ih N).2]
      rw [← mul_sub,show r * (rate^j * (section5GammaBesselMoment (ν+(j:ℝ)) rate r (N+1) -
          section5GammaBesselMoment (ν+(j:ℝ)) rate r N)) =
          rate^j * (r * (section5GammaBesselMoment (ν+(j:ℝ)) rate r (N+1) -
            section5GammaBesselMoment (ν+(j:ℝ)) rate r N)) by ring,
        section5_gammaBesselMoment_succ hr N]
      push_cast
      rw [show ν+(j:ℝ)+1=ν+((j:ℝ)+1) by ring,pow_succ]
      ring

/-- The exact scalar jet/eigenfunction pairing used by ordered Andréief
in Lemma 5.9, with no interchange of a derivative and an improper integral. -/
theorem section5_integral_besq_zero_jet_besselPhi {ν rate : ℝ}
    (hν : 0 ≤ ν) (hRate : 0 ≤ rate) (t : Time) (ht : 0 < t) (j : ℕ) :
    (∫ y in Ioi (0:ℝ), iteratedDeriv j (fun x => besqDensity ν t x y) 0 *
      besselPhi ν rate y) = Real.exp (rate*(t:ℝ)) *
        iteratedDeriv j (besselPhi ν rate) 0 := by
  have h := (section5_besq_zero_jet_pair hν hRate t ht j 0).2
  simp only [Nat.cast_zero,add_zero] at h
  rw [h,iteratedDeriv_besselPhi hν]
  unfold section5GammaBesselMoment
  simp only [zero_add,Finset.range_one,Finset.sum_singleton,Nat.choose_self,Nat.cast_one,pow_zero,
    mul_one,one_div]
  rw [besselPhi_zero_start]
  have htR : (t:ℝ) ≠ 0 := ne_of_gt ht
  rw [show rate/(2*(2*(t:ℝ))⁻¹)=rate*(t:ℝ) by field_simp]
  ring_nf

end MatrixBMDrift
