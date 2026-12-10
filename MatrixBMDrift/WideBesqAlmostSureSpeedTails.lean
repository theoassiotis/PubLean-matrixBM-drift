module
public import MatrixBMDrift.WideBesqAlmostSureSpeedTransform

/-! # Exponential one-time quadratic-speed tails from the exact wide BESQ kernel -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators
namespace MatrixBMDrift

def wideBesqSpeedTiltConstant (ν rate x θ : ℝ) : ℝ :=
  (1-2*θ)^(-ν-1)*Real.exp (|x*θ|/(1-2*θ))*
    (besselPhi ν rate (x/(1-2*θ)^2)/besselPhi ν rate x)

theorem wideBesqSpeedTiltConstant_pos {ν rate x θ : ℝ}
    (hν : 0≤ν) (hrate : 0≤rate) (hx : 0≤x) (hθ : 0<1-2*θ) :
    0<wideBesqSpeedTiltConstant ν rate x θ := by
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hθ _) (Real.exp_pos _))
    (div_pos (besselPhi_pos hν hrate (div_nonneg hx (sq_nonneg _))) (besselPhi_pos hν hrate hx))

theorem wideBesq_scaled_exponential_moment_le {ν rate x θ : ℝ}
    (hν : 0≤ν) (hrate : 0≤rate) (hx : 0≤x) (hθ : 0<1-2*θ)
    (t : Time) (ht : 1≤t) :
    (∫ y, Real.exp (θ*(y/(t : ℝ))) ∂(wideBesqMarkovSemigroup ν rate hν hrate).kernel t x) ≤
      wideBesqSpeedTiltConstant ν rate x θ * Real.exp ((2*rate*θ/(1-2*θ))*(t : ℝ)) := by
  have ht0 : 0<t := lt_of_lt_of_le zero_lt_one ht
  have ht1 : (1 : ℝ)≤t := ht
  have htpos : (0 : ℝ)<t := ht0
  rw [(wideBesq_scaled_exponential_moment hν hrate hx hθ t ht0).2]
  have hxθ : x*θ/(t : ℝ) ≤ |x*θ| := by
    apply (div_le_iff₀ htpos).mpr
    exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) ht1)
  have he : (x*θ/(t : ℝ)+2*rate*θ*(t : ℝ))/(1-2*θ) =
      (x*θ/(t : ℝ))/(1-2*θ)+(2*rate*θ/(1-2*θ))*(t : ℝ) := by ring
  have hE := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hxθ hθ.le)
  have hpref : 0≤(1-2*θ)^(-ν-1)*(besselPhi ν rate (x/(1-2*θ)^2)/besselPhi ν rate x) :=
    mul_nonneg (Real.rpow_nonneg hθ.le _) (div_nonneg (besselPhi_pos hν hrate (div_nonneg hx (sq_nonneg _))).le
      (besselPhi_pos hν hrate hx).le)
  calc
    _ = ((1-2*θ)^(-ν-1)*(besselPhi ν rate (x/(1-2*θ)^2)/besselPhi ν rate x))*
        Real.exp ((x*θ/(t : ℝ))/(1-2*θ))*Real.exp ((2*rate*θ/(1-2*θ))*(t : ℝ)) := by rw [he,Real.exp_add]; ring
    _ ≤ ((1-2*θ)^(-ν-1)*(besselPhi ν rate (x/(1-2*θ)^2)/besselPhi ν rate x))*
        Real.exp (|x*θ|/(1-2*θ))*Real.exp ((2*rate*θ/(1-2*θ))*(t : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hpref) (Real.exp_nonneg _)
    _ = _ := by unfold wideBesqSpeedTiltConstant; ring

theorem wideBesq_quadratic_upper_tail_of_tilt {ν rate x θ a : ℝ}
    (hν : 0≤ν) (hrate : 0≤rate) (hx : 0≤x) (hθ : 0<1-2*θ) (hθ0 : 0≤θ)
    (t : Time) (ht : 1≤t) :
    ((wideBesqMarkovSemigroup ν rate hν hrate).kernel t x).real {y | a*(t : ℝ)^2≤y} ≤
      wideBesqSpeedTiltConstant ν rate x θ * Real.exp (-(θ*a-2*rate*θ/(1-2*θ))*(t : ℝ)) := by
  let μ := (wideBesqMarkovSemigroup ν rate hν hrate).kernel t x
  let := (wideBesqMarkovSemigroup ν rate hν hrate).isMarkov t
  have ht0 : 0<t := lt_of_lt_of_le zero_lt_one ht
  have htpos : (0 : ℝ)<t := ht0
  have hevent : {y : ℝ | a*(t : ℝ)^2≤y} = {y : ℝ | a*(t : ℝ)≤y/(t : ℝ)} := by
    ext y
    simp only [mem_ofPred_eq,le_div_iff₀ htpos,pow_two,mul_assoc]
  rw [hevent]
  have hcheb := measure_ge_le_exp_mul_mgf (μ := μ) (X := fun y : ℝ => y/(t : ℝ)) (a*(t : ℝ)) hθ0
    (wideBesq_scaled_exponential_moment hν hrate hx hθ t ht0).1
  apply (hcheb.trans (mul_le_mul_of_nonneg_left
    (wideBesq_scaled_exponential_moment_le hν hrate hx hθ t ht) (Real.exp_nonneg _))).trans_eq
  rw [← mul_assoc,show Real.exp (-θ*(a*(t : ℝ)))*wideBesqSpeedTiltConstant ν rate x θ =
    wideBesqSpeedTiltConstant ν rate x θ*Real.exp (-θ*(a*(t : ℝ))) by ring,mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem wideBesq_quadratic_lower_tail_of_tilt {ν rate x θ a : ℝ}
    (hν : 0≤ν) (hrate : 0≤rate) (hx : 0≤x) (hθ : 0<1-2*θ) (hθ0 : θ≤0)
    (t : Time) (ht : 1≤t) :
    ((wideBesqMarkovSemigroup ν rate hν hrate).kernel t x).real {y | y≤a*(t : ℝ)^2} ≤
      wideBesqSpeedTiltConstant ν rate x θ * Real.exp (-(θ*a-2*rate*θ/(1-2*θ))*(t : ℝ)) := by
  let μ := (wideBesqMarkovSemigroup ν rate hν hrate).kernel t x
  let := (wideBesqMarkovSemigroup ν rate hν hrate).isMarkov t
  have ht0 : 0<t := lt_of_lt_of_le zero_lt_one ht
  have htpos : (0 : ℝ)<t := ht0
  have hevent : {y : ℝ | y≤a*(t : ℝ)^2} = {y : ℝ | y/(t : ℝ)≤a*(t : ℝ)} := by
    ext y
    simp only [mem_ofPred_eq,div_le_iff₀ htpos,pow_two,mul_assoc]
  rw [hevent]
  have hcheb := measure_le_le_exp_mul_mgf (μ := μ) (X := fun y : ℝ => y/(t : ℝ)) (a*(t : ℝ)) hθ0
    (wideBesq_scaled_exponential_moment hν hrate hx hθ t ht0).1
  apply (hcheb.trans (mul_le_mul_of_nonneg_left
    (wideBesq_scaled_exponential_moment_le hν hrate hx hθ t ht) (Real.exp_nonneg _))).trans_eq
  rw [← mul_assoc,show Real.exp (-θ*(a*(t : ℝ)))*wideBesqSpeedTiltConstant ν rate x θ =
    wideBesqSpeedTiltConstant ν rate x θ*Real.exp (-θ*(a*(t : ℝ))) by ring,mul_assoc,← Real.exp_add]
  congr 2
  ring

private theorem speed_tilt_scale {m a : ℝ} (_hm : 0≤m) (ha : 0<a) :
    1-2*((a-m)/(4*a)) = (a+m)/(2*a) := by field_simp [ha.ne']; ring

private theorem speed_tilt_rate {m a : ℝ} (hm : 0≤m) (ha : 0<a) :
    ((a-m)/(4*a))*a-m*((a-m)/(4*a))/(1-2*((a-m)/(4*a))) = (a-m)^2/(4*(a+m)) := by
  rw [speed_tilt_scale hm ha]
  field_simp [ha.ne',(add_pos_of_pos_of_nonneg ha hm).ne']
  ring

/-- Every upper quadratic speed strictly above 2 rate has a genuine exponential
one-time tail bound, including at zero rate. -/
theorem wideBesq_quadratic_upper_tail_exponential {ν rate x a : ℝ}
    (hν : 0≤ν) (hrate : 0≤rate) (hx : 0≤x) (ha : 2*rate<a) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∀ t : Time, 1≤t →
      ((wideBesqMarkovSemigroup ν rate hν hrate).kernel t x).real {y | a*(t : ℝ)^2≤y} ≤ C*Real.exp (-c*(t : ℝ)) := by
  have hm : 0≤2*rate := by positivity
  have ha0 : 0<a := hm.trans_lt ha
  let θ := (a-2*rate)/(4*a)
  have hθ0 : 0≤θ := (div_pos (sub_pos.mpr ha) (by positivity)).le
  have hθ : 0<1-2*θ := by rw [speed_tilt_scale hm ha0]; positivity
  refine ⟨wideBesqSpeedTiltConstant ν rate x θ,(a-2*rate)^2/(4*(a+2*rate)),
    wideBesqSpeedTiltConstant_pos hν hrate hx hθ,div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ha.ne')) (by positivity),?_⟩
  intro t ht
  have hh := wideBesq_quadratic_upper_tail_of_tilt hν hrate hx hθ hθ0 t ht (a := a)
  simpa only [θ,speed_tilt_rate hm ha0] using hh

/-- Every positive lower quadratic speed strictly below 2 rate has a genuine
exponential one-time tail bound. -/
theorem wideBesq_quadratic_lower_tail_exponential {ν rate x a : ℝ}
    (hν : 0≤ν) (hrate : 0≤rate) (hx : 0≤x) (ha0 : 0<a) (ha : a<2*rate) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∀ t : Time, 1≤t →
      ((wideBesqMarkovSemigroup ν rate hν hrate).kernel t x).real {y | y≤a*(t : ℝ)^2} ≤ C*Real.exp (-c*(t : ℝ)) := by
  have hm : 0≤2*rate := by positivity
  let θ := (a-2*rate)/(4*a)
  have hθ0 : θ≤0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha.le) (by positivity)
  have hθ : 0<1-2*θ := by rw [speed_tilt_scale hm ha0]; positivity
  refine ⟨wideBesqSpeedTiltConstant ν rate x θ,(a-2*rate)^2/(4*(a+2*rate)),
    wideBesqSpeedTiltConstant_pos hν hrate hx hθ,div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ha.ne)) (by positivity),?_⟩
  intro t ht
  have hh := wideBesq_quadratic_lower_tail_of_tilt hν hrate hx hθ hθ0 t ht (a := a)
  simpa only [θ,speed_tilt_rate hm ha0] using hh

end MatrixBMDrift
