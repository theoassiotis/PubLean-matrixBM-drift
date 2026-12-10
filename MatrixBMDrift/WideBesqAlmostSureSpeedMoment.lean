module
public import MatrixBMDrift.WideBesqAlmostSureSpeedTransform
public import MatrixBMDrift.WideBesqAlmostSureSpeedGrowth
public import Mathlib.Probability.Moments.MGFAnalytic
public import MatrixBMDrift.MarkovHistory

/-! # Exact first moment and quadratic mean growth of the wide BESQ kernel -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators
namespace MatrixBMDrift

/-- The exact first moment follows by differentiating the checked signed
exponential transform, rather than by postulating an unbounded test martingale. -/
theorem wideBesq_speed_first_moment {ν rate x : ℝ}
    (hν : 0≤ν) (hrate : 0≤rate) (hx : 0≤x) (t : Time) (ht : 0<t) :
    Integrable (fun y : ℝ => y) ((wideBesqMarkovSemigroup ν rate hν hrate).kernel t x) ∧
      (∫ y : ℝ, y ∂(wideBesqMarkovSemigroup ν rate hν hrate).kernel t x) =
        x + wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν rate) x*(t : ℝ) +
          2*rate*(t : ℝ)^2 := by
  let μ := (wideBesqMarkovSemigroup ν rate hν hrate).kernel t x
  let X := fun y : ℝ => y/(t : ℝ)
  have htpos : (0 : ℝ)<t := ht
  have hzero : (0 : ℝ)∈interior (integrableExpSet X μ) := by
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (Iio_mem_nhds (by norm_num : (0 : ℝ)<1/2))
    intro θ hθ
    change θ<(1 : ℝ)/2 at hθ
    exact (wideBesq_scaled_exponential_moment hν hrate hx (by linarith : 0<1-2*θ) t ht).1
  have hIntX : Integrable X μ := integrable_of_mem_interior_integrableExpSet hzero
  have hInt : Integrable (fun y : ℝ => y) μ := by
    convert hIntX.mul_const (t : ℝ) using 1
    ext y
    dsimp [X]
    field_simp [htpos.ne']
  have hA : HasDerivAt (fun θ : ℝ => 1-2*θ) (-2) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).const_mul 2) using 1 <;> (try ext θ) <;> norm_num
  have hp : HasDerivAt (fun θ : ℝ => (1-2*θ)^(-ν-1)) (2*(ν+1)) 0 := by
    convert hA.rpow_const (p := -ν-1) (Or.inl (by norm_num)) using 1 <;> norm_num <;> ring
  have hn : HasDerivAt (fun θ : ℝ => x*θ/(t : ℝ)+2*rate*θ*(t : ℝ))
      (x/(t : ℝ)+2*rate*(t : ℝ)) 0 := by
    convert (((hasDerivAt_id 0).const_mul x).div_const (t : ℝ)).add
      (((hasDerivAt_id 0).const_mul (2*rate)).mul_const (t : ℝ)) using 1 <;> (try ext θ) <;> simp <;> ring
  have he : HasDerivAt (fun θ : ℝ => Real.exp ((x*θ/(t : ℝ)+2*rate*θ*(t : ℝ))/(1-2*θ)))
      (x/(t : ℝ)+2*rate*(t : ℝ)) 0 := by
    convert (hn.div hA (by norm_num)).exp using 1 <;> simp
  have ha : HasDerivAt (fun θ : ℝ => x/(1-2*θ)^2) (4*x) 0 := by
    convert (hasDerivAt_const (0 : ℝ) x).div (hA.pow 2) (by norm_num) using 1 <;> norm_num <;> ring
  have hb : HasDerivAt (fun θ : ℝ => besselPhi ν rate (x/(1-2*θ)^2)/besselPhi ν rate x)
      ((rate*besselPhi (ν+1) rate x)*(4*x)/besselPhi ν rate x) 0 := by
    have hφ : HasDerivAt (besselPhi ν rate) (rate*besselPhi (ν+1) rate x) (x/(1-2*(0 : ℝ))^2) := by
      simpa using hasDerivAt_besselPhi hν rate x
    convert (hφ.comp 0 ha).div_const (besselPhi ν rate x) using 1 <;> simp
  have hF := (hp.mul he).mul hb
  have hEq : mgf X μ =ᶠ[𝓝 (0 : ℝ)]
      (fun θ => (1-2*θ)^(-ν-1)*Real.exp ((x*θ/(t : ℝ)+2*rate*θ*(t : ℝ))/(1-2*θ))*
        (besselPhi ν rate (x/(1-2*θ)^2)/besselPhi ν rate x)) := by
    filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ)<1/2)] with θ hθ
    change θ<(1 : ℝ)/2 at hθ
    exact (wideBesq_scaled_exponential_moment hν hrate hx (by linarith : 0<1-2*θ) t ht).2
  have hderiv := (hF.congr_of_eventuallyEq hEq).deriv
  rw [deriv_mgf_zero hzero] at hderiv
  have hbpos := (besselPhi_pos hν hrate hx).ne'
  norm_num [Pi.mul_apply,hbpos] at hderiv
  refine ⟨hInt,?_⟩
  have hscale : (∫ y : ℝ, y ∂μ) = (∫ y : ℝ, X y ∂μ)*(t : ℝ) := by
    rw [← integral_mul_const]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun y => by dsimp [X]; field_simp [htpos.ne'])
  rw [hscale,hderiv]
  unfold wideDrift
  rw [deriv_besselPhi hν]
  field_simp [htpos.ne',hbpos]
  ring

/-- Quadratic mean growth, with a constant depending only on the fixed start
and parameters. -/
theorem wideBesq_speed_first_moment_le {ν rate x : ℝ}
    (hν : 0≤ν) (hrate : 0≤rate) (hx : 0≤x) (t : Time) (ht : 1≤t) :
    (∫ y : ℝ, y ∂(wideBesqMarkovSemigroup ν rate hν hrate).kernel t x) ≤
      (x+2*(ν+1)+2*Real.sqrt (2*rate*x)+2*rate)*(t : ℝ)^2 := by
  rw [(wideBesq_speed_first_moment hν hrate hx t (lt_of_lt_of_le zero_lt_one ht)).2]
  have ht1 : (1 : ℝ)≤t := ht
  have hd := wideBesq_speed_drift_le_sqrt hν hrate hx
  have hb : 0≤2*(ν+1)+2*Real.sqrt (2*rate*x) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hd (show (0 : ℝ)≤t by positivity)
  have ht2 : (t : ℝ)≤(t : ℝ)^2 := by nlinarith
  nlinarith [mul_nonneg hx (show 0≤(t : ℝ)^2-1 by nlinarith),mul_le_mul_of_nonneg_left ht2 hb]

/-- A uniform polynomial first-moment envelope, also at time zero. -/
theorem wideBesq_speed_first_moment_envelope {ν rate x : ℝ}
    (hν : 0≤ν) (hrate : 0≤rate) (hx : 0≤x) :
    ∃ C : ℝ, 0≤C ∧ ∀ t : Time,
      Integrable (fun y : ℝ => y) ((wideBesqMarkovSemigroup ν rate hν hrate).kernel t x) ∧
      (∫ y : ℝ, y ∂(wideBesqMarkovSemigroup ν rate hν hrate).kernel t x)≤C*(1+(t : ℝ))^2 := by
  let D := 2*(ν+1)+2*Real.sqrt (2*rate*x)
  have hD : 0≤D := by dsimp [D]; positivity
  refine ⟨x+D+2*rate,by positivity,fun t => ?_⟩
  by_cases ht : t=0
  · subst t
    rw [(wideBesqMarkovSemigroup ν rate hν hrate).zero]
    change Integrable (fun y : ℝ => y) (Measure.dirac x) ∧
      (∫ y : ℝ, y ∂Measure.dirac x)≤(x+D+2*rate)*(1+(0 : ℝ))^2
    constructor
    · exact integrable_dirac enorm_lt_top
    · simp only [integral_dirac,add_zero,one_pow,mul_one]
      linarith
  · have ht0 : 0<t := pos_of_ne_zero ht
    obtain ⟨hi,he⟩ := wideBesq_speed_first_moment hν hrate hx t ht0
    refine ⟨hi,?_⟩
    rw [he]
    have hb : wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν rate) x≤D :=
      wideBesq_speed_drift_le_sqrt hν hrate hx
    have htpos : (0 : ℝ)≤t := NNReal.coe_nonneg t
    have hbt := mul_le_mul_of_nonneg_right hb htpos
    have hs1 : 1≤(1+(t : ℝ))^2 := by nlinarith
    have hs2 : (t : ℝ)≤(1+(t : ℝ))^2 := by nlinarith
    have hs3 : (t : ℝ)^2≤(1+(t : ℝ))^2 := by nlinarith
    have hh1 := mul_le_mul_of_nonneg_left hs1 hx
    have hh2 := mul_le_mul_of_nonneg_left hs2 hD
    have hh3 := mul_le_mul_of_nonneg_left hs3 (show 0≤2*rate by positivity)
    nlinarith

/-- The same envelope for every actual process with the specified Markov
kernel and deterministic initial state. -/
theorem HasMarkovLaw.wideBesq_speed_first_moment_envelope
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν rate x : ℝ} (hν : 0≤ν) (hrate : 0≤rate) (hx : 0≤x)
    {X : Time → Ω → ℝ}
    (hX : HasMarkovLaw P X (wideBesqMarkovSemigroup ν rate hν hrate))
    (hstart : ∀ᵐ w ∂P, X 0 w=x) :
    ∃ C : ℝ, 0≤C ∧ ∀ t : Time, Integrable (X t) P ∧
      (∫ w, X t w ∂P)≤C*(1+(t : ℝ))^2 := by
  obtain ⟨C,hC,hbound⟩ := MatrixBMDrift.wideBesq_speed_first_moment_envelope hν hrate hx
  refine ⟨C,hC,fun t => ?_⟩
  have hmap := hX.map_eq_kernel hstart t
  have hi : Integrable (fun y : ℝ => y) (P.map (X t)) := hmap.symm ▸ (hbound t).1
  have hiX : Integrable (X t) P := by
    simpa only [Function.comp_def] using hi.comp_aemeasurable (hX.2.1 t).aemeasurable
  refine ⟨hiX,?_⟩
  have hm : (∫ w, X t w ∂P)=(∫ y : ℝ, y ∂(wideBesqMarkovSemigroup ν rate hν hrate).kernel t x) := by
    rw [← hmap]
    exact (integral_map (hX.2.1 t).aemeasurable
      (show AEStronglyMeasurable (fun y : ℝ => y) (P.map (X t)) from aestronglyMeasurable_id)).symm
  rw [hm]
  exact (hbound t).2

end MatrixBMDrift
