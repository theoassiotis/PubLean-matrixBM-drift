module
public import MatrixBougerol.MartingaleSublinear
public import MatrixBMDrift.WideBesqAlmostSureSpeedGrowth

/-! # Continuous-time subquadratic martingale growth

A cubic second-moment bound suffices for almost-sure subquadratic growth.
The proof uses the pinned countable maximal inequality and geometric horizons.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open MatrixBougerol.MartingaleSublinear
namespace MatrixBMDrift

/-- Deterministic interpolation of the quadratic geometric-horizon bounds. -/
theorem wideBesq_subquadratic_of_geometric_horizon_bounds (f : Time → ℝ)
    (h : ∀ᶠ n : ℕ in atTop, ∀ t ≤ (4 : Time)^n,
      ‖f t‖ ≤ ((4 : ℝ)^n)^2*(3/4 : ℝ)^n) :
    Tendsto (fun t : Time => f t/(t : ℝ)^2) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp h
  have hp : Tendsto (fun n : ℕ => (16 : ℝ)*(3/4 : ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ)≤3/4) (by norm_num : (3/4 : ℝ)<1)).const_mul 16
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp (hp.eventually (gt_mem_nhds hε))
  let N := max N₀ N₁
  refine ⟨(4 : Time)^N,?_⟩
  intro t ht
  have ht1 : (1 : Time)≤t := (one_le_pow₀ (by norm_num)).trans ht
  obtain ⟨n,hn,hnt⟩ := exists_nat_pow_near ht1 (by norm_num : (1 : Time)<4)
  have hNn : N≤n+1 := by
    by_contra hbad
    have hh : n+1≤N := (Nat.lt_of_not_ge hbad).le
    have hpow : (4 : Time)^(n+1)≤(4 : Time)^N := pow_le_pow_right₀ (by norm_num) hh
    exact (not_lt_of_ge (ht.trans' hpow)) hnt
  have hbound := hN₀ (n+1) ((le_max_left N₀ N₁).trans hNn) t hnt.le
  have hsmall := hN₁ (n+1) ((le_max_right N₀ N₁).trans hNn)
  have hnreal : (4 : ℝ)^n≤(t : ℝ) := by exact_mod_cast hn
  have htpos : (0 : ℝ)<t := by exact_mod_cast (zero_lt_one.trans_le ht1)
  have hratio : ‖f t/(t : ℝ)^2‖≤16*(3/4 : ℝ)^(n+1) := by
    rw [norm_div,Real.norm_of_nonneg (sq_nonneg _),div_le_iff₀ (sq_pos_of_pos htpos)]
    have hpow : ((4 : ℝ)^n)^2≤(t : ℝ)^2 := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ)≤4) n]
    have hh := mul_le_mul_of_nonneg_right hpow (show 0≤16*(3/4 : ℝ)^(n+1) by positivity)
    rw [show (4 : ℝ)^(n+1)=(4 : ℝ)^n*4 by rw [pow_succ]] at hbound
    nlinarith only [hbound,hh]
  simpa only [dist_zero_right] using hratio.trans_lt hsmall

/-- A continuous true real martingale with cubic second-moment growth is
almost surely subquadratic at all continuous times. -/
theorem wideBesq_martingale_subquadratic_of_cubic_second_moment
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration Time mΩ) (U : Time → Ω → ℝ) (hU : Martingale U ℱ P)
    (hc : ∀ᵐ w ∂P, Continuous (fun t => U t w)) (h2 : ∀ t, MemLp (U t) 2 P)
    (C : ℝ) (hC : 0≤C) (he : ∀ t, (∫ w, U t w^2 ∂P)≤C*(1+(t : ℝ))^3) :
    ∀ᵐ w ∂P, Tendsto (fun t : Time => U t w/(t : ℝ)^2) atTop (𝓝 0) := by
  let c := fun n : ℕ => (4 : Time)^n
  let 𝒢 : ℕ → Filtration Time mΩ := fun n =>
    { seq := fun t => ℱ (c n*t)
      mono' := fun s t hst => ℱ.mono (mul_le_mul_of_nonneg_left hst (by positivity))
      le' := fun t => ℱ.le (c n*t) }
  let M := fun n t w => ((c n : ℝ)⁻¹)^2*U (c n*t) w
  have hM n : Martingale (M n) (𝒢 n) P := by
    have hr : Martingale (fun t => U (c n*t)) (𝒢 n) P :=
      ⟨fun t => hU.stronglyAdapted _,fun s t hst => hU.condExp_ae_eq (mul_le_mul_of_nonneg_left hst (by positivity))⟩
    exact hr.smul _
  have hMc n : ∀ᵐ w ∂P, Continuous (fun t => M n t w) :=
    hc.mono fun w h => continuous_const.mul (h.comp (continuous_const.mul continuous_id))
  have hM2 n t : MemLp (M n t) 2 P := (h2 _).const_mul _
  have hMe n t (ht : t≤(1 : Time)) : (∫ w, M n t w^2 ∂P)≤(8*C)*(1/4 : ℝ)^n := by
    have ht' : (t : ℝ)≤1 := ht
    have hcp : (0 : ℝ)<c n := by dsimp [c]; positivity
    have hc1 : (1 : ℝ)≤c n := by dsimp [c]; norm_cast; exact one_le_pow₀ (by norm_num)
    have hb : 1+((c n*t : Time) : ℝ)≤2*(c n : ℝ) := by
      rw [NNReal.coe_mul]
      nlinarith
    calc
      _ = (((c n : ℝ)⁻¹)^2)^2*(∫ w, U (c n*t) w^2 ∂P) := by simp only [M,mul_pow,integral_const_mul]
      _ ≤ (((c n : ℝ)⁻¹)^2)^2*(C*(1+((c n*t : Time) : ℝ))^3) :=
        mul_le_mul_of_nonneg_left (he _) (sq_nonneg _)
      _ ≤ (((c n : ℝ)⁻¹)^2)^2*(C*(2*(c n : ℝ))^3) := by gcongr
      _ = (8*C)*(1/4 : ℝ)^n := by
        have hpow : (1/4 : ℝ)^n=(c n : ℝ)⁻¹ := by
          simp only [c,NNReal.coe_pow,NNReal.coe_ofNat,one_div,inv_pow]
        rw [hpow]
        field_simp
        ring
  have hm := ae_eventually_martingale_small_on_horizon_varying_filtration 𝒢 M hM hMc hM2 1 (8*C) (by positivity) hMe
  filter_upwards [hm] with w hw
  apply wideBesq_subquadratic_of_geometric_horizon_bounds
  filter_upwards [hw] with n hn t ht
  have hcn : c n≠0 := by dsimp [c]; positivity
  have hcp : (0 : ℝ)<c n := by exact_mod_cast (pos_of_ne_zero hcn)
  have hs : t/c n≤1 := (div_le_one (pos_of_ne_zero hcn)).mpr ht
  have hb := hn (t/c n) hs
  change ‖((c n : ℝ)⁻¹)^2*U (c n*(t/c n)) w‖≤_ at hb
  rw [mul_div_cancel₀ _ hcn,norm_mul,Real.norm_of_nonneg (sq_nonneg _)] at hb
  have hh := mul_le_mul_of_nonneg_left hb (sq_nonneg (c n : ℝ))
  have hcancel : (c n : ℝ)^2*(((c n : ℝ)⁻¹)^2*‖U t w‖)=‖U t w‖ := by field_simp
  rw [hcancel] at hh
  simpa only [c,NNReal.coe_pow,NNReal.coe_ofNat] using hh

end MatrixBMDrift
