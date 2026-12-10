module
public import MatrixBMDrift.WideBesqAlmostSureSpeedMartingale
public import MatrixBMDrift.WideBesqAlmostSureSpeedSequence

/-! # Continuous-time interpolation through a monotone drift primitive -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace MatrixBMDrift

/-- Integer quadratic speed determines continuous-time speed for a monotone
real function. No regularity between integer times is needed. -/
theorem wideBesq_monotone_quadratic_interpolation_real {f : ℝ → ℝ} {m : ℝ}
    (hf : Monotone f)
    (hn : Tendsto (fun n : ℕ => f n/(n : ℝ)^2) atTop (𝓝 m)) :
    Tendsto (fun t : ℝ => f t/t^2) atTop (𝓝 m) := by
  have hfloor : Tendsto (fun t : ℝ => f (⌊t⌋₊ : ℝ)/t^2) atTop (𝓝 m) := by
    have h := (hn.comp tendsto_nat_floor_atTop).mul (tendsto_nat_floor_div_atTop.pow 2)
    simp only [one_pow,mul_one] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hn0 : (⌊t⌋₊ : ℝ)≠0 := by exact_mod_cast (Nat.floor_pos.mpr ht).ne'
    dsimp only [Function.comp_def]
    field_simp [hn0]
  have hceil : Tendsto (fun t : ℝ => f (⌈t⌉₊ : ℝ)/t^2) atTop (𝓝 m) := by
    have h := (hn.comp tendsto_nat_ceil_atTop).mul (tendsto_nat_ceil_div_atTop.pow 2)
    simp only [one_pow,mul_one] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hn0 : (⌈t⌉₊ : ℝ)≠0 := by
      have hp : (0 : ℝ)<(⌈t⌉₊ : ℝ) := (zero_lt_one.trans_le ht).trans_le (Nat.le_ceil t)
      exact hp.ne'
    dsimp only [Function.comp_def]
    field_simp [hn0]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hfloor hceil
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact div_le_div_of_nonneg_right (hf (Nat.floor_le ht)) (sq_nonneg _)
  · exact Filter.Eventually.of_forall fun t => div_le_div_of_nonneg_right (hf (Nat.le_ceil t)) (sq_nonneg _)

/-- The same interpolation on the paper's nonnegative time type. -/
theorem wideBesq_monotone_quadratic_interpolation {f : Time → ℝ} {m : ℝ}
    (hf : Monotone f)
    (hn : Tendsto (fun n : ℕ => f (n : Time)/(n : ℝ)^2) atTop (𝓝 m)) :
    Tendsto (fun t : Time => f t/(t : ℝ)^2) atTop (𝓝 m) := by
  have hreal := wideBesq_monotone_quadratic_interpolation_real
    (f := fun t => f t.toNNReal) (hf.comp Real.toNNReal_monotone)
    (by simpa using hn)
  simpa only [Function.comp_def,id_eq,Real.toNNReal_coe] using hreal.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)

/-- A path with monotone drift after removing a subquadratic noise term
inherits its integer quadratic speed at every continuous time. -/
theorem wideBesq_quadratic_speed_of_monotone_remainder
    {X M : Time → ℝ} {m : ℝ} (hmono : Monotone (fun t => X t-M t))
    (hM : Tendsto (fun t : Time => M t/(t : ℝ)^2) atTop (𝓝 0))
    (hX : Tendsto (fun n : ℕ => X (n : Time)/(n : ℝ)^2) atTop (𝓝 m)) :
    Tendsto (fun t : Time => X t/(t : ℝ)^2) atTop (𝓝 m) := by
  have hMn := hM.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : Time)) atTop atTop)
  have hFn : Tendsto (fun n : ℕ => (X (n : Time)-M (n : Time))/(n : ℝ)^2) atTop (𝓝 m) := by
    simpa only [sub_div,NNReal.coe_natCast,sub_zero,Function.comp_def] using hX.sub hMn
  have hF := wideBesq_monotone_quadratic_interpolation hmono hFn
  have hsum := hF.add hM
  simp only [add_zero] at hsum
  convert hsum using 1
  funext t
  ring

/-- A true continuous martingale with cubic second-moment growth and an
almost-sure monotone remainder upgrades integer speed to full continuous time. -/
theorem wideBesq_ae_quadratic_speed_of_martingale_remainder
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration Time mΩ) (X M : Time → Ω → ℝ) (m : ℝ)
    (hM : Martingale M ℱ P) (hc : ∀ᵐ w ∂P, Continuous (fun t => M t w))
    (h2 : ∀ t, MemLp (M t) 2 P) (C : ℝ) (hC : 0≤C)
    (he : ∀ t, (∫ w, M t w^2 ∂P)≤C*(1+(t : ℝ))^3)
    (hmono : ∀ᵐ w ∂P, Monotone (fun t => X t w-M t w))
    (hX : ∀ᵐ w ∂P, Tendsto (fun n : ℕ => X (n : Time) w/(n : ℝ)^2) atTop (𝓝 m)) :
    ∀ᵐ w ∂P, Tendsto (fun t : Time => X t w/(t : ℝ)^2) atTop (𝓝 m) := by
  filter_upwards [wideBesq_martingale_subquadratic_of_cubic_second_moment ℱ M hM hc h2 C hC he,hmono,hX]
    with w hMw hmonow hXw
  exact wideBesq_quadratic_speed_of_monotone_remainder hmonow hMw hXw

end MatrixBMDrift
