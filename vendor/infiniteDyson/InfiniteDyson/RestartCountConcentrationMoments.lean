module

public import InfiniteDyson.RestartCountConcentrationInterpolation
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Layer cake, recentering and Chebyshev steps of Assiotis–Li,
arXiv:2609.26386v1, Lemma 6.11, (6.9)–(6.10), and Lemma 6.14.
All probability estimates in this module are consequences of their explicit
scalar-tail or moment premises. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section

def restartStretchedMomentConstant (p : ℕ) (C c q : ℝ) : ℝ :=
  ∫ r in Ioi (0:ℝ), (C*(p:ℝ)) * (r^(p-1) * Real.exp (-c*r^q))

theorem restartStretchedMoment_integrable (p : ℕ) {C c q : ℝ}
    (hc : 0 < c) (hq : 0 < q) :
    IntegrableOn (fun r : ℝ => (C*(p:ℝ)) * (r^(p-1) * Real.exp (-c*r^q))) (Ioi 0) := by
  simpa only [Real.rpow_natCast, IntegrableOn] using!
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (p-1 : ℕ))
      (by exact lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (Nat.cast_nonneg _)) hq hc).const_mul (C*(p:ℝ))

theorem restartStretchedMomentConstant_nonneg (p : ℕ) {C c q : ℝ} (hC : 0 ≤ C) :
    0 ≤ restartStretchedMomentConstant p C c q := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _))
    (mul_nonneg (pow_nonneg hr.le _) (Real.exp_pos _).le)

/-- The precise layer-cake identity for positive integer moments. -/
theorem lintegral_abs_pow_eq_tail_integral
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {f : Ω → ℝ}
    (hf : AEMeasurable f μ) {p : ℕ} (hp : 1 ≤ p) :
    (∫⁻ ω, ENNReal.ofReal (|f ω|^p) ∂μ) =
      ∫⁻ r in Ioi (0:ℝ), μ {ω | r ≤ |f ω|} * ENNReal.ofReal ((p:ℝ)*r^(p-1)) := by
  have hprim (z : ℝ) : (∫ r in (0:ℝ)..z, (p:ℝ)*r^(p-1)) = z^p := by
    rw [intervalIntegral.integral_const_mul, integral_pow,
      Nat.sub_add_cancel hp]
    have hpc : ((p-1 : ℕ) : ℝ)+1 = (p:ℝ) := by exact_mod_cast Nat.sub_add_cancel hp
    simp only [zero_pow (by omega : p ≠ 0), sub_zero]
    rw [hpc]
    field_simp [show (p:ℝ) ≠ 0 by exact_mod_cast (by omega : p ≠ 0)]
  have hh := lintegral_comp_eq_lintegral_meas_le_mul (f := fun ω => |f ω|)
    (g := fun r : ℝ => (p:ℝ)*r^(p-1)) μ (Eventually.of_forall (fun _ => abs_nonneg _))
    (continuous_abs.measurable.comp_aemeasurable hf) (fun r _ => (continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _)
    ((ae_restrict_mem measurableSet_Ioi).mono (fun r hr => mul_nonneg (Nat.cast_nonneg p) (pow_nonneg hr.le _)))
  simpa only [hprim] using hh

/-- Integrating the source stretched exponential tail (6.9) yields every
integer moment with a dimension-independent finite constant. -/
theorem lintegral_abs_pow_le_of_stretched_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {f : Ω → ℝ}
    (hf : AEMeasurable f μ) {p : ℕ} (hp : 1 ≤ p) {C c q : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hq : 0 < q)
    (htail : ∀ r : ℝ, 0 ≤ r → μ {ω | r ≤ |f ω|} ≤ ENNReal.ofReal (C*Real.exp (-c*r^q))) :
    (∫⁻ ω, ENNReal.ofReal (|f ω|^p) ∂μ) ≤
      ENNReal.ofReal (restartStretchedMomentConstant p C c q) := by
  rw [lintegral_abs_pow_eq_tail_integral μ hf hp]
  calc
    _ ≤ ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal ((C*(p:ℝ))*(r^(p-1)*Real.exp (-c*r^q))) := by
      apply setLIntegral_mono' measurableSet_Ioi
      intro r hr
      calc
        _ ≤ ENNReal.ofReal (C*Real.exp (-c*r^q)) * ENNReal.ofReal ((p:ℝ)*r^(p-1)) :=
          mul_le_mul' (htail r hr.le) le_rfl
        _ = _ := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hC (Real.exp_pos _).le)]
          congr 1
          ring
    _ = _ := by
      unfold restartStretchedMomentConstant
      rw [ofReal_integral_eq_lintegral_ofReal
        (restartStretchedMoment_integrable p hc hq)
        ((ae_restrict_mem measurableSet_Ioi).mono (fun r hr =>
          mul_nonneg (mul_nonneg hC (Nat.cast_nonneg p))
            (mul_nonneg (pow_nonneg hr.le _) (Real.exp_pos _).le)))]

/-- Jensen controls the deterministic shift introduced by centering at the
actual expectation, rather than at the deterministic mean-count J_N. -/
theorem abs_integral_pow_le_integral_abs_pow
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) {p : ℕ} (hp : 1 ≤ p)
    (hpow : Integrable (fun ω => |f ω|^p) μ) :
    |∫ ω, f ω ∂μ|^p ≤ ∫ ω, |f ω|^p ∂μ := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hj := (convexOn_rpow hp').map_integral_le
    (Real.continuous_rpow_const (Nat.cast_nonneg p)).continuousOn
    isClosed_Ici (Eventually.of_forall (fun ω => abs_nonneg (f ω))) hf.abs
    (by simpa only [Function.comp_def, Real.rpow_natCast] using hpow)
  have hh : |∫ ω, f ω ∂μ| ≤ ∫ ω, |f ω| ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
  exact (pow_le_pow_left₀ (abs_nonneg _) hh p).trans (by simpa only [Real.rpow_natCast] using hj)

/-- The source factor 2 in L^p, expressed at the moment level. -/
theorem integral_centered_abs_pow_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) {p : ℕ} (hp : 1 ≤ p)
    (hpow : Integrable (fun ω => |f ω|^p) μ) :
    Integrable (fun ω => |f ω-∫ x, f x ∂μ|^p) μ ∧
      (∫ ω, |f ω-∫ x, f x ∂μ|^p ∂μ) ≤ (2:ℝ)^p * ∫ ω, |f ω|^p ∂μ := by
  let a := ∫ ω, f ω ∂μ
  have hpw (ω : Ω) : |f ω-a|^p ≤ (2:ℝ)^(p-1)*(|f ω|^p+|a|^p) :=
    (pow_le_pow_left₀ (abs_nonneg _) (abs_sub (f ω) a) p).trans (add_pow_le (abs_nonneg _) (abs_nonneg _) p)
  have hi : Integrable (fun ω => |f ω-a|^p) μ := by
    apply ((hpow.add (integrable_const _)).const_mul ((2:ℝ)^(p-1))).mono'
    · simpa only [Real.norm_eq_abs, Pi.pow_apply, Pi.sub_apply] using! ((hf.sub (integrable_const a)).norm.aestronglyMeasurable.pow p)
    · exact Eventually.of_forall (fun ω => by
        change ‖|f ω-a|^p‖ ≤ (2:ℝ)^(p-1)*(|f ω|^p+|a|^p)
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg (f ω-a)) p)]
        exact hpw ω)
  refine ⟨hi, ?_⟩
  have hb := integral_mono hi ((hpow.add (integrable_const _)).const_mul ((2:ℝ)^(p-1))) hpw
  simp only [Pi.add_apply] at hb
  rw [integral_const_mul, integral_add hpow (integrable_const _), integral_const,
    probReal_univ, one_smul] at hb
  have ha := abs_integral_pow_le_integral_abs_pow hf hp hpow
  have h2 : (2:ℝ)^p = 2*(2:ℝ)^(p-1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp]
    rw [pow_succ, mul_comm]
  change (∫ ω, |f ω-a|^p ∂μ) ≤ _
  dsimp only [a] at hpw hi ⊢
  rw [h2]
  nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (p-1)]

end
end InfiniteDyson
