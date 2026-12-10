module

public import InfiniteDyson.ContourCrossing
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-! The two-dimensional Gaussian crossing estimate used in
Assiotis–Li, arXiv:2609.26386v1, Proposition 7.12 (7.33) and Proposition 7.15.
The inverse radius is assigned Lean's value zero at its single crossing. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace InfiniteDyson

/-- Radial Gaussian divided by the literal Euclidean crossing radius. -/
def saddleGaussianMajorant (a σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-a * ‖crossingCoordinates σ p‖ ^ 2) * ‖crossingCoordinates σ p‖⁻¹

theorem saddleGaussianMajorant_nonneg (a σ : ℝ) (p : ℝ × ℝ) :
    0 ≤ saddleGaussianMajorant a σ p := by
  unfold saddleGaussianMajorant
  positivity

theorem measurable_saddleGaussianMajorant (a σ : ℝ) :
    Measurable (saddleGaussianMajorant a σ) := by
  unfold saddleGaussianMajorant
  exact (((crossingCoordinates σ).measurable.norm.pow_const 2).const_mul (-a)).exp.mul
    ((crossingCoordinates σ).measurable.norm.inv)

private theorem integrable_radialGaussian_norm_inv {a : ℝ} (ha : 0 < a) :
    Integrable (fun z : ℂ => Real.exp (-a * ‖z‖ ^ 2) * ‖z‖⁻¹) := by
  rw [integrable_fun_norm_addHaar volume (f := fun r : ℝ => Real.exp (-a * r ^ 2) * r⁻¹)]
  simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul]
  apply (integrable_exp_neg_mul_sq ha).integrableOn.congr_fun _ measurableSet_Ioi
  intro r hr
  dsimp only
  rw [mul_comm (Real.exp _) r⁻¹, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

/-- Actual absolute integrability on the entire crossing plane. -/
theorem integrable_saddleGaussianMajorant {a : ℝ} (ha : 0 < a) (σ : ℝ) :
    Integrable (saddleGaussianMajorant a σ) := by
  exact ((crossingCoordinates_measurePreserving σ).integrable_comp
    (by fun_prop : AEStronglyMeasurable
      (fun z : ℂ => Real.exp (-a * ‖z‖ ^ 2) * ‖z‖⁻¹) volume)).2
      (integrable_radialGaussian_norm_inv ha)

private theorem integral_radialGaussian_norm_inv (a : ℝ) :
    (∫ z : ℂ, Real.exp (-a * ‖z‖ ^ 2) * ‖z‖⁻¹) =
      Real.pi * Real.sqrt (Real.pi / a) := by
  rw [integral_fun_norm_addHaar volume (fun r : ℝ => Real.exp (-a * r ^ 2) * r⁻¹)]
  have hrad : (∫ r : ℝ in Ioi 0,
      r ^ (Module.finrank ℝ ℂ - 1) • (Real.exp (-a * r ^ 2) * r⁻¹)) =
      Real.sqrt (Real.pi / a) / 2 := by
    rw [← integral_gaussian_Ioi a]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul]
    rw [mul_comm (Real.exp _) r⁻¹, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  rw [hrad]
  simp [Complex.finrank_real_complex, measureReal_def, Complex.volume_ball, smul_eq_mul]
  ring

/-- Exact polar integral, independent of the moving saddle height. -/
theorem integral_saddleGaussianMajorant (a σ : ℝ) :
    (∫ p, saddleGaussianMajorant a σ p) = Real.pi * Real.sqrt (Real.pi / a) := by
  exact ((crossingCoordinates_measurePreserving σ).integral_comp
    (crossingCoordinates σ).measurableEmbedding
    (fun z : ℂ => Real.exp (-a * ‖z‖ ^ 2) * ‖z‖⁻¹)).trans
      (integral_radialGaussian_norm_inv a)

/-- The precise inverse-square-root scaling in the polar estimate. -/
theorem integral_saddleGaussianMajorant_mul {c : ℝ} (hc : 0 ≤ c) (n σ : ℝ) :
    (∫ p, saddleGaussianMajorant (c * n) σ p) =
      (Real.pi * Real.sqrt (Real.pi / c)) / Real.sqrt n := by
  rw [integral_saddleGaussianMajorant,
    show Real.pi / (c * n) = (Real.pi / c) / n by ring,
    Real.sqrt_div (div_nonneg Real.pi_pos.le hc)]
  ring

/-- The sum over the two possible nearest saddles. -/
def saddlePairMajorant (a w : ℝ) (p : ℝ × ℝ) : ℝ :=
  saddleGaussianMajorant a w p + saddleGaussianMajorant a (-w) p

theorem integrable_saddlePairMajorant {a : ℝ} (ha : 0 < a) (w : ℝ) :
    Integrable (saddlePairMajorant a w) :=
  (integrable_saddleGaussianMajorant ha w).add (integrable_saddleGaussianMajorant ha (-w))

theorem integral_saddlePairMajorant {a : ℝ} (ha : 0 < a) (w : ℝ) :
    (∫ p, saddlePairMajorant a w p) = 2 * Real.pi * Real.sqrt (Real.pi / a) := by
  change (∫ p, saddleGaussianMajorant a w p + saddleGaussianMajorant a (-w) p) = _
  rw [integral_add (integrable_saddleGaussianMajorant ha w)
    (integrable_saddleGaussianMajorant ha (-w)), integral_saddleGaussianMajorant,
    integral_saddleGaussianMajorant]
  ring

theorem norm_crossingCoordinates_sq (σ : ℝ) (p : ℝ × ℝ) :
    ‖crossingCoordinates σ p‖ ^ 2 = p.1 ^ 2 + (p.2 - σ) ^ 2 := by
  rw [Complex.sq_norm, crossingCoordinates_apply, Complex.normSq_apply]
  ring

/-- The literal denominator of the horizontal and imaginary contours. -/
theorem norm_imaginary_sub_horizontal (x r v : ℝ) :
    ‖Complex.I * (r : ℂ) - ((x : ℂ) + Complex.I * (v : ℂ))‖ =
      Real.sqrt (x ^ 2 + (r - v) ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  congr 1
  simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]
  ring

theorem crossingCoordinates_ne_zero {v : ℝ} {p : ℝ × ℝ} (hp : p ≠ (0, v)) :
    crossingCoordinates v p ≠ 0 := by
  intro he
  apply hp
  have hre := congrArg Complex.re he
  have him := congrArg Complex.im he
  simp only [crossingCoordinates_apply, Complex.zero_re, Complex.zero_im] at hre him
  exact Prod.ext hre (sub_eq_zero.mp him)

/-- The two crossing values form a null set, even for moving saddle heights. -/
theorem ae_away_saddle_crossings (w : ℝ) :
    ∀ᵐ p : ℝ × ℝ, p ≠ (0, w) ∧ p ≠ (0, -w) := by
  have h (v : ℝ) : ∀ᵐ p : ℝ × ℝ, p ≠ (0, v) := by
    rw [ae_iff]
    simp
  exact (h w).and (h (-w))

/-- The nearest-saddle comparison is valid away from the two null crossings.
This slightly coarser majorant treats both vertical half-lines at once. -/
theorem saddle_crossing_gaussian_le_pair {a w v : ℝ} (_ha : 0 ≤ a) (hw : 0 ≤ w)
    (hv : |v| = w) {p : ℝ × ℝ} (hp : p ≠ (0, w) ∧ p ≠ (0, -w)) :
    Real.exp (-a * (p.1 ^ 2 + (|p.2| - w) ^ 2)) *
      ‖crossingCoordinates v p‖⁻¹ ≤ saddlePairMajorant a w p := by
  have hv' : v = w ∨ v = -w := by
    simpa only [abs_of_nonneg hw] using (abs_eq_abs.mp (hv.trans (abs_of_nonneg hw).symm))
  have hcompare (s : ℝ) (hs : p.1 ^ 2 + (p.2 - s) ^ 2 ≤
      p.1 ^ 2 + (p.2 - v) ^ 2) (hpS : p ≠ (0, s)) :
      ‖crossingCoordinates v p‖⁻¹ ≤ ‖crossingCoordinates s p‖⁻¹ := by
    have hpos : 0 < ‖crossingCoordinates s p‖ := norm_pos_iff.mpr (crossingCoordinates_ne_zero hpS)
    have hle : ‖crossingCoordinates s p‖ ≤ ‖crossingCoordinates v p‖ := by
      nlinarith [norm_crossingCoordinates_sq s p, norm_crossingCoordinates_sq v p,
        norm_nonneg (crossingCoordinates v p)]
    exact (inv_le_inv₀ (hpos.trans_le hle) hpos).mpr hle
  by_cases hr : 0 ≤ p.2
  · have hd : (|p.2| - w) ^ 2 = (p.2 - w) ^ 2 := by rw [abs_of_nonneg hr]
    have hs : p.1 ^ 2 + (p.2 - w) ^ 2 ≤ p.1 ^ 2 + (p.2 - v) ^ 2 := by
      rcases hv' with rfl | rfl <;> nlinarith [mul_nonneg hr hw]
    calc
      _ ≤ saddleGaussianMajorant a w p := by
        unfold saddleGaussianMajorant
        rw [hd, norm_crossingCoordinates_sq]
        exact mul_le_mul_of_nonneg_left (hcompare w hs hp.1) (Real.exp_nonneg _)
      _ ≤ _ := le_add_of_nonneg_right (saddleGaussianMajorant_nonneg a (-w) p)
  · have hr' : p.2 < 0 := lt_of_not_ge hr
    have hd : (|p.2| - w) ^ 2 = (p.2 - (-w)) ^ 2 := by rw [abs_of_neg hr']; ring
    have hs : p.1 ^ 2 + (p.2 - (-w)) ^ 2 ≤ p.1 ^ 2 + (p.2 - v) ^ 2 := by
      rcases hv' with rfl | rfl <;> nlinarith [mul_nonpos_of_nonpos_of_nonneg hr'.le hw]
    calc
      _ ≤ saddleGaussianMajorant a (-w) p := by
        unfold saddleGaussianMajorant
        rw [hd, norm_crossingCoordinates_sq]
        exact mul_le_mul_of_nonneg_left (hcompare (-w) hs hp.2) (Real.exp_nonneg _)
      _ ≤ _ := le_add_of_nonneg_left (saddleGaussianMajorant_nonneg a w p)

/-- Domination by the crossing Gaussian proves both existence of the actual
Bochner integral and its quantitative inverse-square-root estimate. -/
theorem integrable_and_norm_integral_le_of_saddle_bound
    {f : ℝ × ℝ → ℂ} {c n C w v : ℝ}
    (hc : 0 < c) (hn : 0 < n) (hC : 0 ≤ C) (hw : 0 ≤ w) (hv : |v| = w)
    (hf : AEStronglyMeasurable f volume)
    (hbound : ∀ p, p ≠ (0, w) ∧ p ≠ (0, -w) →
      ‖f p‖ ≤ C * (Real.exp (-(c * n) * (p.1 ^ 2 + (|p.2| - w) ^ 2)) *
        ‖crossingCoordinates v p‖⁻¹)) :
    Integrable f ∧ ‖∫ p, f p‖ ≤
      (2 * C * Real.pi * Real.sqrt (Real.pi / c)) / Real.sqrt n := by
  have hcn : 0 < c * n := mul_pos hc hn
  have hg := (integrable_saddlePairMajorant hcn w).const_mul C
  have hb : ∀ᵐ p, ‖f p‖ ≤ C * saddlePairMajorant (c * n) w p := by
    filter_upwards [ae_away_saddle_crossings w] with p hp
    exact (hbound p hp).trans (mul_le_mul_of_nonneg_left
      (saddle_crossing_gaussian_le_pair hcn.le hw hv hp) hC)
  have hfi : Integrable f := hg.mono' hf hb
  refine ⟨hfi, ?_⟩
  calc
    _ ≤ ∫ p, ‖f p‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ p, C * saddlePairMajorant (c * n) w p := integral_mono_ae hfi.norm hg hb
    _ = _ := by
      rw [integral_const_mul, integral_saddlePairMajorant hcn,
        show Real.pi / (c * n) = (Real.pi / c) / n by ring,
        Real.sqrt_div (div_nonneg Real.pi_pos.le hc.le)]
      ring

/-- Fubini is justified by absolute joint integrability, including the
zero convention at the transverse intersection. -/
theorem norm_iterated_integral_le_of_saddle_bound
    {f : ℝ × ℝ → ℂ} {c n C w v : ℝ}
    (hc : 0 < c) (hn : 0 < n) (hC : 0 ≤ C) (hw : 0 ≤ w) (hv : |v| = w)
    (hf : AEStronglyMeasurable f volume)
    (hbound : ∀ p, p ≠ (0, w) ∧ p ≠ (0, -w) →
      ‖f p‖ ≤ C * (Real.exp (-(c * n) * (p.1 ^ 2 + (|p.2| - w) ^ 2)) *
        ‖crossingCoordinates v p‖⁻¹)) :
    ‖∫ x : ℝ, ∫ r : ℝ, f (x, r)‖ ≤
      (2 * C * Real.pi * Real.sqrt (Real.pi / c)) / Real.sqrt n := by
  obtain ⟨hi, hb⟩ := integrable_and_norm_integral_le_of_saddle_bound
    hc hn hC hw hv hf hbound
  rwa [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod _ hi] at hb

end InfiniteDyson
