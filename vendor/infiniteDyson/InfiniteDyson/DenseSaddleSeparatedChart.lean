module

public import InfiniteDyson.DenseSaddleChartOrigin

/-! Bounds for the separated charts of the actual finite contour,
and for the origin correction even on a crossing chart. -/

@[expose] public section

open Filter Set MeasureTheory

namespace InfiniteDyson

theorem denseVerticalChart_origin_correction_bound
    {a : ℕ → ℝ} {N : ℕ} (ha : ∀ j < N, a (j + 1) ≠ 0)
    {t x u v c d : ℝ} (ht : 0 < t) (hv : 0 < v) (hc : 0 < c) (hd : 0 ≤ d)
    (hcritical : t * denseSaddleResolvent a N 2 u v = 1)
    (hcount : c * v ^ 2 ≤ (densePairRoots a N (Icc (u - v) (u + v))).toReal)
    {A : Set ℝ} (hA : MeasurableSet A) {Z g : ℝ → ℂ} {p : ℝ → ℝ}
    (hZ : Measurable Z) (hg : Measurable g) (hp : Measurable p)
    (hQ : ∀ r ∈ A, denseSaddlePairedPolynomial a N (Z r) ≠ 0)
    (hgap : ∀ r ∈ A, p r ≤ denseSaddleRealPhase a N t x (Z r) -
      denseSaddleVerticalPhase a N t u x v)
    (hweight : IntegrableOn (fun r => ‖g r‖ * Real.exp (-p r)) A)
    (hOriginBound : ∀ r ∈ A, ‖Z r‖⁻¹ ≤ d) :
    let f := fun y : ℝ × ℝ => g y.1 * (denseSaddleQuotient a N t x (Z y.1)
      (denseVerticalLinePoint u y.2) / Z y.1)
    IntegrableOn f (A ×ˢ (univ : Set ℝ)) ∧
      (∫ y in A ×ˢ (univ : Set ℝ), ‖f y‖) ≤
        (d * (∫ r in A, ‖g r‖ * Real.exp (-p r))) * (2 * Real.sqrt (Real.pi / (c / 24))) := by
  have hh := integrableOn_and_denseSaddleQuotient_norm_integral_le ha ht hv hc hd hcritical hcount
    hA hZ hg hp hQ hgap hweight (factor := fun y : ℝ × ℝ => (Z y.1)⁻¹)
    ((hZ.comp measurable_fst).inv) (by intro r hr s; simpa only [norm_inv] using hOriginBound r hr)
  simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hh

theorem denseVerticalChart_separated_false_bound
    {a : ℕ → ℝ} {N : ℕ} (ha : ∀ j < N, a (j + 1) ≠ 0)
    {t x u v c d : ℝ} (ht : 0 < t) (hv : 0 < v) (hc : 0 < c) (hd : 0 ≤ d)
    (hcritical : t * denseSaddleResolvent a N 2 u v = 1)
    (hcount : c * v ^ 2 ≤ (densePairRoots a N (Icc (u - v) (u + v))).toReal)
    {A : Set ℝ} (hA : MeasurableSet A) {Z g : ℝ → ℂ} {p : ℝ → ℝ}
    (hZ : Measurable Z) (hg : Measurable g) (hp : Measurable p)
    (hQ : ∀ r ∈ A, denseSaddlePairedPolynomial a N (Z r) ≠ 0)
    (hgap : ∀ r ∈ A, p r ≤ denseSaddleRealPhase a N t x (Z r) -
      denseSaddleVerticalPhase a N t u x v)
    (hweight : IntegrableOn (fun r => ‖g r‖ * Real.exp (-p r)) A)
    (hPoleBound : ∀ r ∈ A, ∀ s : ℝ, ‖denseVerticalLinePoint u s - Z r‖⁻¹ ≤ d) :
    IntegrableOn (denseVerticalChartIntegrand a N false t x Z g u) (A ×ˢ (univ : Set ℝ)) ∧
      (∫ y in A ×ˢ (univ : Set ℝ), ‖denseVerticalChartIntegrand a N false t x Z g u y‖) ≤
        (d * (∫ r in A, ‖g r‖ * Real.exp (-p r))) * (2 * Real.sqrt (Real.pi / (c / 24))) := by
  have hw : Measurable (fun y : ℝ × ℝ => denseVerticalLinePoint u y.2) := by
    unfold denseVerticalLinePoint
    fun_prop
  have hh := integrableOn_and_denseSaddleQuotient_norm_integral_le ha ht hv hc hd hcritical hcount
    hA hZ hg hp hQ hgap hweight (factor := fun y : ℝ × ℝ => (denseVerticalLinePoint u y.2 - Z y.1)⁻¹)
    ((hw.sub (hZ.comp measurable_fst)).inv) (by intro r hr s; simpa only [norm_inv] using hPoleBound r hr s)
  unfold denseVerticalChartIntegrand
  simpa only [denseVerticalChartIntegrand, denseVerticalSourceKernel_false_eq,
    div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hh

theorem denseVertical_source_denominator_norm_ge (u s : ℝ) (z : ℂ) :
    |u - z.re| ≤ ‖denseVerticalLinePoint u s - z‖ := by
  simpa [denseVerticalLinePoint, Complex.sub_re, Complex.mul_re] using
    Complex.abs_re_le_norm (denseVerticalLinePoint u s - z)

theorem inv_norm_le_of_real_separation {u : ℝ} {z : ℂ} {d : ℝ} (hd : 0 < d)
    (h : d ≤ |u - z.re|) (s : ℝ) : ‖denseVerticalLinePoint u s - z‖⁻¹ ≤ d⁻¹ :=
  (inv_le_inv₀ (hd.trans_le (h.trans (denseVertical_source_denominator_norm_ge u s z))) hd).2
    (h.trans (denseVertical_source_denominator_norm_ge u s z))

/-- The two separated amplitudes, with or without the origin atom, have
the same product estimate up to the sum of the two reciprocal bounds. -/
theorem denseVerticalChart_separated_bound
    {a : ℕ → ℝ} {N : ℕ} (ha : ∀ j < N, a (j + 1) ≠ 0)
    {t x u v c d₁ d₂ W : ℝ} (ht : 0 < t) (hv : 0 < v) (hc : 0 < c)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hcritical : t * denseSaddleResolvent a N 2 u v = 1)
    (hcount : c * v ^ 2 ≤ (densePairRoots a N (Icc (u - v) (u + v))).toReal)
    {A : Set ℝ} (hA : MeasurableSet A) {Z g : ℝ → ℂ} {p : ℝ → ℝ}
    (hZ : Measurable Z) (hg : Measurable g) (hp : Measurable p)
    (hQ : ∀ r ∈ A, denseSaddlePairedPolynomial a N (Z r) ≠ 0)
    (hZ₀ : ∀ r ∈ A, Z r ≠ 0)
    (hgap : ∀ r ∈ A, p r ≤ denseSaddleRealPhase a N t x (Z r) -
      denseSaddleVerticalPhase a N t u x v)
    (hweight : IntegrableOn (fun r => ‖g r‖ * Real.exp (-p r)) A)
    (hW : (∫ r in A, ‖g r‖ * Real.exp (-p r)) ≤ W)
    (hPoleBound : ∀ r ∈ A, ∀ s : ℝ, ‖denseVerticalLinePoint u s - Z r‖⁻¹ ≤ d₁)
    (hOriginBound : ∀ r ∈ A, ‖Z r‖⁻¹ ≤ d₂) (ε : Bool) :
    IntegrableOn (denseVerticalChartIntegrand a N ε t x Z g u) (A ×ˢ (univ : Set ℝ)) ∧
      (∫ y in A ×ˢ (univ : Set ℝ), ‖denseVerticalChartIntegrand a N ε t x Z g u y‖) ≤
        ((d₁ + d₂) * W) * (2 * Real.sqrt (Real.pi / (c / 24))) := by
  let V := 2 * Real.sqrt (Real.pi / (c / 24))
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hW₀ : 0 ≤ W := (integral_nonneg (fun r => by positivity)).trans hW
  obtain ⟨hi, hb⟩ := denseVerticalChart_separated_false_bound ha ht hv hc hd₁ hcritical hcount
    hA hZ hg hp hQ hgap hweight hPoleBound
  have hb' := hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW hd₁) hV)
  cases ε
  · exact ⟨hi, hb'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd₂) hW₀) hV)⟩
  · obtain ⟨hic, hbc⟩ := denseVerticalChart_origin_correction_bound ha ht hv hc hd₂ hcritical hcount
      hA hZ hg hp hQ hgap hweight hOriginBound
    have hbc' := hbc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW hd₂) hV)
    obtain ⟨hit, hbt⟩ := denseVerticalChart_true_integrable_and_norm_integral_le a N t x u hA hZ hZ₀ hi hic
    refine ⟨hit, hbt.trans ((add_le_add hb' hbc').trans_eq ?_)⟩
    change d₁ * W * V + d₂ * W * V = (d₁ + d₂) * W * V
    ring

theorem denseSaddle_weight_bound_of_quadratic {A : Set ℝ} (hA : MeasurableSet A)
    {g : ℝ → ℂ} (hg : Measurable g) {L κ u : ℝ} (hL : 0 ≤ L) (hκ : 0 < κ)
    (hG : ∀ r ∈ A, ‖g r‖ ≤ L) :
    IntegrableOn (fun r => ‖g r‖ * Real.exp (-(κ * (r - u) ^ 2))) A ∧
      (∫ r in A, ‖g r‖ * Real.exp (-(κ * (r - u) ^ 2))) ≤ L * Real.sqrt (Real.pi / κ) := by
  let f := fun r => ‖g r‖ * Real.exp (-(κ * (r - u) ^ 2))
  let b := fun r : ℝ => L * Real.exp (-κ * (r - u) ^ 2)
  have hb : Integrable b := ((integrable_exp_neg_mul_sq hκ).comp_sub_right u).const_mul L
  have hfM : Measurable f := by unfold f; fun_prop
  have hfb : f ≤ᵐ[volume.restrict A] b := by
    filter_upwards [ae_restrict_mem hA] with r hr
    unfold f b
    rw [neg_mul]
    exact mul_le_mul_of_nonneg_right (hG r hr) (Real.exp_nonneg _)
  have hf : IntegrableOn f A := hb.integrableOn.mono' hfM.aestronglyMeasurable
    (hfb.mono fun r h => by rwa [Real.norm_of_nonneg (by unfold f; positivity)])
  refine ⟨hf, (integral_mono_ae hf hb.integrableOn hfb).trans ?_⟩
  have hLe := setIntegral_le_integral (s := A) hb (ae_of_all _ (fun r => by unfold b; positivity))
  refine hLe.trans_eq ?_
  unfold b
  rw [integral_const_mul, integral_sub_right_eq_self (fun r : ℝ => Real.exp (-κ * r ^ 2)) u,
    integral_gaussian]

theorem denseSaddle_weight_bound_of_constant {A : Set ℝ} {g : ℝ → ℂ}
    (hg : IntegrableOn g A) {L p : ℝ} (hL : (∫ r in A, ‖g r‖) ≤ L) :
    IntegrableOn (fun r => ‖g r‖ * Real.exp (-p)) A ∧
      (∫ r in A, ‖g r‖ * Real.exp (-p)) ≤ L * Real.exp (-p) := by
  refine ⟨hg.norm.mul_const _, ?_⟩
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hL (Real.exp_nonneg _)

end InfiniteDyson
