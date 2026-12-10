module

public import InfiniteDyson.RelaxationSaddleDeformationJoins
public import InfiniteDyson.RelaxationSymmetricProduct
public import InfiniteDyson.ContourKernelDerivativeConvergence

/-! Gaussian bounds on the actual closing edges of Assiotis–Li v1,
Propositions 7.11 and 7.15. The real radius here is the unscaled radius
of the fixed contour, and its endpoint height is exactly `R / √3`. -/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology

namespace InfiniteDyson

/-- The original signed contour is jointly absolutely integrable at
every admissible pair of times, including all positive natural times. -/
theorem ExtendedInitial.integrable_contourIntegrand {b : ℝ} (v : ExtendedInitial b)
    (hb : 0 < b) {s t sign : ℝ} (hs : s ∈ v.times) (ht : t ∈ v.times)
    (hsign : |sign| = 1) (x y : ℝ) :
    Integrable (fun p : ℝ × ℝ => contourIntegrand v s x t y sign p.1 p.2) := by
  obtain ⟨a, T, ha, haT, hT, hsT, htT⟩ := exists_contourTimeBox v hs ht
  let L := |x| + |y| + 1
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  obtain ⟨c, hc, C, hC, _, _, hGaussian⟩ :=
    contourIntegrand_gaussian_bounds hb v.converges_const ha haT hT hL
  have hx : |x| ≤ L := by dsimp only [L]; linarith [abs_nonneg y]
  have hy : |y| ≤ L := by dsimp only [L]; linarith [abs_nonneg x]
  exact (integrable_contourGlobalEnvelope hc C sign).mono'
    (measurable_contourIntegrand v s x t y sign).aestronglyMeasurable
    (Eventually.of_forall fun p => contourGaussianBound_le_globalEnvelope hc hC.le hGaussian
      hsign p (e := ((s, x), (t, y))) ⟨⟨hsT, abs_le.mp hx⟩, ⟨htT, abs_le.mp hy⟩⟩)

theorem NaturalData.integrable_contourIntegrand {ξ : Configuration} {b : ℝ}
    {v : ExtendedInitial b} (hv : NaturalData ξ v) {s t sign : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hsign : |sign| = 1) (x y : ℝ) :
    Integrable (fun p : ℝ × ℝ => contourIntegrand v s x t y sign p.1 p.2) := by
  apply v.integrable_contourIntegrand hv.1.1 (s := s) (t := t) _ _ hsign x y
  · rwa [hv.times_eq_positive]
  · rwa [hv.times_eq_positive]

/-- In the physical joining wedge, the old heat factor dominates the
subquadratic reciprocal canonical growth at each fixed inner variable. -/
theorem PowerCounting.eventually_analyticContourNumerator_gaussian_on_joining_wedge
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (origin : Bool)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (hξ : ξ.mass = symmetricRootMeasure origin a) :
    ∀ᶠ T in atTop, ∀ (s X t Y u : ℝ), 0 < relaxationTime a T s →
      0 < relaxationTime a T t → u ≠ 0 →
      ∃ B κ : ℝ, 0 ≤ B ∧ 0 < κ ∧ ∀ᶠ R in atTop, ∀ (x y : ℝ), |x| = R →
        relaxationLength a T * (limitingSaddleHeight q / 2) ≤ |y| → |y| ≤ R / Real.sqrt 3 →
        ‖analyticContourNumerator v (relaxationTime a T s) (sigma a T * X)
          (relaxationTime a T t) (sigma a T * Y) u ((x : ℂ) + Complex.I * (y : ℂ))‖ ≤
          B * Real.exp (-κ * R ^ 2) := by
  let d := limitingSaddleHeight q / 2
  have hd : 0 < d := half_pos (limitingSaddleHeight_pos h.2.1 h.2.2.1)
  obtain ⟨C, hC, hWedge⟩ := h.eventually_relaxationLogPart_re_lower_wedge hd
  filter_upwards [hWedge, h.eventually_relaxationLength_bounds] with T hW hT s X t Y u hs ht hu
  let L := relaxationLength a T
  let n := (criticalIndex a T : ℝ)
  let S := relaxationTime a T s
  let U := relaxationTime a T t
  let X₀ := sigma a T * X
  let Y₀ := sigma a T * Y
  let ω := Complex.I * (↑(u / L) : ℂ)
  let A := (Real.sqrt (2 * Real.pi * S))⁻¹ * ‖heat U (-Complex.I * (Y₀ : ℂ)) (u : ℂ)‖
  let B := A * Real.exp (n * (relaxationLogPart a origin T ω).re)
  let κ := 1 / (48 * S)
  have hL : 0 < L := (h.1.1 _ hT.2.1).trans_le hT.2.2.1
  have hn : 0 < criticalIndex a T := hT.2.1
  have hn₀ : 0 ≤ n := Nat.cast_nonneg _
  have hS : 0 < S := hs
  have hκ : 0 < κ := div_pos (by norm_num) (mul_pos (by norm_num) hS)
  have hA : 0 ≤ A := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _)
  have hB : 0 ≤ B := mul_nonneg hA (Real.exp_pos _).le
  let ρ (R : ℝ) := R / L
  have hρ : Tendsto ρ atTop atTop := tendsto_id.atTop_div_const hL
  have hDecay : Tendsto (fun R : ℝ => (n * C) * (Real.log (ρ R) / (ρ R) ^ (2 - q))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((isLittleO_log_rpow_atTop (sub_pos.mpr h.2.2.1)).tendsto_div_nhds_zero.comp hρ).const_mul (n * C)
  refine ⟨B, κ, hB, hκ, ?_⟩
  filter_upwards [hDecay.eventually_lt_const (mul_pos hκ (sq_pos_of_pos hL)),
    hρ.eventually_ge_atTop 2, eventually_ge_atTop (4 * |X₀|)] with R hSmall hρ₂ hX x y hx hy hyhi
  let z := (x : ℂ) + Complex.I * (y : ℂ)
  let ζ := (↑(x / L) : ℂ) + Complex.I * (↑(y / L) : ℂ)
  have hR : 0 < R := by
    have hh := (le_div_iff₀ hL).mp hρ₂
    linarith
  have hρ₀ : 0 < ρ R := div_pos hR hL
  have hζlo : d ≤ |y / L| := by
    rw [abs_div, abs_of_pos hL]
    exact (le_div_iff₀ hL).mpr (by simpa only [mul_comm d] using hy)
  have hζhi : |y / L| ≤ |x / L| / Real.sqrt 3 := by
    rw [abs_div, abs_div, abs_of_pos hL, hx, div_right_comm]
    exact div_le_div_of_nonneg_right hyhi hL.le
  have hxρ : |x / L| = ρ R := by rw [abs_div, abs_of_pos hL, hx]
  have hζ₂ : 2 ≤ |x / L| := hxρ ▸ hρ₂
  have hBound := hW origin (x / L) (y / L) hζlo hζhi hζ₂
  rw [hxρ] at hBound
  have hBound' : -C * (ρ R) ^ q * Real.log (ρ R) ≤ (relaxationLogPart a origin T ζ).re := hBound
  have hPower : (ρ R) ^ q * (ρ R) ^ (2 - q) = (ρ R) ^ 2 := by
    rw [← Real.rpow_add hρ₀, show q + (2 - q) = 2 by ring, Real.rpow_two]
  have hScale : L ^ 2 * (ρ R) ^ 2 = R ^ 2 := by
    dsimp only [ρ]
    field_simp
  have hCost : n * C * (ρ R) ^ q * Real.log (ρ R) ≤ κ * R ^ 2 := by
    have hSmall' : n * C * Real.log (ρ R) / (ρ R) ^ (2-q) < κ * L ^ 2 := by
      simpa only [mul_div_assoc] using hSmall
    have hMul := (div_lt_iff₀ (Real.rpow_pos_of_pos hρ₀ _)).mp hSmall'
    have hh := mul_le_mul_of_nonneg_left hMul.le (Real.rpow_nonneg hρ₀.le q)
    calc
      _ = (ρ R) ^ q * (n * C * Real.log (ρ R)) := by ring
      _ ≤ _ := hh
      _ = _ := by
        calc
          _ = κ * (L ^ 2 * ((ρ R) ^ q * (ρ R) ^ (2-q))) := by ring
          _ = _ := by rw [hPower, hScale]
  have hx₂ : x ^ 2 = R ^ 2 := by rw [← sq_abs x, hx]
  have hy₂ : y ^ 2 ≤ R ^ 2 / 3 := by
    have hh := pow_le_pow_left₀ (abs_nonneg y) hyhi 2
    simpa only [sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] using hh
  have hX₂ : 16 * X₀ ^ 2 ≤ R ^ 2 := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * |X₀|) hX 2
    rw [mul_pow, sq_abs] at hh
    nlinarith only [hh]
  have hHeatQuad : (X₀ - x) ^ 2 - y ^ 2 ≥ R ^ 2 / 12 := by
    have h₁ : x ^ 2 ≤ 2 * (X₀ - x) ^ 2 + 2 * X₀ ^ 2 := by nlinarith [sq_nonneg (2 * X₀ - x)]
    linarith only [h₁, hx₂, hy₂, hX₂, sq_nonneg R]
  have hHeatRe : (((X₀ : ℂ) - z) ^ 2).re = (X₀ - x) ^ 2 - y ^ 2 := by
    simp only [z, pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hHeat : -(((X₀ : ℂ) - z) ^ 2).re / (2 * S) ≤ - (2 * κ) * R ^ 2 := by
    rw [hHeatRe]
    apply (div_le_iff₀ (mul_pos (by norm_num) hS)).mpr
    have he : -(2 * κ) * R ^ 2 * (2 * S) = -(R ^ 2 / 12) := by
      dsimp only [κ]
      field_simp
      ring
    rw [he, neg_le_neg_iff]
    exact hHeatQuad
  have hzEq : (L : ℂ) * ζ = z := by
    have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    dsimp only [ζ, z]
    push_cast
    field_simp
  have hwEq : (L : ℂ) * ω = Complex.I * (u : ℂ) := by
    have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    dsimp only [ω]
    push_cast
    field_simp
  have hzOff : ζ.im ≠ 0 := by
    have hpos := hd.trans_le hζlo
    simpa only [ζ, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add] using abs_pos.mp hpos
  have hwOff : ω.im ≠ 0 := by
    simpa [ω, Complex.mul_im] using div_ne_zero hu hL.ne'
  have hRatio := h.canonical_ratio_eq_exp_relaxationLogPart origin hv hξ hn.ne' hL hzOff hwOff
  rw [hzEq, hwEq] at hRatio
  have hDecompose : analyticContourNumerator v S X₀ U Y₀ u z =
      heat S (X₀ : ℂ) z * heat U (-Complex.I * (Y₀ : ℂ)) (u : ℂ) *
        (v.canonical (Complex.I * (u : ℂ)) / v.canonical z) := by
    unfold analyticContourNumerator
    ring
  have hExpRe : (((criticalIndex a T : ℂ) *
      (relaxationLogPart a origin T ω - relaxationLogPart a origin T ζ))).re =
      n * ((relaxationLogPart a origin T ω).re - (relaxationLogPart a origin T ζ).re) := by
    simp [n, Complex.mul_re, Complex.sub_re]
  have hEll : - n * (relaxationLogPart a origin T ζ).re ≤ κ * R ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hBound' hn₀
    nlinarith only [hh, hCost]
  have hE : -(((X₀ : ℂ) - z) ^ 2).re / (2 * S) +
      n * ((relaxationLogPart a origin T ω).re - (relaxationLogPart a origin T ζ).re) ≤
        n * (relaxationLogPart a origin T ω).re + (-κ * R ^ 2) := by
    nlinarith only [hHeat, hEll]
  change ‖analyticContourNumerator v S X₀ U Y₀ u z‖ ≤ B * Real.exp (-κ * R ^ 2)
  rw [hDecompose, hRatio, norm_mul, norm_mul, norm_heat_eq, Complex.norm_exp, hExpRe]
  calc
    _ = A * Real.exp (-(((X₀ : ℂ) - z) ^ 2).re / (2 * S) +
        n * ((relaxationLogPart a origin T ω).re - (relaxationLogPart a origin T ζ).re)) := by
      rw [Real.exp_add]
      dsimp only [A]
      ring
    _ ≤ _ := by
      calc
        _ ≤ A * Real.exp (n * (relaxationLogPart a origin T ω).re + (-κ * R ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) hA
        _ = _ := by rw [Real.exp_add]; simp only [B, mul_assoc]

/-- Both joining edges vanish for almost every physical imaginary
coordinate when the new line passes through the exact saddle. -/
theorem PowerCounting.eventually_analyticContourJoins_tendsto_zero
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (origin : Bool)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (hξ : ξ.mass = symmetricRootMeasure origin a) :
    ∀ᶠ T in atTop, ∀ (s X t Y : ℝ), 0 < relaxationTime a T s →
      0 < relaxationTime a T t → ∀ sign : ℝ, |sign| = 1 → ∀ᵐ u : ℝ ∂volume,
        Tendsto (fun R : ℝ => relaxationContourJoins
          (fun z => analyticContourCore v (relaxationTime a T s) (sigma a T * X)
            (relaxationTime a T t) (sigma a T * Y) z u) sign R
          (sign * (relaxationLength a T * relaxationExactSaddle a origin T))) atTop (𝓝 0) := by
  filter_upwards [h.eventually_analyticContourNumerator_gaussian_on_joining_wedge origin hv hξ,
    h.eventually_exactSaddle_bounds_unconditional origin, h.eventually_relaxationLength_bounds]
    with T hG hW hT s X t Y hs ht sign hsign
  have hAE : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by simp [ae_iff]
  filter_upwards [hAE] with u hu
  obtain ⟨B, κ, hB, hκ, hG⟩ := hG s X t Y u hs ht hu
  let L := relaxationLength a T
  let w := relaxationExactSaddle a origin T
  let H := L * w
  have hL : 0 < L := (h.1.1 _ hT.2.1).trans_le hT.2.2.1
  have hw : 0 < w := (half_pos (limitingSaddleHeight_pos h.2.1 h.2.2.1)).trans hW.1
  have hH : 0 < H := mul_pos hL hw
  have hsr : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let F := analyticContourNumerator v (relaxationTime a T s) (sigma a T * X)
    (relaxationTime a T t) (sigma a T * Y) u
  have hh := tendsto_relaxationContourJoins_of_gaussian (F := F) (h := sign * H)
    hsign hκ hB u (by
      filter_upwards [hG, eventually_ge_atTop (H * Real.sqrt 3)] with R hGR hR side hside r hr
      have hR₀ : 0 < R := (mul_pos hH hsr).trans_le hR
      have hside' : |side| = 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hside
        rcases hside with rfl | rfl <;> norm_num
      let y := (1 - r) * (R / Real.sqrt 3) + r * H
      have hHH : H ≤ R / Real.sqrt 3 := (le_div_iff₀ hsr).mpr hR
      have hylo : H ≤ y := by
        dsimp only [y]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hHH)]
      have hyhi : y ≤ R / Real.sqrt 3 := by
        dsimp only [y]
        nlinarith only [mul_nonneg hr.1 (sub_nonneg.mpr hHH)]
      have hEq : relaxationJoiningPoint sign side R (sign * H) r =
          (↑(side * R) : ℂ) + Complex.I * (↑(sign * y) : ℂ) := by
        simp only [relaxationJoiningPoint, finiteContourSegment, finiteContourClosingPoint, y]
        push_cast
        ring
      have hlow : L * (limitingSaddleHeight q / 2) ≤ |sign * y| := by
        rw [abs_mul, hsign, one_mul, abs_of_pos (hH.trans_le hylo)]
        exact (mul_le_mul_of_nonneg_left hW.1.le hL.le).trans hylo
      have hhigh : |sign * y| ≤ R / Real.sqrt 3 := by
        rw [abs_mul, hsign, one_mul, abs_of_pos (hH.trans_le hylo)]
        exact hyhi
      rw [hEq]
      exact hGR (side * R) (sign * y) (by rw [abs_mul, hside', one_mul, abs_of_pos hR₀]) hlow hhigh)
  simpa only [F, H, L, w, analyticContourCore_eq_numerator_div] using hh

end InfiniteDyson
