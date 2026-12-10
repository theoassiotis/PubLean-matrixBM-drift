module

public import MatrixBMDrift.WideBesqSemigroup
import MatrixBMDrift.MarkovHistory

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace MatrixBMDrift

/-- Multiplying a fixed-time BESQ density by an endpoint Laplace weight
rescales the time and starting point, leaving the Bessel-series argument fixed. -/
theorem besqDensity_mul_exp_neg {ν x y u : ℝ} (hy : 0 < y) (hu : 0 ≤ u)
    (t : Time) (ht : 0 < t) :
    let A := 1 + 2 * (t : ℝ) * u
    let s : Time := ⟨(t : ℝ) / A, by positivity⟩
    besqDensity ν t x y * Real.exp (-u * y) =
      (A ^ (-ν - 1) * Real.exp (-x * u / A)) * besqDensity ν s (x / A ^ 2) y := by
  let A := 1 + 2 * (t : ℝ) * u
  have hA : 0 < A := by dsimp [A]; positivity
  have ht' : 0 < (t : ℝ) := ht
  let s : Time := ⟨(t : ℝ) / A, (div_pos ht' hA).le⟩
  have hs : (s : ℝ) = (t : ℝ) / A := rfl
  have hscale : (2 * (s : ℝ))⁻¹ = A * (2 * (t : ℝ))⁻¹ := by
    rw [hs]
    field_simp [ht'.ne', hA.ne']
  have hydiv : y / (s : ℝ) = y / (t : ℝ) * A := by
    rw [hs]
    field_simp [ht'.ne', hA.ne']
  have harg : (x / A ^ 2) * y / (s : ℝ) ^ 2 = x * y / (t : ℝ) ^ 2 := by
    rw [hs]
    field_simp [ht'.ne', hA.ne']
  have he : -x * u / A + -(x / A ^ 2 + y) / (2 * (s : ℝ)) =
      -(x + y) / (2 * (t : ℝ)) + -u * y := by
    rw [hs]
    dsimp only [A] at *
    field_simp [ht'.ne', hA.ne']
    ring
  have hExp : Real.exp (-x * u / A) * Real.exp (-(x / A ^ 2 + y) / (2 * (s : ℝ))) =
      Real.exp (-(x + y) / (2 * (t : ℝ))) * Real.exp (-u * y) := by
    rw [← Real.exp_add, ← Real.exp_add, he]
  have hPow : A ^ (-ν - 1) * (A * A ^ ν) = 1 := by
    have h₁ : A * A ^ ν = A ^ (1 + ν) := by
      rw [Real.rpow_add hA, Real.rpow_one]
    rw [h₁, ← Real.rpow_add hA, show -ν - 1 + (1 + ν) = 0 by ring, Real.rpow_zero]
  change besqDensity ν t x y * Real.exp (-u * y) =
    (A ^ (-ν - 1) * Real.exp (-x * u / A)) * besqDensity ν s (x / A ^ 2) y
  unfold besqDensity
  rw [hscale, hydiv, harg, Real.mul_rpow (div_nonneg hy.le ht'.le) hA.le]
  let F := (2 * (t : ℝ))⁻¹ * (y / (t : ℝ)) ^ ν *
    besselSeries ν (x * y / (t : ℝ) ^ 2)
  calc
    _ = F * (Real.exp (-(x + y) / (2 * (t : ℝ))) * Real.exp (-u * y)) := by
      dsimp [F]
      ring
    _ = (A ^ (-ν - 1) * (A * A ^ ν)) * F *
        (Real.exp (-x * u / A) * Real.exp (-(x / A ^ 2 + y) / (2 * (s : ℝ)))) := by
      rw [hPow, one_mul, hExp]
    _ = _ := by dsimp [F]; ring

/-- The Laplace transform of the exact wide-sense BESQ kernel. -/
theorem lintegral_wideBesqMarkovSemigroup_laplace {ν rate x u : ℝ}
    (hν : 0 ≤ ν) (hrate : 0 ≤ rate) (hx : 0 ≤ x) (hu : 0 ≤ u)
    (t : Time) (ht : 0 < t) :
    let A := 1 + 2 * (t : ℝ) * u
    (∫⁻ y, ENNReal.ofReal (Real.exp (-u * y))
      ∂(wideBesqMarkovSemigroup ν rate hν hrate).kernel t x) =
      ENNReal.ofReal (A ^ (-ν - 1) * Real.exp (-(x * u + 2 * rate * (t : ℝ) ^ 2 * u) / A) *
        (besselPhi ν rate (x / A ^ 2) / besselPhi ν rate x)) := by
  let A := 1 + 2 * (t : ℝ) * u
  have ht' : 0 < (t : ℝ) := ht
  have hA : 0 < A := by dsimp [A]; positivity
  let s : Time := ⟨(t : ℝ) / A, (div_pos ht' hA).le⟩
  have hs : (s : ℝ) = (t : ℝ) / A := rfl
  have hst : 0 < s := div_pos ht' hA
  let X := x / A ^ 2
  have hX : 0 ≤ X := div_nonneg hx (sq_nonneg _)
  have hψ : Measurable (fun y => ENNReal.ofReal (besselPhi ν rate y)) :=
    (contDiff_besselPhi hν rate).continuous.measurable.ennreal_ofReal
  have hψpos : 0 < besselPhi ν rate x := besselPhi_pos hν hrate hx
  have hE := lintegral_besqTransition_besselPhi hν hrate hX s
  rw [besqTransition_apply_of_nonneg hν hX s hst, densityOn,
    lintegral_withDensity_eq_lintegral_mul _
      (continuous_besqDensity hν s X).measurable.ennreal_ofReal hψ] at hE
  let C := (A ^ (-ν - 1) * Real.exp (-x * u / A)) *
    (Real.exp (-rate * (t : ℝ)) / besselPhi ν rate x)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  change (∫⁻ y, ENNReal.ofReal (Real.exp (-u * y)) ∂wideBesqTransition ν rate hν t x) = _
  rw [wideBesqTransition_apply_of_nonneg hν hrate hx t ht, densityOn,
    lintegral_withDensity_eq_lintegral_mul _
      (continuous_wideBesqDensity hν rate t x).measurable.ennreal_ofReal (by fun_prop)]
  have hpoint : (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (wideBesqDensity ν rate t x y) *
      ENNReal.ofReal (Real.exp (-u * y))) =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal C *
        (ENNReal.ofReal (besqDensity ν s X y) * ENNReal.ofReal (besselPhi ν rate y)) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    have he : wideBesqDensity ν rate t x y * Real.exp (-u * y) =
        C * (besqDensity ν s X y * besselPhi ν rate y) := by
      unfold wideBesqDensity
      calc
        _ = (Real.exp (-rate * (t : ℝ)) / besselPhi ν rate x) * besselPhi ν rate y *
            (besqDensity ν t x y * Real.exp (-u * y)) := by ring
        _ = _ := by
          rw [besqDensity_mul_exp_neg hy hu t ht]
          change _ * _ * ((A ^ (-ν - 1) * Real.exp (-x * u / A)) * besqDensity ν s X y) = _
          dsimp only [C]
          ring
    rw [← ENNReal.ofReal_mul (wideBesqDensity_pos hν hrate hx hy t ht).le, he,
      ENNReal.ofReal_mul hC, ENNReal.ofReal_mul (besqDensity_pos hν hX hy s hst).le]
  simp only [Pi.mul_apply] at hE ⊢
  rw [hpoint, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hE, ← ENNReal.ofReal_mul hC]
  congr 1
  change C * (Real.exp (rate * (s : ℝ)) * besselPhi ν rate X) =
    A ^ (-ν - 1) * Real.exp (-(x * u + 2 * rate * (t : ℝ) ^ 2 * u) / A) *
      (besselPhi ν rate X / besselPhi ν rate x)
  have hexp : -x * u / A + -rate * (t : ℝ) + rate * (s : ℝ) =
      -(x * u + 2 * rate * (t : ℝ) ^ 2 * u) / A := by
    rw [hs]
    dsimp only [A] at *
    field_simp [hA.ne']
    ring
  calc
    _ = A ^ (-ν - 1) *
        ((Real.exp (-x * u / A) * Real.exp (-rate * (t : ℝ))) * Real.exp (rate * (s : ℝ))) *
        (besselPhi ν rate X / besselPhi ν rate x) := by dsimp only [C]; ring
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add, hexp]

/-- The scaled one-time laws have the Laplace limit of the deterministic
speed `2 * rate`. This includes the zero-rate limit. -/
theorem tendsto_integral_wideBesqMarkovSemigroup_scaled_laplace {ν rate x u : ℝ}
    (hν : 0 ≤ ν) (hrate : 0 ≤ rate) (hx : 0 ≤ x) (hu : 0 ≤ u) :
    Tendsto (fun t : Time => ∫ y, Real.exp (-u * (y / (t : ℝ) ^ 2))
      ∂(wideBesqMarkovSemigroup ν rate hν hrate).kernel t x)
      atTop (𝓝 (Real.exp (-u * (2 * rate)))) := by
  let q (t : Time) := (t : ℝ)⁻¹
  let A (t : Time) := 1 + 2 * u * q t
  let F (t : Time) := (A t) ^ (-ν - 1) *
    Real.exp (-(x * u * (q t) ^ 2 + 2 * rate * u) / A t) *
    (besselPhi ν rate (x / (A t) ^ 2) / besselPhi ν rate x)
  have hcoe : Tendsto (fun t : Time => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hq : Tendsto q atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hcoe
  have hA : Tendsto A atTop (𝓝 1) := by
    simpa only [A, mul_zero, add_zero] using (hq.const_mul (2 * u)).const_add (1 : ℝ)
  have hAp : Tendsto (fun t => (A t) ^ (-ν - 1)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 (-ν - 1) (Or.inl one_ne_zero)).tendsto.comp hA
  have hR : Tendsto (fun t => x / (A t) ^ 2) atTop (𝓝 x) := by
    simpa only [Pi.div_def, one_pow, div_one] using
      tendsto_const_nhds.div (hA.pow 2) (by norm_num : (1 : ℝ) ^ 2 ≠ 0)
  have hψpos := besselPhi_pos hν hrate hx
  have hRatio : Tendsto (fun t => besselPhi ν rate (x / (A t) ^ 2) / besselPhi ν rate x) atTop (𝓝 1) := by
    have hψ := ((contDiff_besselPhi hν rate).continuous.tendsto x).comp hR
    simpa only [Function.comp_def, div_self hψpos.ne'] using hψ.div_const (besselPhi ν rate x)
  have hN : Tendsto (fun t => x * u * q t ^ 2 + 2 * rate * u) atTop (𝓝 (2 * rate * u)) := by
    simpa only [zero_pow (show (2 : ℕ) ≠ 0 by decide), mul_zero, zero_add] using
      ((hq.pow 2).const_mul (x * u)).add_const (2 * rate * u)
  have hExp : Tendsto (fun t => Real.exp (-(x * u * q t ^ 2 + 2 * rate * u) / A t))
      atTop (𝓝 (Real.exp (-u * (2 * rate)))) := by
    have hs := hN.neg.div hA one_ne_zero
    simpa only [Function.comp_def, Pi.div_apply, div_one, mul_comm (2 * rate) u, neg_mul] using
      (Real.continuous_exp.tendsto _).comp hs
  have hF : Tendsto F atTop (𝓝 (Real.exp (-u * (2 * rate)))) := by
    simpa only [F, one_mul, mul_one] using (hAp.mul hExp).mul hRatio
  apply hF.congr'
  filter_upwards [eventually_gt_atTop (0 : Time)] with t ht
  have ht' : 0 < (t : ℝ) := ht
  let v := u / (t : ℝ) ^ 2
  have hv : 0 ≤ v := div_nonneg hu (sq_nonneg _)
  have hAeq : 1 + 2 * (t : ℝ) * v = A t := by
    dsimp only [v, A, q]
    field_simp [ht'.ne']
  have hArg : x * v + 2 * rate * (t : ℝ) ^ 2 * v =
      x * u * q t ^ 2 + 2 * rate * u := by
    dsimp only [v, q]
    field_simp [ht'.ne']
  have harg (y : ℝ) : -u * (y / (t : ℝ) ^ 2) = -v * y := by dsimp only [v]; ring
  simp_rw [harg]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => Real.exp_nonneg _) (by fun_prop),
    lintegral_wideBesqMarkovSemigroup_laplace hν hrate hx hv t ht]
  rw [hAeq, hArg]
  have hpos : 0 ≤ F t := by
    have hAt : 0 < A t := by dsimp only [A, q]; positivity
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hAt.le _) (Real.exp_nonneg _))
      (div_nonneg (besselPhi_pos hν hrate (div_nonneg hx (sq_nonneg _))).le hψpos.le)
  exact (ENNReal.toReal_ofReal hpos).symm

private noncomputable def scaledLaplaceProbe (t : Time) (y : ℝ) : ℝ :=
  Real.exp (-(y / (t : ℝ) ^ 2))

private theorem scaledLaplaceProbe_sq (t : Time) (y : ℝ) :
    scaledLaplaceProbe t y ^ 2 = Real.exp (-(2 : ℝ) * (y / (t : ℝ) ^ 2)) := by
  rw [scaledLaplaceProbe, pow_two, ← Real.exp_add]
  congr 1
  ring

private theorem integrable_scaledLaplaceProbe {ν rate x : ℝ}
    (hν : 0 ≤ ν) (hrate : 0 ≤ rate) (hx : 0 ≤ x) (t : Time) (ht : 0 < t) (u : ℝ)
    (hu : 0 ≤ u) : Integrable (fun y => Real.exp (-u * (y / (t : ℝ) ^ 2)))
      ((wideBesqMarkovSemigroup ν rate hν hrate).kernel t x) := by
  let Q := wideBesqMarkovSemigroup ν rate hν hrate
  let _ := Q.isMarkov t
  apply Integrable.of_bound (C := 1) (by fun_prop)
  have hd := (wideBesqMarkovSemigroup_hasDensity hν hrate hx t ht).2.2
  have hy : ∀ᵐ y ∂Q.kernel t x, y ∈ Ioi (0 : ℝ) := by
    rw [hd]
    exact (ae_restrict_mem measurableSet_Ioi).filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [hy] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu)
    (div_nonneg (mem_Ioi.mp hy).le (sq_nonneg _)))

/-- Chebyshev's inequality for the scaled Laplace probe, whose first and
second moments both converge to those of a constant. -/
theorem tendsto_wideBesqMarkovSemigroup_scaled_probe_deviation {ν rate x ε : ℝ}
    (hν : 0 ≤ ν) (hrate : 0 ≤ rate) (hx : 0 ≤ x) (hε : 0 < ε) :
    Tendsto (fun t : Time => (wideBesqMarkovSemigroup ν rate hν hrate).kernel t x
      {y | ε ≤ |Real.exp (-(y / (t : ℝ) ^ 2)) - Real.exp (-(2 * rate))|}) atTop (𝓝 0) := by
  let Q := wideBesqMarkovSemigroup ν rate hν hrate
  let a := Real.exp (-(2 * rate))
  let Z := scaledLaplaceProbe
  let E (t : Time) : Set ℝ := {y | ε ≤ |Z t y - a|}
  let V (t : Time) := ∫ y, (Z t y - a) ^ 2 ∂Q.kernel t x
  have h₁ : Tendsto (fun t => ∫ y, Z t y ∂Q.kernel t x) atTop (𝓝 a) := by
    simpa only [Z, scaledLaplaceProbe, neg_mul, one_mul, a] using
      tendsto_integral_wideBesqMarkovSemigroup_scaled_laplace hν hrate hx (u := 1) zero_le_one
  have h₂ : Tendsto (fun t => ∫ y, (Z t y) ^ 2 ∂Q.kernel t x) atTop (𝓝 (a ^ 2)) := by
    have he : a ^ 2 = Real.exp (-(2 : ℝ) * (2 * rate)) := by
      dsimp only [a]
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    simpa only [Z, Q, scaledLaplaceProbe_sq, he] using
      tendsto_integral_wideBesqMarkovSemigroup_scaled_laplace hν hrate hx (u := 2) zero_le_two
  have hInt (t : Time) (ht : 0 < t) : Integrable (Z t) (Q.kernel t x) := by
    change Integrable (fun y => Real.exp (-(y / (t : ℝ) ^ 2))) (Q.kernel t x)
    simpa only [neg_mul, one_mul] using
      integrable_scaledLaplaceProbe hν hrate hx t ht 1 zero_le_one
  have hSq (t : Time) (ht : 0 < t) : Integrable (fun y => Z t y ^ 2) (Q.kernel t x) := by
    simpa only [Z, Q, scaledLaplaceProbe_sq] using
      integrable_scaledLaplaceProbe hν hrate hx t ht 2 zero_le_two
  have hForm (t : Time) (ht : 0 < t) : V t =
      (∫ y, Z t y ^ 2 ∂Q.kernel t x) - (2 * a) * (∫ y, Z t y ∂Q.kernel t x) + a ^ 2 := by
    let _ := Q.isMarkov t
    change (∫ y, (Z t y - a) ^ 2 ∂Q.kernel t x) = _
    have hexpand (y : ℝ) : (Z t y - a) ^ 2 = (Z t y ^ 2 - (2 * a) * Z t y) + a ^ 2 := by ring
    simp_rw [hexpand]
    have hs : Integrable (fun y => Z t y ^ 2 - (2 * a) * Z t y) (Q.kernel t x) :=
      (hSq t ht).sub ((hInt t ht).const_mul (2 * a))
    rw [integral_add hs (integrable_const _),
      integral_sub (hSq t ht) ((hInt t ht).const_mul (2 * a)), integral_const_mul, integral_const]
    simp
  have hLim : Tendsto V atTop (𝓝 0) := by
    have h := (h₂.sub (h₁.const_mul (2 * a))).add_const (a ^ 2)
    convert h.congr' ((eventually_gt_atTop (0 : Time)).mono fun t ht => (hForm t ht).symm) using 1
    ring_nf
  have hreal : Tendsto (fun t => (Q.kernel t x).real (E t)) atTop (𝓝 0) := by
    have hUpper : Tendsto (fun t => V t / ε ^ 2) atTop (𝓝 0) := by
      simpa only [zero_div] using hLim.div_const (ε ^ 2)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    · exact Eventually.of_forall fun t => ENNReal.toReal_nonneg
    · filter_upwards [eventually_gt_atTop (0 : Time)] with t ht
      let _ := Q.isMarkov t
      let f := fun y => (Z t y - a) ^ 2
      have hfi : Integrable f (Q.kernel t x) := by
        have h := ((hSq t ht).sub ((hInt t ht).const_mul (2 * a))).add (integrable_const (a ^ 2))
        convert h using 1
        funext y
        dsimp only [f, Pi.add_apply, Pi.sub_apply]
        ring
      have hbound := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun y => sq_nonneg (Z t y - a)) hfi (ε ^ 2)
      have hsubset : E t ⊆ {y | ε ^ 2 ≤ f y} := by
        intro y hy
        change ε ≤ |Z t y - a| at hy
        change ε ^ 2 ≤ (Z t y - a) ^ 2
        simpa only [sq_abs] using pow_le_pow_left₀ hε.le hy 2
      apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (measureReal_mono hsubset) (sq_nonneg ε)).trans hbound
  have hof := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  have hμ (t : Time) : ENNReal.ofReal ((Q.kernel t x).real (E t)) = Q.kernel t x (E t) := by
    let _ := Q.isMarkov t
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  change Tendsto (fun t => Q.kernel t x (E t)) atTop (𝓝 0)
  simpa only [Function.comp_def, ENNReal.ofReal_zero, hμ] using hof

theorem IsWideBESQ.map_eval_eq_wideBesqMarkovSemigroup {δ rate : ℝ}
    {L : ℝ → Measure RealPath} (h : IsWideBESQ δ rate L) (hδ : 2 ≤ δ)
    (hrate : 0 ≤ rate) {x : ℝ} (hx : 0 ≤ x) (t : Time) (ht : 0 < t) :
    (L x).map (fun w => w.val t) =
      (wideBesqMarkovSemigroup (δ / 2 - 1) rate (by linarith) hrate).kernel t x := by
  obtain ⟨Q, hQ⟩ := h
  obtain ⟨hstart, hm, _, hden⟩ := hQ x hx
  rw [hm.map_eq_kernel (hstart.mono fun _ hw => hw.1) t, (hden t ht).2.2,
    (wideBesqMarkovSemigroup_hasDensity (by linarith : 0 ≤ δ / 2 - 1) hrate hx t ht).2.2]

/-- The asymptotic ordering condition (AO) for any two supplied wide BESQ
path laws of increasing nonnegative rates. Only marginal Laplace transforms
are used, so the deterministic speed separation also covers a zero rate. -/
theorem IsWideBESQ.tendsto_ordered_pair {δ rate₁ rate₂ x₁ x₂ : ℝ}
    {L₁ L₂ : ℝ → Measure RealPath} (h₁ : IsWideBESQ δ rate₁ L₁)
    (h₂ : IsWideBESQ δ rate₂ L₂) (hδ : 2 ≤ δ) (h₀ : 0 ≤ rate₁) (hr : rate₁ < rate₂)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    Tendsto (fun t : Time => ((L₁ x₁).prod (L₂ x₂))
      {w | w.1.val t < w.2.val t}) atTop (𝓝 1) := by
  let ν := δ / 2 - 1
  have hν : 0 ≤ ν := by dsimp only [ν]; linarith
  have h₀₂ := h₀.trans hr.le
  let P := L₁ x₁
  let R := L₂ x₂
  let _ : IsProbabilityMeasure P := by
    obtain ⟨Q, hQ⟩ := h₁
    exact (hQ x₁ hx₁).2.1.1
  let _ : IsProbabilityMeasure R := by
    obtain ⟨Q, hQ⟩ := h₂
    exact (hQ x₂ hx₂).2.1.1
  let a₁ := Real.exp (-(2 * rate₁))
  let a₂ := Real.exp (-(2 * rate₂))
  have ha : a₂ < a₁ := Real.exp_lt_exp.mpr (by linarith)
  let ε := (a₁ - a₂) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr ha)
  let g (t : Time) (y : ℝ) := scaledLaplaceProbe t y
  let E₁ (t : Time) := {y | ε ≤ |g t y - a₁|}
  let E₂ (t : Time) := {y | ε ≤ |g t y - a₂|}
  let A (t : Time) := {w : RealPath × RealPath | w.1.val t < w.2.val t}
  have hEval (t : Time) : Measurable (fun w : RealPath => w.val t) :=
    (measurable_pi_apply t).comp measurable_subtype_coe
  have hMeas₁ t : MeasurableSet (E₁ t) := by
    unfold E₁ g scaledLaplaceProbe
    exact measurableSet_le measurable_const (by fun_prop)
  have hMeas₂ t : MeasurableSet (E₂ t) := by
    unfold E₂ g scaledLaplaceProbe
    exact measurableSet_le measurable_const (by fun_prop)
  have hA t : MeasurableSet (A t) :=
    measurableSet_lt ((hEval t).comp measurable_fst) ((hEval t).comp measurable_snd)
  have hb₁ t (ht : 0 < t) : (P.prod R) ((fun w : RealPath × RealPath => w.1.val t) ⁻¹' E₁ t) =
      (wideBesqMarkovSemigroup ν rate₁ hν h₀).kernel t x₁ (E₁ t) := by
    rw [show (fun w : RealPath × RealPath => w.1.val t) = (fun w : RealPath => w.val t) ∘ Prod.fst from rfl,
      preimage_comp, ← Measure.map_apply measurable_fst ((hEval t) (hMeas₁ t)),
      Measure.map_fst_prod, measure_univ, one_smul, ← Measure.map_apply (hEval t) (hMeas₁ t),
      h₁.map_eval_eq_wideBesqMarkovSemigroup hδ h₀ hx₁ t ht]
  have hb₂ t (ht : 0 < t) : (P.prod R) ((fun w : RealPath × RealPath => w.2.val t) ⁻¹' E₂ t) =
      (wideBesqMarkovSemigroup ν rate₂ hν h₀₂).kernel t x₂ (E₂ t) := by
    rw [show (fun w : RealPath × RealPath => w.2.val t) = (fun w : RealPath => w.val t) ∘ Prod.snd from rfl,
      preimage_comp, ← Measure.map_apply measurable_snd ((hEval t) (hMeas₂ t)),
      Measure.map_snd_prod, measure_univ, one_smul, ← Measure.map_apply (hEval t) (hMeas₂ t),
      h₂.map_eval_eq_wideBesqMarkovSemigroup hδ h₀₂ hx₂ t ht]
  have hs t : (A t)ᶜ ⊆ ((fun w : RealPath × RealPath => w.1.val t) ⁻¹' E₁ t) ∪
      ((fun w : RealPath × RealPath => w.2.val t) ⁻¹' E₂ t) := by
    intro w hw
    change ¬w.1.val t < w.2.val t at hw
    have hz : g t (w.1.val t) ≤ g t (w.2.val t) :=
      Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right (le_of_not_gt hw) (sq_nonneg _)))
    by_cases hm : g t (w.1.val t) ≤ (a₁ + a₂) / 2
    · left
      change ε ≤ |g t (w.1.val t) - a₁|
      exact le_trans (show ε ≤ -(g t (w.1.val t) - a₁) by dsimp only [ε]; linarith)
        (neg_le_abs _)
    · right
      change ε ≤ |g t (w.2.val t) - a₂|
      exact le_trans (show ε ≤ g t (w.2.val t) - a₂ by dsimp only [ε]; linarith)
        (le_abs_self _)
  have hl₁ := tendsto_wideBesqMarkovSemigroup_scaled_probe_deviation hν h₀ hx₁ hε
  have hl₂ := tendsto_wideBesqMarkovSemigroup_scaled_probe_deviation hν h₀₂ hx₂ hε
  have hsum : Tendsto (fun t => (wideBesqMarkovSemigroup ν rate₁ hν h₀).kernel t x₁ (E₁ t) +
      (wideBesqMarkovSemigroup ν rate₂ hν h₀₂).kernel t x₂ (E₂ t)) atTop (𝓝 0) := by
    simpa only [add_zero, E₁, E₂, g, a₁, a₂, scaledLaplaceProbe] using hl₁.add hl₂
  have hbad : Tendsto (fun t => (P.prod R) ((A t)ᶜ)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    · exact Eventually.of_forall fun _ => bot_le
    · filter_upwards [eventually_gt_atTop (0 : Time)] with t ht
      exact ((measure_mono (hs t)).trans (measure_union_le _ _)).trans_eq
        (congrArg₂ (· + ·) (hb₁ t ht) (hb₂ t ht))
  have hgood t : (P.prod R) (A t) = 1 - (P.prod R) ((A t)ᶜ) := by
    simpa only [compl_compl] using prob_compl_eq_one_sub (μ := P.prod R) (hA t).compl
  change Tendsto (fun t => (P.prod R) (A t)) atTop (𝓝 1)
  simp_rw [hgood]
  simpa only [tsub_zero] using
    ENNReal.Tendsto.sub tendsto_const_nhds hbad (Or.inl ENNReal.one_ne_top)

end MatrixBMDrift
