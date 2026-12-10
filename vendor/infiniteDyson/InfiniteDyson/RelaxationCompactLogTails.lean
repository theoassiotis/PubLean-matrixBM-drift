module
public import InfiniteDyson.RelaxationHorizontalLogarithmicGrowth

/-! Uniform complex logarithmic bounds at zero and infinity, the first
step of Assiotis–Li arXiv:2609.26386v1 Lemma 7.5, HTML lines 2410–2411.
The logarithms are the actual principal factors in (7.13).

The pointwise bounds control the full complex logarithm, including its
bounded argument. The checked empirical bounds (7.16), (7.17) then give
uniform norm estimates for both ends. The Bochner integral is proved to
be exactly the normalized logarithmic root series. The final theorem
removes both ends and the retained central term uniformly on compact
off-real sets, with the cutoffs chosen before time and the spatial point.
No evaluated limiting complex phase or higher derivative convergence is
assumed or asserted here. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology ENNReal Classical
namespace InfiniteDyson

/-- The full complex logarithm, uniformly over a bounded set separated
from the real axis, has the source's logarithmic singularity at zero. -/
theorem exists_rootLog_norm_bound_at_zero {d M : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, d ≤ |z.im| → ‖z‖ ≤ M →
      ∀ u : ℝ, 0 < u → u ≤ 1 →
        ‖Complex.log (1-z^2/(u:ℂ)^2)‖ ≤ C*(1+|Real.log u|) := by
  let A := 2*|Real.log d|+Real.log (1+M^2)+Real.pi
  have hLM : 0 ≤ Real.log (1+M^2) := Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg M))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A+2,by linarith,?_⟩
  intro z hzd hzM u hu hu1
  have hM : 0 ≤ M := (norm_nonneg z).trans hzM
  have him : z.im ≠ 0 := by intro he; rw [he,abs_zero] at hzd; linarith
  have harg := rootLogArgument_mem_slitPlane him hu
  have hnormp : 0 < ‖1-z^2/(u:ℂ)^2‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero harg)
  have hn : ‖1-z^2/(u:ℂ)^2‖ ≤ (1+M^2)/u^2 := by
    calc
      _ ≤ 1+‖z‖^2/u^2 := by
        have hh := norm_sub_le (1:ℂ) (z^2/(u:ℂ)^2)
        simpa only [norm_one,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu] using hh
      _ = (u^2+‖z‖^2)/u^2 := by field_simp
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg u)
        have hu2 := pow_le_pow_left₀ hu.le hu1 2
        have hz2 := pow_le_pow_left₀ (norm_nonneg z) hzM 2
        simp only [one_pow] at hu2
        linarith
  have hupper := Real.log_le_log hnormp hn
  rw [Real.log_div (by positivity : 1+M^2 ≠ 0) (pow_ne_zero 2 hu.ne'),Real.log_pow] at hupper
  have hlower := rootLogReal_head_lower hd hu hu1 hzd
  simp only [Real.log_one,add_zero,rootLogReal,Complex.log_re] at hlower
  have hlogu : Real.log u ≤ 0 := Real.log_nonpos hu.le hu1
  have hre : |(Complex.log (1-z^2/(u:ℂ)^2)).re| ≤
      2*|Real.log d|+Real.log (1+M^2)+2*|Real.log u| := by
    rw [Complex.log_re,abs_of_nonpos hlogu]
    apply abs_le.mpr
    constructor <;> nlinarith [abs_nonneg (Real.log d)]
  have himag : |(Complex.log (1-z^2/(u:ℂ)^2)).im| ≤ Real.pi := by
    simpa only [Complex.log_im] using Complex.abs_arg_le_pi (1-z^2/(u:ℂ)^2)
  have hh := (Complex.norm_le_abs_re_add_abs_im (Complex.log (1-z^2/(u:ℂ)^2))).trans (add_le_add hre himag)
  dsimp only [A] at *
  nlinarith [mul_nonneg hA (abs_nonneg (Real.log u))]

/-- The full complex logarithm has a uniform inverse-square far tail. -/
theorem rootLog_norm_bound_at_infinity {M u : ℝ} (_hM : 0 ≤ M) (hu : 0 < u)
    {z : ℂ} (hz : ‖z‖ ≤ M) (huM : 2*M ≤ u) :
    ‖Complex.log (1-z^2/(u:ℂ)^2)‖ ≤ 2*M^2*u⁻¹^2 := by
  have hsmall : ‖-(z^2/(u:ℂ)^2)‖ ≤ 1/2 := by
    rw [norm_neg,norm_div,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu]
    apply (div_le_iff₀ (sq_pos_of_pos hu)).2
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 2*‖z‖) ((mul_le_mul_of_nonneg_left hz (by norm_num)).trans huM) 2
    nlinarith
  have hh := Complex.norm_log_one_add_half_le_self hsmall
  have he : 1+ -(z^2/(u:ℂ)^2) = 1-z^2/(u:ℂ)^2 := by ring
  rw [he] at hh
  simp only [norm_neg,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu] at hh
  have hm := pow_le_pow_left₀ (norm_nonneg z) hz 2
  rw [inv_pow]
  simp only [div_eq_mul_inv] at hh ⊢
  have hi : 0 ≤ (u^2)⁻¹ := inv_nonneg.mpr (sq_nonneg u)
  nlinarith [mul_le_mul_of_nonneg_right hm hi]

/-- The zero end of the actual empirical complex logarithmic integral is
uniformly small, with precisely the source's `δ^q(1+|log δ|)` rate. -/
theorem PowerCounting.eventually_lintegral_rootLog_norm_at_zero
    {a : ℕ → ℝ} {q c d M : ℝ} (h : PowerCounting a q c) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop, ∀ z : ℂ, d ≤ |z.im| → ‖z‖ ≤ M →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        (∫⁻ u in Ioc 0 δ, ENNReal.ofReal ‖Complex.log (1-z^2/(u:ℂ)^2)‖
          ∂empiricalPositiveRootMeasure a T) ≤ ENNReal.ofReal (C*δ^q*(1+|Real.log δ|)) := by
  obtain ⟨A,hA,hb⟩ := exists_rootLog_norm_bound_at_zero (M := M) hd
  obtain ⟨D,hD,ht⟩ := h.eventually_empiricalPositiveRootMeasure_logarithmic_tail_le
  refine ⟨A*D,mul_pos hA hD,?_⟩
  filter_upwards [ht] with T hT z hzd hzM δ hδ hδ1
  calc
    _ ≤ ∫⁻ u in Ioc 0 δ, ENNReal.ofReal (A*(1+|Real.log u|)) ∂empiricalPositiveRootMeasure a T :=
      setLIntegral_mono' measurableSet_Ioc (fun u hu => ENNReal.ofReal_le_ofReal (hb z hzd hzM u hu.1 (hu.2.trans hδ1)))
    _ = ENNReal.ofReal A * ∫⁻ u in Ioc 0 δ, ENNReal.ofReal (1+|Real.log u|) ∂empiricalPositiveRootMeasure a T := by
      simp only [ENNReal.ofReal_mul hA.le]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal (D*δ^q*(1+|Real.log δ|)) := mul_le_mul' le_rfl (hT δ hδ hδ1)
    _ = _ := by rw [←ENNReal.ofReal_mul hA.le]; congr 1; ring

/-- The infinity end of the actual empirical complex logarithmic integral
is uniformly small on bounded sets, with the exact `R^(q-2)` rate. -/
theorem PowerCounting.eventually_lintegral_rootLog_norm_at_infinity
    {a : ℕ → ℝ} {q c M : ℝ} (h : PowerCounting a q c) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop, ∀ z : ℂ, ‖z‖ ≤ M →
      ∀ R : ℝ, 0 < R → 2*M ≤ R →
        (∫⁻ u in Ici R, ENNReal.ofReal ‖Complex.log (1-z^2/(u:ℂ)^2)‖
          ∂empiricalPositiveRootMeasure a T) ≤ ENNReal.ofReal (C*R^(q-2)) := by
  obtain ⟨D,hD,ht⟩ := h.eventually_empiricalPositiveRootMeasure_inverseSquare_tail_le
  refine ⟨2*M^2*D,by positivity,?_⟩
  filter_upwards [ht] with T hT z hzM R hR hRM
  calc
    _ ≤ ∫⁻ u in Ici R, ENNReal.ofReal (2*M^2*(u⁻¹^2)) ∂empiricalPositiveRootMeasure a T :=
      setLIntegral_mono' measurableSet_Ici (fun u hu => ENNReal.ofReal_le_ofReal
        (rootLog_norm_bound_at_infinity hM.le (hR.trans_le hu) hzM (hRM.trans hu)))
    _ = ENNReal.ofReal (2*M^2) * ∫⁻ u in Ici R, ENNReal.ofReal (u⁻¹^2) ∂empiricalPositiveRootMeasure a T := by
      simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ 2*M^2)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (2*M^2) * ENNReal.ofReal (D*R^(q-2)) := mul_le_mul' le_rfl (hT R hR)
    _ = _ := by rw [←ENNReal.ofReal_mul (by positivity : 0 ≤ 2*M^2)]; congr 1; ring

/-- The actual complex logarithmic integrand is integrable against the
empirical root measure whenever its normalizing index is positive. -/
theorem PowerCounting.integrable_empiricalPositiveRootMeasure_rootLog
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) {T : ℝ}
    (hn : 0 < criticalIndex a T) (z : ℂ) :
    Integrable (fun u : ℝ => Complex.log (1-z^2/(u:ℂ)^2)) (empiricalPositiveRootMeasure a T) := by
  have hs := summable_reciprocalRootLogSeries (h.summable_inverseSquare_rescaledRoots T) z
  have hi : Integrable (fun u : ℝ => Complex.log (1-z^2/(u:ℂ)^2)) (Measure.sum
      (fun j : ℕ => Measure.dirac (a (j+1)/relaxationLength a T))) := by
    simpa only [one_smul,ENNReal.toReal_one,one_mul] using
      (integrable_sum_dirac (f := fun u : ℝ => Complex.log (1-z^2/(u:ℂ)^2))
        (x := fun j : ℕ => a (j+1)/relaxationLength a T) (c := fun _ => 1)
        (fun _ => by norm_num) (by simpa only [ENNReal.toReal_one,one_mul] using hs.norm))
  apply hi.smul_measure
  simp only [ne_eq,ENNReal.inv_eq_top,Nat.cast_eq_zero]
  exact ne_of_gt hn

private theorem norm_integral_le_of_lintegral_norm_le {μ : Measure ℝ} {f : ℝ → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hb : (∫⁻ u, ENNReal.ofReal ‖f u‖ ∂μ) ≤ ENNReal.ofReal B) :
    ‖∫ u, f u ∂μ‖ ≤ B := by
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal hB] at hh
  exact (norm_integral_le_lintegral_norm f).trans hh

/-- The actual full complex root integral is uniformly approximated by
its compact truncation, with the exact zero and infinity errors of Lemma 7.5. -/
theorem PowerCounting.eventually_rootLog_integral_truncation_error
    {a : ℕ → ℝ} {q c d M : ℝ} (h : PowerCounting a q c) (hd : 0 < d) (hM : 0 < M) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ T in atTop, ∀ z : ℂ, d ≤ |z.im| → ‖z‖ ≤ M →
      ∀ δ R : ℝ, 0 < δ → δ ≤ 1 → 2*M ≤ R → δ < R →
        ‖(∫ u, Complex.log (1-z^2/(u:ℂ)^2) ∂empiricalPositiveRootMeasure a T)-
          ∫ u in Ioc δ R, Complex.log (1-z^2/(u:ℂ)^2) ∂empiricalPositiveRootMeasure a T‖ ≤
          C*δ^q*(1+|Real.log δ|)+D*R^(q-2) := by
  obtain ⟨C,hC,hzero⟩ := h.eventually_lintegral_rootLog_norm_at_zero (M := M) hd
  obtain ⟨D,hD,htail⟩ := h.eventually_lintegral_rootLog_norm_at_infinity hM
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [hzero,htail,h.eventually_relaxationLength_bounds] with T hzT htT hT z hzd hzM δ R hδ hδ1 hRM hδR
  have hR : 0 < R := hδ.trans hδR
  have hL : 0 < relaxationLength a T := (h.1.1 _ hT.2.1).trans_le hT.2.2.1
  have hi := h.integrable_empiricalPositiveRootMeasure_rootLog hT.2.1 z
  have hlo := norm_integral_le_of_lintegral_norm_le (by positivity : 0 ≤ C*δ^q*(1+|Real.log δ|))
    (hzT z hzd hzM δ hδ hδ1)
  have hlt : (∫⁻ u in Ioi R, ENNReal.ofReal ‖Complex.log (1-z^2/(u:ℂ)^2)‖ ∂empiricalPositiveRootMeasure a T) ≤
      ENNReal.ofReal (D*R^(q-2)) :=
    (lintegral_mono_set Ioi_subset_Ici_self).trans (htT z hzM R hR hRM)
  have hhi := norm_integral_le_of_lintegral_norm_le (by positivity : 0 ≤ D*R^(q-2)) hlt
  have hwhole : (∫ u, Complex.log (1-z^2/(u:ℂ)^2) ∂empiricalPositiveRootMeasure a T) =
      ∫ u in Ioi 0, Complex.log (1-z^2/(u:ℂ)^2) ∂empiricalPositiveRootMeasure a T := by
    apply integral_eq_setIntegral
    rw [ae_iff]
    convert (empiricalPositiveRootMeasure_Iic_zero h.1 hL) using 1
    congr 1
    ext u
    simp
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (a := (0:ℝ)) (b := δ)) (hi.intervalIntegrable (a := δ) (b := R))
  rw [intervalIntegral.integral_of_le hδ.le,intervalIntegral.integral_of_le hδR.le,
    intervalIntegral.integral_of_le hR.le] at ha
  have hb := intervalIntegral.integral_interval_add_Ioi
    (hi.integrableOn (s := Ioi (0:ℝ))) (hi.integrableOn (s := Ioi R))
  rw [intervalIntegral.integral_of_le hR.le,←hwhole] at hb
  have he : (∫ u, Complex.log (1-z^2/(u:ℂ)^2) ∂empiricalPositiveRootMeasure a T)-
      ∫ u in Ioc δ R, Complex.log (1-z^2/(u:ℂ)^2) ∂empiricalPositiveRootMeasure a T =
      (∫ u in Ioc 0 δ, Complex.log (1-z^2/(u:ℂ)^2) ∂empiricalPositiveRootMeasure a T)+
        ∫ u in Ioi R, Complex.log (1-z^2/(u:ℂ)^2) ∂empiricalPositiveRootMeasure a T := by
    linear_combination -hb-ha
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add hlo hhi)

/-- Every compact off-real parameter set has the separation and boundedness
needed by the two uniform logarithmic tail estimates. -/
theorem exists_compact_offReal_log_bounds {K : Set ℂ} (hK : IsCompact K)
    (hreal : ∀ z ∈ K, z.im ≠ 0) :
    ∃ d M : ℝ, 0 < d ∧ 0 < M ∧ ∀ z ∈ K, d ≤ |z.im| ∧ ‖z‖ ≤ M := by
  by_cases hne : K.Nonempty
  · obtain ⟨z₀,hz₀,hmin⟩ := hK.exists_isMinOn hne (Complex.continuous_im.abs.continuousOn)
    obtain ⟨z₁,hz₁,hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
    refine ⟨|z₀.im|,‖z₁‖+1,abs_pos.mpr (hreal z₀ hz₀),by positivity,?_⟩
    intro z hz
    exact ⟨hmin hz,(hmax hz).trans (by linarith)⟩
  · refine ⟨1,1,by norm_num,by norm_num,?_⟩
    intro z hz
    exact False.elim (hne ⟨z,hz⟩)

/-- The compact off-real version of the complete uniform truncation bound. -/
theorem PowerCounting.eventually_rootLog_integral_truncation_error_on_compact
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) {K : Set ℂ}
    (hK : IsCompact K) (hreal : ∀ z ∈ K, z.im ≠ 0) :
    ∃ M C D : ℝ, 0 < M ∧ 0 < C ∧ 0 < D ∧ ∀ᶠ T in atTop, ∀ z ∈ K,
      ∀ δ R : ℝ, 0 < δ → δ ≤ 1 → 2*M ≤ R → δ < R →
        ‖(∫ u, Complex.log (1-z^2/(u:ℂ)^2) ∂empiricalPositiveRootMeasure a T)-
          ∫ u in Ioc δ R, Complex.log (1-z^2/(u:ℂ)^2) ∂empiricalPositiveRootMeasure a T‖ ≤
          C*δ^q*(1+|Real.log δ|)+D*R^(q-2) := by
  obtain ⟨d,M,hd,hM,hKM⟩ := exists_compact_offReal_log_bounds hK hreal
  obtain ⟨C,D,hC,hD,hb⟩ := h.eventually_rootLog_integral_truncation_error hd hM
  refine ⟨M,C,D,hM,hC,hD,?_⟩
  filter_upwards [hb] with T hT z hz
  exact hT z (hKM z hz).1 (hKM z hz).2

/-- The exact zero-error rate in Lemma 7.5 tends to zero for every `q>0`. -/
theorem tendsto_logarithmic_zero_error {q C : ℝ} (hq : 0 < q) :
    Tendsto (fun δ : ℝ => C*δ^q*(1+|Real.log δ|)) (𝓝[>] 0) (𝓝 0) := by
  have hp : Tendsto (fun δ : ℝ => δ^q) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hq.ne'] using
      ((Real.continuous_rpow_const hq.le).tendsto 0).mono_left nhdsWithin_le_nhds
  have hh := (tendsto_log_mul_rpow_nhdsGT_zero hq).abs
  simp only [abs_zero] at hh
  have hprod : Tendsto (fun δ : ℝ => δ^q*|Real.log δ|) (𝓝[>] 0) (𝓝 0) := by
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hδ.le _)]
    ring
  convert (hp.add hprod).const_mul C using 1
  · funext δ
    ring
  · simp

/-- A compact off-real set has uniformly negligible complex zero/infinity
ends. The cutoffs are chosen before the time and spatial parameters. -/
theorem PowerCounting.exists_rootLog_integral_uniform_truncation
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) {K : Set ℂ}
    (hK : IsCompact K) (hreal : ∀ z ∈ K, z.im ≠ 0) :
    ∀ ε : ℝ, 0 < ε → ∃ δ R : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ < R ∧
      ∀ᶠ T in atTop, ∀ z ∈ K,
        ‖(∫ u, Complex.log (1-z^2/(u:ℂ)^2) ∂empiricalPositiveRootMeasure a T)-
          ∫ u in Ioc δ R, Complex.log (1-z^2/(u:ℂ)^2) ∂empiricalPositiveRootMeasure a T‖ < ε := by
  obtain ⟨M,C,D,hM,hC,hD,hb⟩ := h.eventually_rootLog_integral_truncation_error_on_compact hK hreal
  intro ε hε
  have he2 : 0 < ε/2 := half_pos hε
  have he := (tendsto_logarithmic_zero_error (C := C) h.2.1).eventually_lt_const he2
  have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 (0:ℝ)) := nhdsWithin_le_nhds
  have hδ1 := hid.eventually_lt_const (by norm_num : (0:ℝ)<1)
  have hchoose : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      0 < δ ∧ δ < 1 ∧ C*δ^q*(1+|Real.log δ|) < ε/2 := by
    filter_upwards [self_mem_nhdsWithin,hδ1,he] with δ hδ hδ1 he
    exact ⟨hδ,hδ1,he⟩
  obtain ⟨δ,hδ,hδ1,he⟩ := hchoose.exists
  have ht : Tendsto (fun R : ℝ => D*R^(q-2)) atTop (𝓝 0) := by
    simpa only [neg_sub,mul_zero] using (tendsto_rpow_neg_atTop (sub_pos.mpr h.2.2.1)).const_mul D
  obtain ⟨R,htR,hRM⟩ := ((ht.eventually_lt_const he2).and (eventually_gt_atTop (max (2*M) 1))).exists
  have hR1 : 1 < R := (le_max_right _ _).trans_lt hRM
  have hδR : δ < R := hδ1.trans hR1
  refine ⟨δ,R,hδ,hδ1.le,hδR,?_⟩
  filter_upwards [hb] with T hT z hz
  have hh := hT z hz δ R hδ hδ1.le ((le_max_left _ _).trans hRM.le) hδR
  linarith only [hh,he,htR]

/-- The exact retained central logarithm in (7.13) vanishes uniformly on
compact off-real sets, as asserted in the source after the tail gluing. -/
theorem PowerCounting.tendstoUniformlyOn_centralLog
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool) {K : Set ℂ}
    (hK : IsCompact K) (hreal : ∀ z ∈ K, z.im ≠ 0) :
    TendstoUniformlyOn (fun T z => ((if ε then (1:ℂ) else 0)*Complex.log z)/(criticalIndex a T:ℂ))
      (fun _ => (0:ℂ)) atTop K := by
  by_cases hne : K.Nonempty
  · have hc : ContinuousOn (fun z : ℂ => ‖Complex.log z‖) K := by
      intro z hz
      exact ((Complex.differentiableAt_log (by rw [Complex.mem_slitPlane_iff]; exact Or.inr (hreal z hz))).continuousAt).norm.continuousWithinAt
    obtain ⟨z₀,hz₀,hmax⟩ := hK.exists_isMaxOn hne hc
    let M := ‖Complex.log z₀‖+1
    have hM : 0 < M := by dsimp [M]; positivity
    have hn : Tendsto (fun T : ℝ => M*(criticalIndex a T:ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero,Function.comp_def] using
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp h.criticalIndex_tendsto_atTop)).const_mul M
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [hn.eventually_lt_const hη] with T hT z hz
    rw [dist_zero_left,norm_div]
    have hbound : ‖(if ε then (1:ℂ) else 0)*Complex.log z‖ ≤ M := by
      have hh : ‖Complex.log z‖ ≤ M := (hmax hz).trans (by dsimp [M]; linarith)
      cases ε
      · simpa using hM.le
      · simpa using hh
    have hden : ‖(criticalIndex a T:ℂ)‖ = (criticalIndex a T:ℝ) := by simp
    rw [hden]
    exact (div_le_div_of_nonneg_right hbound (Nat.cast_nonneg _)).trans_lt
      (by simpa only [div_eq_mul_inv] using hT)
  · rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    exact Eventually.of_forall (fun T z hz => False.elim (hne ⟨z,hz⟩))

/-- The full complex empirical integral is exactly the normalized literal
logarithmic root series in (7.13), rather than a surrogate phase. -/
theorem integral_empiricalPositiveRootMeasure_rootLog (a : ℕ → ℝ) (T : ℝ) (z : ℂ) :
    (∫ u : ℝ, Complex.log (1-z^2/(u:ℂ)^2) ∂empiricalPositiveRootMeasure a T) =
      reciprocalRootLogSeries (fun j => a (j+1)/relaxationLength a T) z/(criticalIndex a T:ℂ) := by
  have he : (∫ u : ℝ, Complex.log (1-z^2/(u:ℂ)^2) ∂Measure.sum
      (fun j : ℕ => Measure.dirac (a (j+1)/relaxationLength a T))) =
      reciprocalRootLogSeries (fun j => a (j+1)/relaxationLength a T) z := by
    simpa only [one_smul,ENNReal.toReal_one,one_smul,reciprocalRootLogSeries] using
      (integral_sum_dirac (f := fun u : ℝ => Complex.log (1-z^2/(u:ℂ)^2))
        (x := fun j : ℕ => a (j+1)/relaxationLength a T) (c := fun _ => 1) (fun _ => by norm_num))
  unfold empiricalPositiveRootMeasure
  rw [integral_smul_measure,he]
  simp only [ENNReal.toReal_inv,ENNReal.toReal_natCast,Complex.real_smul,
    Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_mul_inv]
  ring

/-- A precise local approximation to the actual logarithmic phase: its
retained central factor and both ends can be removed uniformly on any
compact off-real set, leaving only the compact empirical root integral. -/
theorem PowerCounting.exists_relaxationLogPart_uniform_truncation
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool) {K : Set ℂ}
    (hK : IsCompact K) (hreal : ∀ z ∈ K, z.im ≠ 0) :
    ∀ η : ℝ, 0 < η → ∃ δ R : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ < R ∧
      ∀ᶠ T in atTop, ∀ z ∈ K,
        ‖relaxationLogPart a ε T z-
          ∫ u in Ioc δ R, Complex.log (1-z^2/(u:ℂ)^2) ∂empiricalPositiveRootMeasure a T‖ < η := by
  intro η hη
  have he2 : 0 < η/2 := half_pos hη
  obtain ⟨δ,R,hδ,hδ1,hδR,hb⟩ := h.exists_rootLog_integral_uniform_truncation hK hreal (η/2) he2
  have hc := Metric.tendstoUniformlyOn_iff.mp (h.tendstoUniformlyOn_centralLog ε hK hreal) (η/2) he2
  refine ⟨δ,R,hδ,hδ1,hδR,?_⟩
  filter_upwards [hb,hc] with T hT hcT z hz
  have hr := hT z hz
  rw [integral_empiricalPositiveRootMeasure_rootLog] at hr
  have hcentral := hcT z hz
  rw [dist_zero_left] at hcentral
  have he : relaxationLogPart a ε T z-
      ∫ u in Ioc δ R, Complex.log (1-z^2/(u:ℂ)^2) ∂empiricalPositiveRootMeasure a T =
      ((if ε then (1:ℂ) else 0)*Complex.log z)/(criticalIndex a T:ℂ)+
        (reciprocalRootLogSeries (fun j => a (j+1)/relaxationLength a T) z/(criticalIndex a T:ℂ)-
          ∫ u in Ioc δ R, Complex.log (1-z^2/(u:ℂ)^2) ∂empiricalPositiveRootMeasure a T) := by
    unfold relaxationLogPart relaxationLogPhase
    ring
  rw [he]
  exact (norm_add_le _ _).trans_lt (by linarith only [hr,hcentral])

end InfiniteDyson
