module

public import MatrixBMDrift.Section5DegenerateBoundary
public import MatrixBMDrift.ScaleSpeedFlux
public import MatrixBMDrift.DiffusionEigenfunction

/-! Positive finite entrance values follow from the scale-flux identity
and the finite entrance quadrature. They are insensitive to the assigned
value of an interior eigenfunction outside its state interval. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Filter Set MeasureTheory
open InterlacingDiffusions
open scoped ENNReal NNReal Topology

namespace MatrixBMDrift

private theorem entrance_speed_moment_real {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (he : EntranceZeroNaturalInfinity a b) (r : ℝ) :
    (degenerateSpeedMass a b r).toReal = ∫ y in Ioo 0 r, speedDensity a b y := by
  have hm := speedDensity_continuousOn isOpen_Ioi ordConnected_Ioi zero_lt_one
    R.diffusion.continuousOn R.drift (fun x hx => (R.positive x hx).ne')
  have hm0 (x : ℝ) (hx : 0 < x) : 0 ≤ speedDensity a b x :=
    inv_nonneg.mpr (mul_nonneg (R.positive x hx).le (scaleDensity_pos a b x).le)
  have hi := endpointIntegral_left_integrableOn hm hm0 (fun x _ => scaleDensity_pos a b x) he.2.1 r
  have hp : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) r)] speedDensity a b :=
    (ae_restrict_mem measurableSet_Ioo).mono fun x hx => hm0 x hx.1
  rw [degenerateSpeedMass_eq, ← ofReal_integral_eq_lintegral_ofReal hi hp,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hp)]

/-- A positive increasing eigenfunction on an entrance half-line has
a finite strictly positive right limit at zero. -/
theorem entrance_eigenfunction_tendsto_pos {a b f : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (he : EntranceZeroNaturalInfinity a b)
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hpos : ∀ y > 0, 0 < f y)
    (hmono : MonotoneOn f (Ioi 0)) {rate : ℝ} (hrate : 0 ≤ rate)
    (hL : ∀ y > 0, diffusionGenerator a b f y = rate * f y) :
    ∃ c : ℝ, 0 < c ∧ Tendsto f (𝓝[>] 0) (𝓝 c) := by
  let H (y : ℝ) := (degenerateSpeedMass a b y * degenerateScale a b y).toReal
  have hH : IntegrableOn H (Ioo 0 1) :=
    integrable_toReal_of_lintegral_ne_top
      (((degenerateSpeedMass_mono a b).measurable.mul (measurable_degenerateScale R)).aemeasurable)
      (degenerateEntranceMass_lt_top R he 1).ne
  have hH0 (y : ℝ) : 0 ≤ H y := ENNReal.toReal_nonneg
  have hHval (y : ℝ) (hy : 0 < y) :
      H y = scaleDensity a b y * ∫ z in Ioo 0 y, speedDensity a b z := by
    unfold H
    rw [ENNReal.toReal_mul, entrance_speed_moment_real R he,
      degenerateScale_of_pos a b hy, ENNReal.toReal_ofReal (scaleDensity_pos a b y).le,mul_comm]
  have hb : wideDrift a b (fun _ => 1) = b := by
    funext y
    simp [wideDrift]
  have hflux (y : ℝ) (hy : 0 < y) :
      rate * (∫ z in Ioo 0 y, f z * speedDensity a b z) =
        deriv f y / scaleDensity a b y := by
    have hg := (entrance_eigenfunctionRatio_integral R.diffusion.continuousOn R.drift R.positive
      hf (v := fun _ => 1) contDiffOn_const hpos (fun _ _ => zero_lt_one)
      hmono monotoneOn_const hrate (show 0 ≤ (0 : ℝ) by norm_num) hL
      (fun z _ => by simp [diffusionGenerator,iteratedDeriv_const]) he hy).2.2
    simpa only [div_one, sub_zero,eigenfunctionRatioFlux,hb] using hg
  have hlog (y : ℝ) (hy : 0 < y) :
      HasDerivAt (fun z => Real.log (f z)) (deriv f y / f y) y :=
    ((hf.differentiableOn (by norm_num) y hy).differentiableAt (Ioi_mem_nhds hy)).hasDerivAt.log
      (hpos y hy).ne'
  have hlogle (y : ℝ) (hy : 0 < y) : deriv f y / f y ≤ rate * H y := by
    have hm := speedDensity_continuousOn isOpen_Ioi ordConnected_Ioi zero_lt_one
      R.diffusion.continuousOn R.drift (fun x hx => (R.positive x hx).ne')
    have hm0 (z : ℝ) (hz : 0 < z) : 0 ≤ speedDensity a b z :=
      inv_nonneg.mpr (mul_nonneg (R.positive z hz).le (scaleDensity_pos a b z).le)
    have hi := endpointIntegral_left_integrableOn hm hm0 (fun z _ => scaleDensity_pos a b z) he.2.1 y
    have hfib : IntegrableOn (fun z => f z * speedDensity a b z) (Ioo 0 y) := by
      apply hi.bdd_mul ((hf.continuousOn.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      rw [Real.norm_eq_abs,abs_of_pos (hpos z hz.1)]
      exact hmono hz.1 hy hz.2.le
    have hmon : (∫ z in Ioo 0 y, f z * speedDensity a b z) ≤
        f y * ∫ z in Ioo 0 y, speedDensity a b z := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hfib (hi.const_mul _) measurableSet_Ioo fun z hz =>
        mul_le_mul_of_nonneg_right (hmono hz.1 hy hz.2.le) (hm0 z hz.1)
    have hf_eq : deriv f y = scaleDensity a b y * (rate * ∫ z in Ioo 0 y, f z * speedDensity a b z) := by
      rw [hflux y hy,mul_div_cancel₀ _ (scaleDensity_pos a b y).ne']
    rw [hf_eq,hHval y hy]
    apply (div_le_iff₀ (hpos y hy)).mpr
    calc
      _ ≤ scaleDensity a b y * (rate * (f y * ∫ z in Ioo 0 y, speedDensity a b z)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmon hrate) (scaleDensity_pos a b y).le
      _ = _ := by ring
  let C : ℝ := ∫ z in Ioo (0 : ℝ) 1, rate * H z
  have hmin (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) :
      Real.exp (Real.log (f 1) - C) ≤ f x := by
    have hi1 : IntervalIntegrable (fun y => deriv f y / f y) volume x 1 :=
      (((hf.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).div hf.continuousOn (fun y hy =>
        (hpos y hy).ne')).mono (fun y hy => hx.trans_le ((uIcc_of_le hx1 ▸ hy).1))).intervalIntegrable
    have hi2 : IntervalIntegrable (fun y => rate * H y) volume x 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hx1).mpr
        ((show IntegrableOn (fun y => rate * H y) (Ioo (0 : ℝ) 1) volume from hH.const_mul rate).mono_set
          (fun y hy => ⟨hx.trans hy.1,hy.2⟩))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy => hlog y (hx.trans_le ((uIcc_of_le hx1 ▸ hy).1))) hi1
    have hcompare := intervalIntegral.integral_mono_on hx1 hi1 hi2
      (fun y hy => hlogle y (hx.trans_le hy.1))
    have hC : (∫ y in x..1, rate * H y) ≤ C := by
      rw [intervalIntegral.integral_of_le hx1,integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_set (hH.const_mul rate)
        (ae_of_all _ fun y => mul_nonneg hrate (hH0 y))
        (Eventually.of_forall fun _ hy => ⟨hx.trans hy.1,hy.2⟩)
    rw [hftc] at hcompare
    rw [← Real.exp_log (hpos x hx)]
    apply Real.exp_le_exp.mpr
    linarith [hcompare.trans hC]
  have hlower : ∀ x > 0, Real.exp (Real.log (f 1) - C) ≤ f x := by
    intro x hx
    by_cases hx1 : x ≤ 1
    · exact hmin x hx hx1
    · exact (hmin 1 zero_lt_one le_rfl).trans (hmono zero_lt_one hx (le_of_not_ge hx1))
  have hBound : Real.exp (Real.log (f 1) - C) ∈ lowerBounds (f '' Ioi (0 : ℝ)) := by
    rintro _ ⟨x,hx,rfl⟩
    exact hlower x hx
  have hB : BddBelow (f '' Ioi (0 : ℝ)) := ⟨_,hBound⟩
  have hne : (f '' Ioi (0 : ℝ)).Nonempty := (nonempty_Ioi.image f)
  refine ⟨sInf (f '' Ioi (0 : ℝ)),?_,hmono.tendsto_nhdsGT hB⟩
  exact (Real.exp_pos _).trans_le (le_csInf hne hBound)

/-- The genuine boundary value of every nonnegative-rate eigenfunction of
the supplied scalar diffusion is finite and strictly positive. -/
theorem DiffusionFamily.HasSmoothCoefficients.entrance_eigenfunction_tendsto_pos
    {D : DiffusionFamily} (hD : D.HasSmoothCoefficients) (hI : D.interval = Ioi 0)
    (he : EntranceZeroNaturalInfinity D.a D.b) (rate : ℝ) (hrate : 0 ≤ rate)
    (h : D.IsAdmissibleAt rate) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (D.eigenfunction rate) (𝓝[>] 0) (𝓝 c) := by
  have hfg := h.eigenfunction_smooth_generator_on hrate isOpen_Ioi hI.ge
  have R : ScalarDiffusionRegularOn D.a D.b (Ioi 0) :=
    ⟨isOpen_Ioi,ordConnected_Ioi,hI ▸ hD.2.1.of_le (by simp),
      hI ▸ hD.2.2.2,hI ▸ hD.2.2.1.continuousOn⟩
  exact MatrixBMDrift.entrance_eigenfunction_tendsto_pos R he hfg.1
    (fun x hx => h.2.2.1 x (hI ▸ hx)) (hI ▸ h.eigenfunction_monotoneOn hrate) hrate hfg.2

/-- Every ratio used by the adjacent-level transfers has a finite positive
entrance limit. The result does not impose a normalization on the family. -/
theorem DiffusionFamily.HasSmoothCoefficients.entrance_eigenfunctionRatio_tendsto_pos
    {D : DiffusionFamily} (hD : D.HasSmoothCoefficients) (hI : D.interval = Ioi 0)
    (he : EntranceZeroNaturalInfinity D.a D.b) (rate θ : ℝ) (hrate : 0 ≤ rate) (hθ : 0 ≤ θ)
    (hrD : D.IsAdmissibleAt rate) (hθD : D.IsAdmissibleAt θ) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun y => D.eigenfunction rate y / D.eigenfunction θ y)
      (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨a,ha,haL⟩ := hD.entrance_eigenfunction_tendsto_pos hI he rate hrate hrD
  obtain ⟨b,hb,hbL⟩ := hD.entrance_eigenfunction_tendsto_pos hI he θ hθ hθD
  exact ⟨a/b,div_pos ha hb,haL.div hbL hb.ne'⟩

/-- The signed ratio derivative is integrable down to the entrance point.
Its exact threshold integral uses the actual positive boundary value. -/
theorem DiffusionFamily.HasSmoothCoefficients.entrance_eigenfunctionRatio_deriv_integral
    {D : DiffusionFamily} (hD : D.HasSmoothCoefficients) (hI : D.interval = Ioi 0)
    (he : EntranceZeroNaturalInfinity D.a D.b) (rate θ : ℝ) (hr : 0 ≤ rate) (hrθ : rate ≤ θ)
    (hrD : D.IsAdmissibleAt rate) (hθD : D.IsAdmissibleAt θ) :
    let q := fun y => D.eigenfunction rate y / D.eigenfunction θ y
    ∃ c : ℝ, 0 < c ∧ Tendsto q (𝓝[>] 0) (𝓝 c) ∧
      ∀ y > 0, IntegrableOn (deriv q) (Ioo 0 y) ∧ (∫ z in Ioo 0 y, deriv q z) = q y - c := by
  dsimp only
  let q (y : ℝ) := D.eigenfunction rate y / D.eigenfunction θ y
  classical
  have hθ := hr.trans hrθ
  obtain ⟨c,hc,hcLim⟩ := hD.entrance_eigenfunctionRatio_tendsto_pos hI he rate θ hr hθ hrD hθD
  obtain ⟨hu,huL⟩ := hrD.eigenfunction_smooth_generator_on hr isOpen_Ioi hI.ge
  obtain ⟨hv,hvL⟩ := hθD.eigenfunction_smooth_generator_on hθ isOpen_Ioi hI.ge
  have hv0 (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) : D.eigenfunction θ y ≠ 0 :=
    (hθD.2.2.1 y (hI ▸ hy)).ne'
  have hq : ContDiffOn ℝ 2 q (Ioi 0) := hu.div hv hv0
  have hqD (z : ℝ) (hz : 0 < z) : HasDerivAt q (deriv q z) z :=
    ((hq.differentiableOn (by norm_num) z hz).differentiableAt (Ioi_mem_nhds hz)).hasDerivAt
  have hDle (y : ℝ) (hy : 0 < y) : deriv q y ≤ 0 := by
    have hFlux := (entrance_eigenfunctionRatio_integral
      (hI ▸ hD.2.1.continuousOn) (hI ▸ hD.2.2.1.continuousOn) (hI ▸ hD.2.2.2)
      hu hv (hI ▸ hrD.2.2.1) (hI ▸ hθD.2.2.1)
      (hI ▸ hrD.eigenfunction_monotoneOn hr) (hI ▸ hθD.eigenfunction_monotoneOn hθ)
      hr hθ huL hvL he hy).2.2
    have hI0 : 0 ≤ ∫ z in Ioo 0 y, q z * speedDensity D.a (wideDrift D.a D.b (D.eigenfunction θ)) z := by
      apply setIntegral_nonneg measurableSet_Ioo
      intro z hz
      exact mul_nonneg (div_nonneg (hrD.2.2.1 z (hI ▸ hz.1)).le (hθD.2.2.1 z (hI ▸ hz.1)).le)
        (inv_nonneg.mpr (mul_nonneg (hD.2.2.2 z (hI ▸ hz.1)).le (scaleDensity_pos _ _ _).le))
    have hF0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hrθ) hI0
    rw [hFlux] at hF0
    rw [eigenfunctionRatioFlux,div_le_iff₀ (scaleDensity_pos _ _ _),zero_mul] at hF0
    exact hF0
  have hqA : AntitoneOn q (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0) hq.continuousOn
    · intro z hz
      exact (hqD z (by simpa only [interior_Ioi,mem_Ioi] using hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      exact hDle z (by simpa only [interior_Ioi,mem_Ioi] using hz)
  have hcBound (z : ℝ) (hz : 0 < z) : q z ≤ c := by
    apply ge_of_tendsto hcLim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hz)] with u hu huz
    exact hqA hu hz huz.le
  refine ⟨c,hc,hcLim,fun y hy => ?_⟩
  let g (z : ℝ) := -(Function.update q 0 c z)
  have hg : MonotoneOn g (uIcc (0 : ℝ) y) := by
    rw [uIcc_of_le hy.le]
    intro u hu v hv huv
    by_cases hu0 : u = 0
    · subst u
      by_cases hv0' : v = 0
      · subst v
        rfl
      · have hv' : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hv0')
        simpa only [g,Function.update_self,Function.update_of_ne hv0',neg_le_neg_iff] using hcBound v hv'
    · have hu' : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      have hv' := hu'.trans_le huv
      simpa only [g,Function.update_of_ne hu0,Function.update_of_ne hv'.ne',neg_le_neg_iff] using
        hqA hu' hv' huv
  have hgi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hy.le).mp hg.intervalIntegrable_deriv
  have hqi : IntegrableOn (deriv q) (Ioo 0 y) := by
    apply hgi.neg.congr_fun _ measurableSet_Ioo
    intro z hz
    have heq : g =ᶠ[𝓝 z] fun u => -q u := by
      filter_upwards [Ioi_mem_nhds hz.1] with u hu
      exact congrArg Neg.neg (Function.update_of_ne hu.ne' c q)
    change -(deriv g z) = deriv q z
    rw [heq.deriv_eq]
    change -(deriv (-q) z) = deriv q z
    rw [deriv.neg,neg_neg]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hy
    (fun z hz => hqD z hz.1) ((intervalIntegrable_iff_integrableOn_Ioo_of_le hy.le).mpr hqi)
    hcLim ((hqD y hy).continuousAt.tendsto.mono_left inf_le_left)
  rw [intervalIntegral.integral_of_le hy.le,integral_Ioc_eq_integral_Ioo] at hFTC
  exact ⟨hqi,hFTC⟩

end MatrixBMDrift
