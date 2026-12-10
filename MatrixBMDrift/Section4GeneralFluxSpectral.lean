module

public import MatrixBMDrift.Section4GeneralFluxKernel
public import MatrixBMDrift.Section4GeneralScalarIdentification
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerMixedSiegmund

/-! The scalar killed-dual spectral integral under the general Section 4
hypotheses, using actual Siegmund duality and the canonical joint density. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift
namespace commonTwoLevelAssumptions

variable {n : ℕ} {D : DiffusionFamily} {rate : Row n} {θ : ℝ}
  {dualP : Time → ℝ → ℝ → ℝ} (h : commonTwoLevelAssumptions D rate θ dualP)

include h

/-- The actual killed-dual density is chosen with the literal primal scale
as its dual speed normalization. -/
def scalarDualDensity : Time → ℝ → ℝ → ℝ :=
  actualLifetimeRegularDensity h.scalarDualFamily h.dual_regularOn
    constructedScalarFiltration_null_initial zero_lt_one h.dualScaleFactor_pos

/-- The canonical killed dual with zero values off positive starts and
positive terminal positions. -/
def scalarDualNN : Time → ℝ → ℝ → ℝ≥0∞ :=
  section4ActualKilledNN h.scalarDualFamily h.dual_regularOn
    constructedScalarFiltration_null_initial h.dualScaleFactor_pos

/-- Exact Siegmund duality for the supplied primal transition and the
actual positive killed-dual tail. -/
theorem scalarPrimal_siegmund_Iic_eq_killedDual_Ici {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (t : Time) :
    (D.transitions θ).kernel t x (Iic y) =
      h.scalarDualFamily.realTimeKernel h.dual_regularOn t y (Ici x) := by
  let F := h.scalarPrimalFamily
  let G := h.scalarDualFamily
  let R := h.primal_regularOn
  let xx : Ioi (0 : ℝ) := ⟨x,hx⟩
  let yy : Ioi (0 : ℝ) := ⟨y,hy⟩
  have h1 : (1 : ℝ) ∈ Ioi 0 := zero_lt_one
  have hL := (h.primal_boundary.interlacing_nonregular_bounds R).1
  have hUN := (endpointIntegrals_eq_feller R).2.2.2.trans h.primal_boundary.2.2.2
  have hS := lifetime_absorbed_siegmund_of_lowerSigma_upperN_eq_top F G R h1
    (fun N _ hN => constructedScalarFiltration_null_initial N hN) zero_lt_one h1 hL hUN xx yy t
  have hX : (F.interior xx).absorbedLaw t (Iic (y : EReal)) =
      (D.transitions θ).kernel t x (Iic y) := by
    rw [section4ActualAbsorbed_Iic_eq_killed_of_alive F R xx (h.scalarPrimalFamily_alive xx),
      h.scalarPrimalFamily_kernel xx t]
  have hZ : (G.interior yy).absorbedLaw t (Ici (x : EReal)) =
      h.scalarDualFamily.realTimeKernel h.dual_regularOn t y (Ici x) := by
    rw [section4ActualAbsorbed_Ici_eq_killed_of_zero_endpoint G h.dual_regularOn yy
      (h.scalarDualFamily_finite_endpoint yy) hx]
    exact congrArg (fun μ : Measure ℝ => μ (Ici x))
      (G.realStartKernel_apply_of_mem h.dual_regularOn (y,t) hy).symm
  have hP : (D.transitions θ).kernel t x (Iic y) ≠ ∞ := by
    let _ := (D.transitions θ).isMarkov t
    exact measure_ne_top _ _
  have hK : h.scalarDualFamily.realTimeKernel h.dual_regularOn t y (Ici x) ≠ ∞ := by
    rw [← hZ]
    let _ := (G.interior yy).absorbedLaw_probability t
    exact measure_ne_top _ _
  apply (ENNReal.toReal_eq_toReal_iff' hP hK).mp
  change ((F.interior xx).absorbedLaw t).real (Iic (y : EReal)) =
    ((G.interior yy).absorbedLaw t).real (Ici (x : EReal)) at hS
  simpa only [measureReal_def, hX, hZ] using hS

/-- Speed balance of the actual density, normalized as the literal primal
scale used in the Section 4 determinant. -/
theorem scalarDualDensity_speed_balance {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) {t : Time} (ht : 0 < t) :
    let s := scaleDensity D.a (wideDrift D.a D.b (D.eigenfunction θ))
    h.scalarDualDensity t x y * s x = h.scalarDualDensity t y x * s y := by
  let a := D.a
  let b := wideDrift D.a D.b (D.eigenfunction θ)
  have hD (z : ℝ) (hz : 0 < z) :
      scalarSpeedDensity a (fun z => deriv a z-b z) 1 (1 / (a 1 * 1)) z =
        scaleDensity a b z := by
    simpa only [scalarScaleDensity_one_one] using
      h.primal_regularOn.dual_speedDensity (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one)
        (show z ∈ Ioi (0 : ℝ) from hz) zero_lt_one
  have hs := (actualLifetimeRegularDensity_properties h.scalarDualFamily h.dual_regularOn
    constructedScalarFiltration_null_initial zero_lt_one h.dualScaleFactor_pos ht).2.2.2
      ⟨x,hx⟩ ⟨y,hy⟩
  change scalarSpeedDensity a (fun z => deriv a z-b z) 1 (1 / (a 1 * 1)) x *
      h.scalarDualDensity t x y =
    scalarSpeedDensity a (fun z => deriv a z-b z) 1 (1 / (a 1 * 1)) y *
      h.scalarDualDensity t y x at hs
  rw [hD x hx, hD y hy] at hs
  simpa only [mul_comm] using hs

/-- The canonical actual killed dual has the exact scalar spectral
integral, at every positive start. -/
theorem scalarDualDensity_spectral_integral {r x : ℝ}
    (hr : 0 ≤ r) (hrθ : r < θ) (hrD : D.IsAdmissibleAt r) (hx : 0 < x)
    {t : Time} (ht : 0 < t) :
    let w := dualEigenfunction D.a D.b (D.eigenfunction r) (D.eigenfunction θ)
    let f := fun y => h.scalarDualDensity t x y * w y
    IntegrableOn f (Ioi 0) ∧
      (∫ y in Ioi (0 : ℝ), f y) = Real.exp ((r - θ) * (t : ℝ)) * w x := by
  have hI := h.1
  have hcoef := h.2.1
  have hentrance := h.2.2.2.1
  have hθ : 0 ≤ θ := h.2.2.2.2.1.1
  have hθD := h.2.2.2.2.2.2.1
  let I : Set ℝ := Ioi 0
  let μ : Measure ℝ := volume.restrict I
  let U := D.eigenfunction r
  let V := D.eigenfunction θ
  let q (y : ℝ) := U y / V y
  let scale := scaleDensity D.a (wideDrift D.a D.b V)
  let flux := dualEigenfunction D.a D.b U V
  let m (y : ℝ) := ENNReal.ofReal (I.piecewise scale (fun _ => 0) y)
  let w (y : ℝ) := ENNReal.ofReal (I.piecewise flux (fun _ => 0) y)
  let p := h.scalarDualDensity
  let d := h.scalarDualNN
  let c (s : Time) := ENNReal.ofReal (Real.exp ((r - θ) * (s : ℝ)))
  let P (s : Time) (z : ℝ) := (D.transitions θ).kernel s z
  let markovKernel (s : Time) : IsMarkovKernel ((D.transitions θ).kernel s) :=
    (D.transitions θ).isMarkov s
  let markovProbability (s : Time) (z : ℝ) : IsProbabilityMeasure (P s z) :=
    (inferInstance : IsProbabilityMeasure (((D.transitions θ).kernel s) z))
  obtain ⟨hU,_⟩ := hrD.eigenfunction_smooth_generator_on hr isOpen_Ioi hI.ge
  obtain ⟨hV,_⟩ := hθD.eigenfunction_smooth_generator_on hθ isOpen_Ioi hI.ge
  have hqDiff : ContDiffOn ℝ 1 q I :=
    (hU.of_le (by norm_num)).div (hV.of_le (by norm_num))
      (fun y hy => (hθD.2.2.1 y (hI ▸ hy)).ne')
  have hmC : ContinuousOn scale I := by
    exact scaleDensity_continuousOn isOpen_Ioi ordConnected_Ioi zero_lt_one
      h.primal_regularOn.diffusion.continuousOn h.primal_regularOn.drift
      (fun y hy => (h.primal_regularOn.positive y hy).ne')
  have hflux (y : ℝ) : flux y = (-deriv q y) / scale y := by
    simp only [flux, dualEigenfunction, eigenfunctionRatioFlux, scale, q, neg_div]
  have hflux0 (y : ℝ) (hy : y ∈ I) : 0 ≤ flux y :=
    dualEigenfunction_nonneg hI hcoef hentrance hr hθ hrθ.le hrD hθD hy
  have hfluxC : ContinuousOn flux I := by
    apply ((hqDiff.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).neg.div hmC
      (fun y _ => scaleDensity_ne_zero _ _ _)).congr
    exact fun y _ => hflux y
  have hmMeas : Measurable m :=
    (hmC.measurable_piecewise continuousOn_const measurableSet_Ioi).ennreal_ofReal
  have hwMeas : Measurable w :=
    (hfluxC.measurable_piecewise continuousOn_const measurableSet_Ioi).ennreal_ofReal
  have hmIn (y : ℝ) (hy : y ∈ I) : m y = ENNReal.ofReal (scale y) := by
    change ENNReal.ofReal (I.piecewise scale (fun _ => 0) y) = _
    rw [piecewise_eq_of_mem _ _ _ hy]
  have hwIn (y : ℝ) (hy : y ∈ I) : w y = ENNReal.ofReal (flux y) := by
    change ENNReal.ofReal (I.piecewise flux (fun _ => 0) y) = _
    rw [piecewise_eq_of_mem _ _ _ hy]
  have hP (s : Time) (hs : 0 < s) (z : ℝ) (hz : z ∈ I) : P s z Iᶜ = 0 := by
    have hd := (hθD.2.2.2 z (hI ▸ hz)).2.2.2 s hs
    rw [hI] at hd
    change (D.transitions θ).kernel s z (Ioi (0 : ℝ))ᶜ = 0
    rw [hd.2.2, densityOn, withDensity_apply _ measurableSet_Ioi.compl,
      Measure.restrict_restrict measurableSet_Ioi.compl, compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  have hSpec (s : Time) (hs : 0 < s) (z : ℝ) (hz : z ∈ I) :
      (∫⁻ y, ENNReal.ofReal (q y) ∂P s z) = c s * ENNReal.ofReal (q z) := by
    have he := hrD.ratio_spectral_integral hθD (hI.ge hz) hs
    have h0 : 0 ≤ᵐ[P s z] q := by
      filter_upwards [ae_iff.mpr (hP s hs z hz)] with y hy
      exact div_nonneg (hrD.2.2.1 y (hI ▸ hy)).le (hθD.2.2.1 y (hI ▸ hy)).le
    rw [← ofReal_integral_eq_lintegral_ofReal he.1 h0, he.2,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hTail (z : ℝ) (hz : z ∈ I) :
      ENNReal.ofReal (q z) = ∫⁻ y in Ici z, w y * m y ∂μ := by
    have hA : Ici z ⊆ I := fun _ hy => hz.trans_le hy
    rw [Measure.restrict_restrict_of_subset hA,
      ← dualEigenfunction_scale_tail hI hcoef hentrance hr hθ hrθ hrD hθD hz]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ici] with y hy
    rw [hwIn y (hA hy), hmIn y (hA hy)]
  have hdMeas (s : Time) : Measurable (Function.uncurry (d s)) :=
    measurable_section4ActualKilledNN h.scalarDualFamily h.dual_regularOn
      constructedScalarFiltration_null_initial h.dualScaleFactor_pos s
  have hdIn (s : Time) (hs : 0 < s) (z y : ℝ) (hz : 0 < z) (hy : 0 < y) :
      d s z y = ENNReal.ofReal (p s z y) :=
    section4ActualKilledNN_of_pos h.scalarDualFamily h.dual_regularOn
      constructedScalarFiltration_null_initial h.dualScaleFactor_pos hs hz hy
  have hD (s : Time) (hs : 0 < s) (z : ℝ) (hz : z ∈ I) (y : ℝ) :
      P s z (Iic y) = ∫⁻ v in Ici z, d s y v ∂μ := by
    have hA : Ici z ⊆ I := fun _ hy => hz.trans_le hy
    rw [Measure.restrict_restrict_of_subset hA]
    by_cases hy : y ∈ I
    · exact (h.scalarPrimal_siegmund_Iic_eq_killedDual_Ici hz hy s).trans
        (section4ActualKilledKernel_setLIntegral h.scalarDualFamily h.dual_regularOn
          constructedScalarFiltration_null_initial h.dualScaleFactor_pos hs hy measurableSet_Ici hA)
    · have h0 : P s z (Iic y) = 0 := measure_mono_null (t := Iᶜ)
        (fun v hv hvI => hy ((show 0 < v from hvI).trans_le hv)) (hP s hs z hz)
      simp [h0, d, scalarDualNN, section4ActualKilledNN, show ¬ 0 < y from hy]
  have hp0 (s : Time) (hs : 0 < s) (y : ℝ) (hy : 0 < y) (z : ℝ) : 0 ≤ p s y z :=
    (actualLifetimeRegularDensity_properties h.scalarDualFamily h.dual_regularOn
      constructedScalarFiltration_null_initial zero_lt_one h.dualScaleFactor_pos hs).2.1 ⟨y,hy⟩ z
  have hSymm (s : Time) (hs : 0 < s) (y z : ℝ) : d s y z * m y = d s z y * m z := by
    by_cases hy : 0 < y <;> by_cases hz : 0 < z
    · rw [hmIn y hy, hmIn z hz, hdIn s hs y z hy hz, hdIn s hs z y hz hy,
        ← ENNReal.ofReal_mul (hp0 s hs y hy z), ← ENNReal.ofReal_mul (hp0 s hs z hz y)]
      exact congrArg ENNReal.ofReal (h.scalarDualDensity_speed_balance hy hz hs)
    · simp [d,scalarDualNN,section4ActualKilledNN,hz]
    · simp [d,scalarDualNN,section4ActualKilledNN,hy]
    · simp [d,scalarDualNN,section4ActualKilledNN,hy]
  have hAe (s : Time) (hs : 0 < s) :
      (fun z => ∫⁻ y in Ioi 0, d s z y * w y) =ᵐ[μ] fun z => c s * w z :=
    killedDual_eigenfunction_ae hmMeas hwMeas (hdMeas s)
      ENNReal.ofReal_ne_top (fun z hz => (hmIn z hz).symm ▸ (ENNReal.ofReal_pos.mpr (scaleDensity_pos _ _ _)).ne')
      (fun z hz => (hmIn z hz).symm ▸ ENNReal.ofReal_ne_top) (fun _ _ => ENNReal.ofReal_ne_top)
      (hP s hs) hTail (hSpec s hs) (hD s hs) (hSymm s hs)
  have hAt : (∫⁻ y in Ioi 0, d t x y * w y) = c t * w x := by
    have hwC : ContinuousOn w I :=
      (ENNReal.continuous_ofReal.comp_continuousOn hfluxC).congr (fun y hy => hwIn y hy)
    have hcC : Continuous c := ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))
    exact killedDual_eigenfunction_of_ae hdMeas hwMeas
      (fun _ hs _ hy => continuousOn_section4ActualKilledNN_start h.scalarDualFamily h.dual_regularOn
        constructedScalarFiltration_null_initial h.dualScaleFactor_pos hs hy) hwC
      (fun y hy => (hwIn y hy).symm ▸ ENNReal.ofReal_ne_top) hcC
      (fun s _ => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') (fun _ => ENNReal.ofReal_ne_top)
      (fun _ hs _ ht _ hz => lintegral_section4ActualKilledNN_comp h.scalarDualFamily h.dual_regularOn
        constructedScalarFiltration_null_initial h.dualScaleFactor_pos hz hs ht hwMeas)
      (fun _ hz _ ho hzA hAI => section4ActualKilledNN_small_time h.scalarDualFamily h.dual_regularOn
        constructedScalarFiltration_null_initial h.dualScaleFactor_pos hz ho hzA hAI)
      hAe ht hx
  change Integrable (fun y => p t x y * flux y) μ ∧
    (∫ y, p t x y * flux y ∂μ) = Real.exp ((r - θ) * (t : ℝ)) * flux x
  have hp := section4ActualKilledKernel_density h.scalarDualFamily h.dual_regularOn
    constructedScalarFiltration_null_initial h.dualScaleFactor_pos ⟨x,hx⟩ ht
  have hfluxMeas : AEMeasurable flux μ := by
    have hme : Measurable (I.piecewise flux (fun _ : ℝ => 0)) :=
      hfluxC.measurable_piecewise continuousOn_const measurableSet_Ioi
    apply hme.aemeasurable.congr
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
    exact piecewise_eq_of_mem _ _ _ hy
  have hmProd : AEStronglyMeasurable (fun y => p t x y * flux y) μ :=
    (hp.1.mul hfluxMeas).aestronglyMeasurable
  have h0 : 0 ≤ᵐ[μ] (fun y => p t x y * flux y) := by
    filter_upwards [hp.2.1, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hp' hy
    exact mul_nonneg hp' (hflux0 y hy)
  have hnn : (∫⁻ y, ENNReal.ofReal (p t x y * flux y) ∂μ) = c t * w x := by
    refine (lintegral_congr_ae ?_).trans hAt
    filter_upwards [hp.2.1, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hp' hy
    change 0 ≤ p t x y at hp'
    rw [ENNReal.ofReal_mul hp', hdIn t ht x y hx hy, hwIn y hy]
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hmProd h0).mp ?_, ?_⟩
  · rw [hnn, hwIn x hx]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · rw [integral_eq_lintegral_of_nonneg_ae h0 hmProd, hnn, hwIn x hx, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (hflux0 x hx), ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- The supplied density and the jointly measurable canonical actual
density agree almost everywhere in the terminal position, at every
interior start and every positive time. -/
theorem scalarDualDensity_ae_eq_supplied {x : ℝ} (hx : 0 < x)
    {t : Time} (ht : 0 < t) :
    h.scalarDualDensity t x =ᵐ[volume.restrict (Ioi 0)] dualP t x := by
  have hp := section4ActualKilledKernel_density h.scalarDualFamily h.dual_regularOn
    constructedScalarFiltration_null_initial h.dualScaleFactor_pos ⟨x,hx⟩ ht
  have hK := h.scalarDualFamily.realStartKernel_apply_of_mem h.dual_regularOn (x,t) hx
  change h.scalarDualFamily.realTimeKernel h.dual_regularOn t x =
    h.scalarDualFamily.kernel h.dual_regularOn (⟨x,hx⟩,t) at hK
  rw [hK] at hp
  have hq := h.scalarDualFamily_hasDensity ⟨x,hx⟩ ht
  have he := (withDensity_eq_iff_of_sigmaFinite hp.1.ennreal_ofReal hq.1.ennreal_ofReal).mp
    (hp.2.2.symm.trans hq.2.2)
  filter_upwards [he,hp.2.1,hq.2.1] with y hy hp hq
  exact (ENNReal.ofReal_eq_ofReal_iff hp hq).mp hy

/-- The paper's exact scalar killed-dual eigenintegral for the supplied
density follows from actual duality; joint measurability of the supplied
density is unnecessary. -/
theorem scalarDual_spectral_integral {r x : ℝ}
    (hr : 0 ≤ r) (hrθ : r < θ) (hrD : D.IsAdmissibleAt r) (hx : 0 < x)
    {t : Time} (ht : 0 < t) :
    let w := dualEigenfunction D.a D.b (D.eigenfunction r) (D.eigenfunction θ)
    let f := fun y => dualP t x y * w y
    IntegrableOn f (Ioi 0) ∧
      (∫ y in Ioi (0 : ℝ), f y) = Real.exp ((r - θ) * (t : ℝ)) * w x := by
  have hs := h.scalarDualDensity_spectral_integral hr hrθ hrD hx ht
  have heq := (h.scalarDualDensity_ae_eq_supplied hx ht).mul
    (EventuallyEq.rfl (f := dualEigenfunction D.a D.b (D.eigenfunction r) (D.eigenfunction θ)))
  exact ⟨hs.1.congr heq, (integral_congr_ae heq.symm).trans hs.2⟩

/-- Ordered Andréief lifts the general scalar killed-dual eigenintegral
to the exact determinant weight in Proposition 4.12. -/
theorem dualWeight_spectral_integral (x : Row n) (hx : ∀ i, 0 < x i)
    {t : Time} (ht : 0 < t) :
    let f := fun y : Row n => (Matrix.of fun i j => dualP t (x i) (y j)).det *
      dualWeight D.a D.b D.eigenfunction rate θ y
    IntegrableOn f (positiveChamber n) ∧
      (∫ y in positiveChamber n, f y) =
        Real.exp ((∑ j, (rate j - θ)) * (t : ℝ)) *
          dualWeight D.a D.b D.eigenfunction rate θ x := by
  apply dualWeight_ordered_spectral_integral
  intro i j
  exact h.scalarDual_spectral_integral (h.2.2.2.2.1.2.2 j).1
    (h.2.2.2.2.1.2.2 j).2 (h.2.2.2.2.2.1 j) (hx i) ht

/-- The same determinant eigenintegral for the canonical actual scalar
density, before choosing any supplied version. -/
theorem scalarDualDensity_dualWeight_spectral_integral (x : Row n) (hx : ∀ i, 0 < x i)
    {t : Time} (ht : 0 < t) :
    let f := fun y : Row n =>
      (Matrix.of fun i j => h.scalarDualDensity t (x i) (y j)).det *
        dualWeight D.a D.b D.eigenfunction rate θ y
    IntegrableOn f (positiveChamber n) ∧
      (∫ y in positiveChamber n, f y) =
        Real.exp ((∑ j, (rate j - θ)) * (t : ℝ)) *
          dualWeight D.a D.b D.eigenfunction rate θ x := by
  apply dualWeight_ordered_spectral_integral
  intro i j
  exact h.scalarDualDensity_spectral_integral (h.2.2.2.2.1.2.2 j).1
    (h.2.2.2.2.1.2.2 j).2 (h.2.2.2.2.2.1 j) (hx i) ht

end commonTwoLevelAssumptions
end MatrixBMDrift
