module

public import MatrixBMDrift.ScaleSpeedFlux
public import MatrixBMDrift.DiffusionEigenfunction
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerSiegmund

@[expose] public section

open InterlacingDiffusions Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace MatrixBMDrift

private theorem lintegral_triangle_swap (A : Set ℝ)
    (f g : ℝ → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x in A, (∫⁻ y in A ∩ Iio x, f y) * g x) =
      ∫⁻ y in A, f y * (∫⁻ x in A ∩ Ioi y, g x) := by
  classical
  let F := fun (z : ℝ × ℝ) => if z.1 < z.2 then f z.1 * g z.2 else 0
  have hF : Measurable F := by
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      ((hf.comp measurable_fst).mul (hg.comp measurable_snd)) measurable_const
  have h₁ (x : ℝ) : (∫⁻ y in A, F (y, x)) =
      (∫⁻ y in A ∩ Iio x, f y) * g x := by
    change (∫⁻ y in A, (Iio x).indicator (fun y => f y * g x) y) = _
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      inter_comm, lintegral_mul_const _ hf]
  have h₂ (y : ℝ) : (∫⁻ x in A, F (y, x)) =
      f y * (∫⁻ x in A ∩ Ioi y, g x) := by
    change (∫⁻ x in A, (Ioi y).indicator (fun x => f y * g x) x) = _
    rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_comm, lintegral_const_mul _ hg]
  simp_rw [← h₁, ← h₂]
  exact (lintegral_lintegral_swap (μ := volume.restrict A) (ν := volume.restrict A)
    (f := fun y x => F (y, x)) hF.aemeasurable).symm

private noncomputable def positiveDomainDensity (f : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Ioi 0).piecewise f (fun _ => 0) x)

private theorem measurable_positiveDomainDensity {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) : Measurable (positiveDomainDensity f) :=
  (hf.measurable_piecewise continuousOn_const measurableSet_Ioi).ennreal_ofReal

private theorem positiveDomainDensity_of_pos (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    positiveDomainDensity f x = ENNReal.ofReal (f x) := by
  classical
  have hx' : x ∈ Ioi (0 : ℝ) := hx
  rw [positiveDomainDensity, piecewise_eq_of_mem _ _ _ hx']

private theorem endpointIntegral_left_swap {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0)) :
    endpointIntegral true f g =
      ∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal (f z) *
        ∫⁻ y in Ioo z 1, ENNReal.ofReal (g y) := by
  let F := positiveDomainDensity f
  let G := positiveDomainDensity g
  have hswap := lintegral_triangle_swap (Ioo (0 : ℝ) 1) F G
    (measurable_positiveDomainDensity hf) (measurable_positiveDomainDensity hg)
  dsimp only [endpointIntegral, ite_true]
  refine (?_ : _ = _).trans (hswap.trans ?_)
  · apply setLIntegral_congr_fun measurableSet_Ioo
    intro x hx
    dsimp only [F, G]
    have hs : Ioo (0 : ℝ) 1 ∩ Iio x = Ioo 0 x := by
      ext y
      simp only [mem_inter_iff, mem_Ioo, mem_Iio]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hx.2⟩, h.2⟩⟩
    rw [hs, positiveDomainDensity_of_pos g hx.1]
    congr 1
    apply setLIntegral_congr_fun measurableSet_Ioo
    exact fun y hy => (positiveDomainDensity_of_pos f hy.1).symm
  · apply setLIntegral_congr_fun measurableSet_Ioo
    intro x hx
    dsimp only [F, G]
    have hs : Ioo (0 : ℝ) 1 ∩ Ioi x = Ioo x 1 := by
      ext y
      simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hx.1.trans h.1, h.2⟩, h.1⟩⟩
    rw [hs, positiveDomainDensity_of_pos f hx.1]
    congr 1
    apply setLIntegral_congr_fun measurableSet_Ioo
    exact fun y hy => positiveDomainDensity_of_pos g (hx.1.trans hy.1)

private theorem endpointIntegral_right_swap {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0)) :
    endpointIntegral false f g =
      ∫⁻ z in Ioi (1 : ℝ), ENNReal.ofReal (f z) *
        ∫⁻ y in Ioo 1 z, ENNReal.ofReal (g y) := by
  let F := positiveDomainDensity f
  let G := positiveDomainDensity g
  have hswap := lintegral_triangle_swap (Ioi (1 : ℝ)) G F
    (measurable_positiveDomainDensity hg) (measurable_positiveDomainDensity hf)
  dsimp only [endpointIntegral, Bool.false_eq_true, ite_false]
  refine (?_ : _ = _).trans (hswap.symm.trans ?_)
  · apply setLIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only [F, G]
    have hs : Ioi (1 : ℝ) ∩ Ioi x = Ioi x :=
      inter_eq_right.mpr (fun _ hy => hx.trans hy)
    have hx0 : 0 < x := zero_lt_one.trans hx
    rw [hs, positiveDomainDensity_of_pos g hx0, mul_comm]
    congr 1
    apply setLIntegral_congr_fun measurableSet_Ioi
    exact fun y hy => (positiveDomainDensity_of_pos f (hx0.trans hy)).symm
  · apply setLIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only [F, G]
    have hx0 : 0 < x := zero_lt_one.trans hx
    rw [show Ioi (1 : ℝ) ∩ Iio x = Ioo 1 x from rfl,
      positiveDomainDensity_of_pos f hx0, mul_comm]
    congr 1
    apply setLIntegral_congr_fun measurableSet_Ioo
    exact fun y hy => positiveDomainDensity_of_pos g (zero_lt_one.trans hy.1)

@[simp] theorem scalarScaleDensity_one_one (a b : ℝ → ℝ) :
    InterlacingDiffusions.scalarScaleDensity a b 1 1 = scaleDensity a b := by
  funext x
  simp [InterlacingDiffusions.scalarScaleDensity, scaleDensity]

@[simp] theorem scalarSpeedDensity_one_one (a b : ℝ → ℝ) :
    InterlacingDiffusions.scalarSpeedDensity a b 1 1 = speedDensity a b := by
  funext x
  simp [InterlacingDiffusions.scalarSpeedDensity, speedDensity, one_div]

private theorem ofReal_integral_eq_setLIntegral {f : ℝ → ℝ} {l r : ℝ}
    (hl : 0 < l) (hlr : l ≤ r) (hf : ContinuousOn f (Ioi 0))
    (hf0 : ∀ x > 0, 0 ≤ f x) :
    ENNReal.ofReal (∫ x in l..r, f x) = ∫⁻ x in Ioo l r, ENNReal.ofReal (f x) := by
  have hsub : Icc l r ⊆ Ioi (0 : ℝ) := fun _ hx => hl.trans_le hx.1
  have hi₀ : IntervalIntegrable f volume l r :=
    (hf.mono hsub).intervalIntegrable_of_Icc hlr
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hlr).mp hi₀
  rw [intervalIntegral.integral_of_le hlr, ← restrict_Ioo_eq_restrict_Ioc]
  apply ofReal_integral_eq_lintegral_ofReal hi
  filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := l) (b := r))] with x hx
  exact hf0 x (hl.trans hx.1)



theorem endpointIntegrals_eq_feller {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) :
    scalarFellerLowerSigma a b (Ioi 0) 1 1 1 =
      endpointIntegral true (scaleDensity a b) (speedDensity a b) ∧
    scalarFellerLowerN a b (Ioi 0) 1 1 1 =
      endpointIntegral true (speedDensity a b) (scaleDensity a b) ∧
    scalarFellerUpperSigma a b (Ioi 0) 1 1 1 =
      endpointIntegral false (scaleDensity a b) (speedDensity a b) ∧
    scalarFellerUpperN a b (Ioi 0) 1 1 1 =
      endpointIntegral false (speedDensity a b) (scaleDensity a b) := by
  have h1 : (1 : ℝ) ∈ Ioi 0 := zero_lt_one
  have hS : ContinuousOn (scaleDensity a b) (Ioi 0) := by
    simpa only [scalarScaleDensity_one_one] using R.scaleDensity_continuousOn h1 1
  have hM : ContinuousOn (speedDensity a b) (Ioi 0) := by
    simpa only [scalarSpeedDensity_one_one] using R.speedDensity_continuousOn h1 zero_lt_one
  have hS0 (y : ℝ) (_ : 0 < y) : 0 ≤ scaleDensity a b y := (scaleDensity_pos a b y).le
  have hM0 (y : ℝ) (hy : 0 < y) : 0 ≤ speedDensity a b y := by
    simpa only [scalarSpeedDensity_one_one] using
      (R.speedDensity_pos (c := 1) zero_lt_one (show y ∈ Ioi (0 : ℝ) from hy)).le
  have hleft : (volume : Measure ℝ).restrict (Ioi (0 : ℝ) ∩ Iic 1) =
      volume.restrict (Ioo (0 : ℝ) 1) := by
    change volume.restrict (Ioc (0 : ℝ) 1) = _
    exact restrict_Ioo_eq_restrict_Ioc.symm
  have hright : (volume : Measure ℝ).restrict (Ioi (0 : ℝ) ∩ Ici 1) =
      volume.restrict (Ioi (1 : ℝ)) := by
    rw [inter_eq_right.mpr (show Ici (1 : ℝ) ⊆ Ioi (0 : ℝ)
      from fun _ hx => zero_lt_one.trans_le hx), ← restrict_Ioi_eq_restrict_Ici]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (∫⁻ y in Ioi (0 : ℝ) ∩ Iic 1,
        ENNReal.ofReal ((scalarSpeedPrimitive a b 1 1 1 - scalarSpeedPrimitive a b 1 1 y) *
          scalarScaleDensity a b 1 1 y)) = _
    rw [hleft, endpointIntegral_left_swap hS hM]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro y hy
    dsimp only
    rw [R.speedPrimitive_sub h1 zero_lt_one h1 hy.1, scalarScaleDensity_one_one,
      scalarSpeedDensity_one_one, ENNReal.ofReal_mul' (hS0 y hy.1),
      ofReal_integral_eq_setLIntegral hy.1 hy.2.le hM hM0, mul_comm]
  · change (∫⁻ y in Ioi (0 : ℝ) ∩ Iic 1,
        ENNReal.ofReal ((scalarScalePrimitive a b 1 1 1 - scalarScalePrimitive a b 1 1 y) *
          scalarSpeedDensity a b 1 1 y)) = _
    rw [hleft, endpointIntegral_left_swap hM hS]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro y hy
    dsimp only
    rw [R.scalePrimitive_sub h1 h1 hy.1, scalarScaleDensity_one_one,
      scalarSpeedDensity_one_one, ENNReal.ofReal_mul' (hM0 y hy.1),
      ofReal_integral_eq_setLIntegral hy.1 hy.2.le hS hS0, mul_comm]
  · rw [scalarFellerUpperSigma, hright, endpointIntegral_right_swap hS hM]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only [scalarFellerIntegrand]
    have hy0 : 0 < y := zero_lt_one.trans hy
    rw [R.speedPrimitive_sub h1 zero_lt_one hy0 h1,
      scalarScaleDensity_one_one, scalarSpeedDensity_one_one, ENNReal.ofReal_mul (hS0 y hy0),
      ofReal_integral_eq_setLIntegral zero_lt_one hy.le hM hM0]
  · rw [scalarFellerUpperN, hright, endpointIntegral_right_swap hM hS]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    have hy0 : 0 < y := zero_lt_one.trans hy
    rw [R.scalePrimitive_sub h1 hy0 h1, scalarScaleDensity_one_one,
      scalarSpeedDensity_one_one, ENNReal.ofReal_mul (hM0 y hy0),
      ofReal_integral_eq_setLIntegral zero_lt_one hy.le hS hS0]



theorem DiffusionFamily.HasSmoothCoefficients.wideDrift_regularOn {D : DiffusionFamily}
    (hcoef : D.HasSmoothCoefficients) {θ : ℝ} (hθ : D.IsAdmissibleAt θ)
    (hθ0 : 0 ≤ θ) (hI : D.interval = Ioi 0) :
    ScalarDiffusionRegularOn D.a (wideDrift D.a D.b (D.eigenfunction θ)) (Ioi 0) := by
  have ha := hcoef.2.1
  have hb := hcoef.2.2.1
  have ha0 := hcoef.2.2.2
  rw [hI] at ha hb ha0
  have hψ := (hθ.eigenfunction_smooth_generator_on hθ0 isOpen_Ioi hI.ge).1
  have hψ0 (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : D.eigenfunction θ x ≠ 0 :=
    (hθ.2.2.1 x (hI.ge hx)).ne'
  exact ⟨isOpen_Ioi, ordConnected_Ioi, ha.of_le (by norm_num), ha0,
    hb.continuousOn.add (((continuousOn_const.mul ha.continuousOn).mul
      (hψ.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num))).div hψ.continuousOn hψ0)⟩

/-- The nonregular entrance/natural inputs for the unequal-size source theorem
on the primal coefficients, and for the equal-size source theorem on the dual
coefficients with their induced normalization. -/
theorem EntranceZeroNaturalInfinity.interlacing_nonregular_bounds {a b : ℝ → ℝ}
    (hE : EntranceZeroNaturalInfinity a b) (R : ScalarDiffusionRegularOn a b (Ioi 0)) :
    scalarFellerLowerSigma a b (Ioi 0) 1 1 1 = ∞ ∧
    scalarFellerUpperSigma a b (Ioi 0) 1 1 1 = ∞ ∧
    scalarFellerLowerN a (fun x => deriv a x - b x) (Ioi 0) 1 (1 / (a 1 * 1)) 1 = ∞ ∧
    scalarFellerUpperSigma a (fun x => deriv a x - b x) (Ioi 0) 1 (1 / (a 1 * 1)) 1 = ∞ := by
  have h1 : (1 : ℝ) ∈ Ioi 0 := zero_lt_one
  obtain ⟨hL, _, hU, hUN⟩ := endpointIntegrals_eq_feller R
  have hleft := hL.trans hE.1
  have hright := hU.trans hE.2.2.1
  have hrightN := hUN.trans hE.2.2.2
  exact ⟨hleft, hright,
    (R.dual_fellerLowerN_eq_lowerSigma h1 zero_lt_one h1).trans hleft,
    (R.dual_fellerUpperSigma_eq_upperN h1 zero_lt_one h1).trans hrightN⟩

end MatrixBMDrift
