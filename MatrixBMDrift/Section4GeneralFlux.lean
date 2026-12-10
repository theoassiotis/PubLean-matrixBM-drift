module

public import MatrixBMDrift.DualTailTransfer
public import MatrixBMDrift.ConditionedSpectral

/-! Scalar ratio and flux identities for the general Section 4 diffusion.
The transformed primal eigenintegral uses only admissibility and transition
mass; no model-specific transition formula is required. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
open InterlacingDiffusions

namespace MatrixBMDrift

/-- The quotient of two admissible eigenfunctions is an eigenfunction of
the higher-parameter transformed primal transition. -/
theorem DiffusionFamily.IsAdmissibleAt.ratio_spectral_integral
    {D : DiffusionFamily} {rate θ x : ℝ}
    (hrD : D.IsAdmissibleAt rate) (hθD : D.IsAdmissibleAt θ)
    (hx : x ∈ D.interval) {t : Time} (ht : 0 < t) :
    Integrable (fun y => D.eigenfunction rate y / D.eigenfunction θ y)
        ((D.transitions θ).kernel t x) ∧
      (∫ y, D.eigenfunction rate y / D.eigenfunction θ y
        ∂((D.transitions θ).kernel t x)) =
        Real.exp ((rate - θ) * (t : ℝ)) *
          (D.eigenfunction rate x / D.eigenfunction θ x) := by
  let μ := volume.restrict D.interval
  let q := fun y => D.eigenfunction rate y / D.eigenfunction θ y
  let f := fun y => Real.exp (-θ * (t : ℝ)) *
    (D.eigenfunction θ y / D.eigenfunction θ x) * D.p t x y
  let c := Real.exp (-θ * (t : ℝ)) / D.eigenfunction θ x
  have hd : HasDensityOn ((D.transitions θ).kernel t x) volume D.interval f :=
    (hθD.2.2.2 x hx).2.2.2 t ht
  have hI : MeasurableSet D.interval :=
    (measurableSet_lt measurable_const continuous_coe_real_ereal.measurable).inter
      (measurableSet_lt continuous_coe_real_ereal.measurable measurable_const)
  have heq : (fun y => (ENNReal.ofReal (f y)).toReal * q y) =ᵐ[μ]
      fun y => c * (D.p t x y * D.eigenfunction rate y) := by
    filter_upwards [hd.2.1, ae_restrict_mem (μ := (volume : Measure ℝ)) hI] with y hf hy
    rw [ENNReal.toReal_ofReal hf]
    dsimp [f, q, c]
    field_simp [(hθD.2.2.1 y hy).ne', (hθD.2.2.1 x hx).ne']
  have hs := hrD.scalar_spectral_integral hx ht
  have hInt : Integrable q ((D.transitions θ).kernel t x) := by
    rw [hd.2.2, densityOn]
    apply (integrable_withDensity_iff_integrable_smul₀' hd.1.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
    exact (hs.1.const_mul c).congr heq.symm
  refine ⟨hInt, ?_⟩
  change (∫ y, q y ∂((D.transitions θ).kernel t x)) = _
  rw [hd.2.2, densityOn, integral_withDensity_eq_integral_toReal_smul₀
    hd.1.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  change (∫ y, (ENNReal.ofReal (f y)).toReal * q y ∂μ) = _
  rw [integral_congr_ae heq, integral_const_mul, hs.2]
  dsimp [c]
  rw [sub_mul, Real.exp_sub, neg_mul, Real.exp_neg]
  ring

/-- The ratio flux has the expected sign below the transforming parameter.
The entrance boundary supplies the zero trace used in this deduction. -/
theorem deriv_eigenfunctionRatio_nonpos {D : DiffusionFamily}
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {rate θ x : ℝ} (hr : 0 ≤ rate) (hθ : 0 ≤ θ) (hrθ : rate ≤ θ)
    (hrD : D.IsAdmissibleAt rate) (hθD : D.IsAdmissibleAt θ) (hx : 0 < x) :
    deriv (fun y => D.eigenfunction rate y / D.eigenfunction θ y) x ≤ 0 := by
  obtain ⟨hu, huL⟩ := hrD.eigenfunction_smooth_generator_on hr isOpen_Ioi hI.ge
  obtain ⟨hv, hvL⟩ := hθD.eigenfunction_smooth_generator_on hθ isOpen_Ioi hI.ge
  have hU (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) := hrD.2.2.1 y (hI ▸ hy)
  have hV (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) := hθD.2.2.1 y (hI ▸ hy)
  have hFlux := (entrance_eigenfunctionRatio_integral
    (hI ▸ hcoef.2.1.continuousOn) (hI ▸ hcoef.2.2.1.continuousOn)
    (hI ▸ hcoef.2.2.2) hu hv hU hV
    (hI ▸ hrD.eigenfunction_monotoneOn hr) (hI ▸ hθD.eigenfunction_monotoneOn hθ)
    hr hθ huL hvL hentrance hx).2.2
  have hInt : 0 ≤ ∫ y in Ioo 0 x,
      (D.eigenfunction rate y / D.eigenfunction θ y) *
        speedDensity D.a (wideDrift D.a D.b (D.eigenfunction θ)) y := by
    apply setIntegral_nonneg measurableSet_Ioo
    intro y hy
    apply mul_nonneg (div_nonneg (hU y hy.1).le (hV y hy.1).le)
    exact inv_nonneg.mpr (mul_nonneg (hcoef.2.2.2 y (hI ▸ hy.1)).le
      (scaleDensity_pos _ _ _).le)
  have hnegative : eigenfunctionRatioFlux D.a D.b
      (D.eigenfunction rate) (D.eigenfunction θ) x ≤ 0 :=
    hFlux ▸ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hrθ) hInt
  rcases div_nonpos_iff.mp hnegative with h | h
  · exact ((scaleDensity_pos D.a
      (wideDrift D.a D.b (D.eigenfunction θ)) x).not_ge h.2).elim
  · exact h.1

/-- The scalar weight used in the killed-dual determinant is nonnegative. -/
theorem dualEigenfunction_nonneg {D : DiffusionFamily}
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {rate θ x : ℝ} (hr : 0 ≤ rate) (hθ : 0 ≤ θ) (hrθ : rate ≤ θ)
    (hrD : D.IsAdmissibleAt rate) (hθD : D.IsAdmissibleAt θ) (hx : 0 < x) :
    0 ≤ dualEigenfunction D.a D.b (D.eigenfunction rate) (D.eigenfunction θ) x := by
  exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
    (deriv_eigenfunctionRatio_nonpos hI hcoef hentrance hr hθ hrθ hrD hθD hx)
    (scaleDensity_pos _ _ _).le)

/-- An entrance-normalized ratio with strictly lower spectral parameter
vanishes at infinity. This is forced by the conservative eigenintegral. -/
theorem tendsto_eigenfunctionRatio_atTop_zero {D : DiffusionFamily}
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {rate θ : ℝ} (hr : 0 ≤ rate) (hθ : 0 ≤ θ) (hrθ : rate < θ)
    (hrD : D.IsAdmissibleAt rate) (hθD : D.IsAdmissibleAt θ) :
    Tendsto (fun y => D.eigenfunction rate y / D.eigenfunction θ y) atTop (𝓝 0) := by
  let q := fun y => D.eigenfunction rate y / D.eigenfunction θ y
  obtain ⟨hu, _⟩ := hrD.eigenfunction_smooth_generator_on hr isOpen_Ioi hI.ge
  obtain ⟨hv, _⟩ := hθD.eigenfunction_smooth_generator_on hθ isOpen_Ioi hI.ge
  have hq : ContDiffOn ℝ 2 q (Ioi 0) := hu.div hv
    (fun y hy => (hθD.2.2.1 y (hI ▸ hy)).ne')
  let _ := (D.transitions θ).isMarkov (1 : Time)
  refine tendsto_atTop_zero_of_antitone_eigenfunction
    (P := fun x => (D.transitions θ).kernel 1 x) (c := Real.exp (rate - θ))
    (antitoneOn_of_deriv_nonpos (convex_Ioi _) hq.continuousOn
      ((hq.differentiableOn (by norm_num)).mono interior_subset)
      (fun y hy => deriv_eigenfunctionRatio_nonpos hI hcoef hentrance hr hθ hrθ.le
        hrD hθD (interior_subset hy)))
    (fun y hy => div_nonneg (hrD.2.2.1 y (hI ▸ hy)).le (hθD.2.2.1 y (hI ▸ hy)).le)
    (Real.exp_lt_one_iff.mpr (sub_neg.mpr hrθ)) ?_ ?_
  · intro x hx
    have hd := (hθD.2.2.2 x (hI ▸ hx)).2.2.2 (1 : Time) zero_lt_one
    rw [hI] at hd
    rw [hd.2.2, densityOn, withDensity_apply _ measurableSet_Ioi.compl,
      Measure.restrict_restrict measurableSet_Ioi.compl, compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  · intro x hx
    simpa using hrD.ratio_spectral_integral hθD (hI ▸ hx) (t := 1) zero_lt_one

/-- The signed dual weight times the literal primal scale integrates to
the primal ratio on each closed positive tail. -/
theorem dualEigenfunction_scale_tail {D : DiffusionFamily}
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {rate θ x : ℝ} (hr : 0 ≤ rate) (hθ : 0 ≤ θ) (hrθ : rate < θ)
    (hrD : D.IsAdmissibleAt rate) (hθD : D.IsAdmissibleAt θ) (hx : 0 < x) :
    (∫⁻ y in Ici x,
      ENNReal.ofReal (dualEigenfunction D.a D.b
        (D.eigenfunction rate) (D.eigenfunction θ) y) *
      ENNReal.ofReal (scaleDensity D.a
        (wideDrift D.a D.b (D.eigenfunction θ)) y)) =
      ENNReal.ofReal (D.eigenfunction rate x / D.eigenfunction θ x) := by
  let q := fun y => D.eigenfunction rate y / D.eigenfunction θ y
  obtain ⟨hu, _⟩ := hrD.eigenfunction_smooth_generator_on hr isOpen_Ioi hI.ge
  obtain ⟨hv, _⟩ := hθD.eigenfunction_smooth_generator_on hθ isOpen_Ioi hI.ge
  have hq : ContDiffOn ℝ 2 q (Ioi 0) := hu.div hv
    (fun y hy => (hθD.2.2.1 y (hI ▸ hy)).ne')
  have hA : Ici x ⊆ Ioi (0 : ℝ) := fun _ hy => hx.trans_le hy
  rw [← lintegral_Ici_of_deriv_of_tendsto_zero
    (q := q) (q' := deriv q)
    (fun y hy => ((hq.differentiableOn (by norm_num) y (hA hy)).differentiableAt
      (Ioi_mem_nhds (hA hy))).hasDerivAt)
    (fun y hy => deriv_eigenfunctionRatio_nonpos hI hcoef hentrance hr hθ hrθ.le
      hrD hθD (hA hy.le))
    (tendsto_eigenfunctionRatio_atTop_zero hI hcoef hentrance hr hθ hrθ hrD hθD)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ici] with y hy
  rw [← ENNReal.ofReal_mul
    (dualEigenfunction_nonneg hI hcoef hentrance hr hθ hrθ.le hrD hθD (hA hy))]
  congr 1
  simp only [dualEigenfunction, eigenfunctionRatioFlux, neg_mul,
    div_mul_cancel₀ _ (scaleDensity_ne_zero _ _ _)]
  rfl

end MatrixBMDrift
