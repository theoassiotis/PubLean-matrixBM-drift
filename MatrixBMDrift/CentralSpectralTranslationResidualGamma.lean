module
public import MatrixBMDrift.CentralSpectralTranslationWeylIntegration
public import MatrixBMDrift.CentralSpectralTranslationGaussian













@[expose] public section
open Matrix MeasureTheory ProbabilityTheory Set Finset WithLp
open scoped ENNReal
namespace MatrixBMDrift
noncomputable section
open OV OV.Orbital OV.MatrixModel
theorem gamma_one_apply {s : Set ℝ} (hs : MeasurableSet s) :
    gammaMeasure 1 1 s = ∫⁻ t in Ioi (0 : ℝ), s.indicator (fun t => ENNReal.ofReal (Real.exp (-t))) t := by
  have hpdf : gammaPDF 1 1 = (Ici (0 : ℝ)).indicator (fun t => ENNReal.ofReal (Real.exp (-t))) := by
    funext t
    by_cases ht : 0 ≤ t <;> simp [gammaPDF_eq, ht, Real.Gamma_one, Set.indicator, Set.mem_Ici]
  rw [gammaMeasure, withDensity_apply _ hs, ← lintegral_indicator hs, hpdf]
  have he : s.indicator ((Ici (0 : ℝ)).indicator (fun t => ENNReal.ofReal (Real.exp (-t)))) =
      (Ici (0 : ℝ)).indicator (s.indicator (fun t => ENNReal.ofReal (Real.exp (-t)))) := by
    funext t
    by_cases ht : t ∈ s <;> by_cases ht0 : t ∈ Ici (0 : ℝ) <;> simp [Set.indicator, ht, ht0]
  rw [he, lintegral_indicator measurableSet_Ici]
  exact setLIntegral_congr Ioi_ae_eq_Ici.symm

/-- A complex Gaussian with real/imaginary variances one has |Z|^2/2
distributed as Gamma(shape=1, rate=1). -/
theorem stdGaussian_complex_halfSquared_gamma :
    (stdGaussian ℂ).map (fun z : ℂ => ‖z‖ ^ 2 / 2) = gammaMeasure 1 1 := by
  ext s hs
  have hm : Measurable (fun z : ℂ => ‖z‖ ^ 2 / 2) := by fun_prop
  let g : ℝ → ℝ≥0∞ := s.indicator (fun t => ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-t)))
  have hg : Measurable g := by dsimp [g]; fun_prop
  rw [Measure.map_apply hm hs, stdGaussian_complex_density, withDensity_apply _ (hm hs),
    ← lintegral_indicator (hm hs), gamma_one_apply hs]
  calc
    _ = ∫⁻ z : ℂ, g (‖z‖ ^ 2 / 2) := by
      apply lintegral_congr
      intro z
      by_cases hz : ‖z‖ ^ 2 / 2 ∈ s <;>
        simp [g, complexGaussianPDF, Set.indicator, Set.preimage, hz, neg_div]
    _ = ENNReal.ofReal (2 * Real.pi) * ∫⁻ t in Ioi (0 : ℝ), g t :=
      complex_halfSquare_lintegral hg
    _ = _ := by
      rw [← lintegral_const_mul _ hg]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t _
      change ENNReal.ofReal (2 * Real.pi) * g t = s.indicator (fun t => ENNReal.ofReal (Real.exp (-t))) t
      by_cases ht : t ∈ s
      · simp only [g, Set.indicator_of_mem ht]
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)]
        congr 1
        rw [← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_mul]
      · simp [g, Set.indicator_of_notMem ht]


theorem gammaVector_sum_lintegral {N : ℕ} (θ : ℝ) (hθ : 0 < θ)
    (y : OV.Tuple (N+1)) (hy : StrictAnti y.x)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ u, f (∑ j, u j) ∂gammaVector N θ =
      ∫⁻ t, f t ∂gammaMeasure ((N+1:ℝ)*θ) 1 := by
  have hpdf : Measurable (fun u : Fin (N+1) → ℝ =>
      ENNReal.ofReal (∏ j, gammaPDFReal θ 1 (u j))) := by
    exact (Finset.measurable_prod _ (fun j _ =>
      (measurable_gammaPDFReal θ 1).comp (measurable_pi_apply j))).ennreal_ofReal
  have hpos : MeasurableSet {u : Fin (N+1) → ℝ | ∀ j, 0 < u j} := by
    simpa only [ofPred_forall] using MeasurableSet.iInter (fun j : Fin (N+1) =>
      measurableSet_lt (measurable_const : Measurable (fun _ : Fin (N+1) → ℝ => (0:ℝ))) (measurable_pi_apply j))
  have hsum : Measurable (fun u : Fin (N+1) → ℝ => f (∑ j, u j)) := by fun_prop
  have hr : (gammaVector N θ).restrict {u : Fin (N+1) → ℝ | ∀ j, 0 < u j} = gammaVector N θ :=
    Measure.restrict_eq_self_of_ae_mem (gammaVector_ae_pos N hθ)
  rw [← hr, gammaVector_density N θ hθ,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hpdf hsum hpos,
    lintegral_gammaRootMap y hy]
  have he : (∫⁻ r in GammaRootDomain y,
      ENNReal.ofReal (r (Fin.last N)^N *
        |(Matrix.vandermonde (fun i : Fin N => r i.castSucc)).det| /
        |(Matrix.vandermonde y.x).det|) *
        (ENNReal.ofReal (∏ j, gammaPDFReal θ 1 (gammaRootMap y.x r j)) *
          f (∑ j, gammaRootMap y.x r j))) =
      (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (gammaPDFReal ((N+1:ℝ)*θ) 1 t) * f t) *
      ∫⁻ x in OpenGapCoordinates y, ENNReal.ofReal (residueDensityReal θ y.x x) := by
    calc
      _ = ∫⁻ r in GammaRootDomain y,
          (ENNReal.ofReal (gammaPDFReal ((N+1:ℝ)*θ) 1 (r (Fin.last N))) * f (r (Fin.last N))) *
            ENNReal.ofReal (residueDensityReal θ y.x (fun i => r i.castSucc)) := by
        apply setLIntegral_congr_fun (isOpen_gammaRootDomain y).measurableSet
        intro r hr
        dsimp only
        rw [gammaRootMap_sum y hy r hr, ← mul_assoc,
          ← ENNReal.ofReal_mul (by have ht : 0 < r (Fin.last N) := hr.1; positivity), gammaRoot_density_factorization θ hθ y hy r hr,
          ENNReal.ofReal_mul (gammaPDFReal_nonneg (mul_pos (by positivity) hθ) (by norm_num) _)]
        ac_rfl
      _ = _ := lintegral_gammaRootDomain_separated y _ _
        (((measurable_gammaPDFReal _ _).ennreal_ofReal).mul hf)
        (measurable_residueDensityReal θ y.x).ennreal_ofReal
  simp only [Pi.mul_apply] at *
  rw [he]
  have hn : (∫⁻ x in OpenGapCoordinates y, ENNReal.ofReal (residueDensityReal θ y.x x)) = 1 := by
    have hi := lintegral_dixonAndersonKernel_residues θ hθ y hy (fun _ => 1) measurable_const
    simpa using hi.symm
  rw [hn, mul_one]
  have hshape : 0 < (N+1:ℝ)*θ := mul_pos (by positivity) hθ
  have ha : (gammaMeasure ((N+1:ℝ)*θ) 1).restrict (Ioi 0) = gammaMeasure ((N+1:ℝ)*θ) 1 :=
    Measure.restrict_eq_self_of_ae_mem (gammaMeasure_ae_pos _)
  rw [← ha, gammaMeasure]
  exact (setLIntegral_withDensity_eq_setLIntegral_mul _
    (measurable_gammaPDFReal _ _).ennreal_ofReal hf measurableSet_Ioi).symm


theorem gammaVector_map_sum {N : ℕ} (θ : ℝ) (hθ : 0 < θ) :
    (gammaVector N θ).map (fun u => ∑ j, u j) = gammaMeasure ((N+1:ℝ)*θ) 1 := by
  let y : OV.Tuple (N+1) := ⟨fun i => -(i.val:ℝ), by
    intro i j hij
    exact neg_le_neg (by exact_mod_cast hij)⟩
  have hy : StrictAnti y.x := by
    intro i j hij
    exact neg_lt_neg (by exact_mod_cast hij)
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (by fun_prop)]
  exact gammaVector_sum_lintegral θ hθ y hy f hf

theorem stdGaussian_complex_norm_sq_gamma (N : ℕ) :
    (stdGaussian (EuclideanSpace ℂ (Fin (N+1)))).map (fun v => ‖v‖^2/2) =
      gammaMeasure (N+1) 1 := by
  have hm : Measurable (fun z : ℂ => ‖z‖^2/2) := by fun_prop
  have he := Measure.pi_map_pi (μ := fun _ : Fin (N+1) => stdGaussian ℂ)
    (f := fun _ (z : ℂ) => ‖z‖^2/2) (fun _ => hm.aemeasurable)
  simp_rw [stdGaussian_complex_halfSquared_gamma] at he
  have hs := congrArg (fun μ : Measure (Fin (N+1) → ℝ) => μ.map (fun u => ∑ j, u j)) he
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at hs
  have hsum := gammaVector_map_sum (N := N) 1 zero_lt_one
  change ((Measure.pi fun _ : Fin (N+1) => stdGaussian ℂ).map
      (fun v => ∑ j, ‖v j‖^2/2)) = _ at hs
  rw [← stdGaussian_complex_pi, Measure.map_map (by fun_prop)
    (PiLp.continuous_toLp 2 _).measurable]
  have heq : (fun v : Fin (N+1) → ℂ => ‖toLp 2 v‖^2/2) =
      fun v => ∑ j, ‖v j‖^2/2 := by
    funext v
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_div]
  change (Measure.pi fun _ : Fin (N+1) => stdGaussian ℂ).map (fun v => ‖toLp 2 v‖^2/2) = _
  rw [heq]
  exact hs.trans (by simpa [gammaVector] using hsum)


theorem stdGaussian_map_projection
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (S : Submodule ℝ E) :
    (stdGaussian E).map S.orthogonalProjectionOnto = stdGaussian S := by
  apply Measure.ext_of_charFun
  funext x
  rw [charFun_apply, integral_map S.orthogonalProjectionOnto.continuous.measurable.aemeasurable (by fun_prop)]
  have he : (fun v : E => Complex.exp ((@inner ℝ S _ (S.orthogonalProjectionOnto v) x : ℝ) * Complex.I)) =
      fun v : E => Complex.exp ((@inner ℝ E _ v (x:E) : ℝ) * Complex.I) := by
    funext v
    rw [S.inner_orthogonalProjectionOnto_eq_of_mem_right]
  rw [he, ← charFun_apply, charFun_stdGaussian, charFun_stdGaussian]
  rfl

/-- A real orthogonal residual of complex rank `N+1` has the exact unit-rate
Gamma radial law. The isometry records the rank without a probability premise. -/
theorem stdGaussian_projected_norm_sq_gamma
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (S : Submodule ℝ E) (N : ℕ)
    (e : S ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (N+1))) :
    (stdGaussian E).map (fun v => ‖S.starProjection v‖^2/2) = gammaMeasure (N+1) 1 := by
  have h := stdGaussian_complex_norm_sq_gamma N
  rw [← stdGaussian_map e, Measure.map_map (by fun_prop) e.continuous.measurable] at h
  simp only [Function.comp_def, e.norm_map] at h
  rw [← stdGaussian_map_projection S, Measure.map_map (by fun_prop)
    S.orthogonalProjectionOnto.continuous.measurable] at h
  exact h


end
end MatrixBMDrift
