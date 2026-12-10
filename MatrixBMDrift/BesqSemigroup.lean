module

public import MatrixBMDrift.BesqDensityMass
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Measurable squared-Bessel transition kernels for equation (2) in
arXiv:2107.05028v2. Negative real states are absorbing in the extension. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction Polynomial

namespace MatrixBMDrift

theorem continuous_uncurry_besqDensity {ν : ℝ} (hν : 0 ≤ ν) (t : Time) :
    Continuous (Function.uncurry (besqDensity ν t)) := by
  have hp : Continuous (fun p : ℝ × ℝ => (p.2 / (t : ℝ))^ν) :=
    (Real.continuous_rpow_const hν).comp (continuous_snd.div_const (t : ℝ))
  have he : Continuous (fun p : ℝ × ℝ => Real.exp (-(p.1 + p.2) / (2 * (t : ℝ)))) := by fun_prop
  have hs : Continuous (fun p : ℝ × ℝ => besselSeries ν (p.1 * p.2 / (t : ℝ)^2)) :=
    (contDiff_besselSeries hν).continuous.comp (by fun_prop)
  exact ((continuous_const.mul hp).mul he).mul hs

/-- The scalar density is smooth in the starting coordinate, including zero. -/
theorem contDiff_besqDensity_start {ν : ℝ} (hν : 0 ≤ ν) (t : Time) (y : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => besqDensity ν t x y) := by
  unfold besqDensity
  apply ContDiff.mul
  · exact contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_id.add contDiff_const).neg.div_const _))
  · exact (contDiff_besselSeries hν).comp ((contDiff_id.mul contDiff_const).div_const _)

noncomputable def besqDensityKernel (ν : ℝ) (t : Time) : Kernel ℝ ℝ :=
  Kernel.withDensity (Kernel.const ℝ (volume.restrict (Ioi 0)))
    (fun x y => ENNReal.ofReal (besqDensity ν t x y))

theorem besqDensityKernel_apply {ν : ℝ} (hν : 0 ≤ ν) (t : Time) (x : ℝ) :
    besqDensityKernel ν t x = densityOn volume (Ioi 0) (besqDensity ν t x) := by
  rw [besqDensityKernel, Kernel.withDensity_apply _
    (continuous_uncurry_besqDensity hν t).measurable.ennreal_ofReal, Kernel.const_apply]
  rfl

/-- The positive-time density kernel on nonnegative starts, with absorbing
negative states and the identity kernel at time zero. -/
noncomputable def besqTransition (ν : ℝ) (t : Time) : Kernel ℝ ℝ :=
  if t = 0 then Kernel.id else
    Kernel.piecewise (s := Ici (0 : ℝ)) measurableSet_Ici (besqDensityKernel ν t) Kernel.id

theorem besqTransition_zero (ν : ℝ) : besqTransition ν 0 = Kernel.id := by
  simp [besqTransition]

theorem besqTransition_apply_of_nonneg {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x)
    (t : Time) (ht : 0 < t) :
    besqTransition ν t x = densityOn volume (Ioi 0) (besqDensity ν t x) := by
  rw [besqTransition, ite_eq_right (ne_of_gt ht), Kernel.piecewise_apply,
    ite_eq_left (show x ∈ Ici 0 from hx),
    besqDensityKernel_apply hν]

theorem besqTransition_apply_of_neg (ν : ℝ) {x : ℝ} (hx : x < 0) (t : Time) :
    besqTransition ν t x = Measure.dirac x := by
  by_cases ht : t = 0
  · subst t
    simp [besqTransition_zero, Kernel.id_apply]
  · rw [besqTransition, ite_eq_right ht, Kernel.piecewise_apply,
      ite_eq_right (show x ∉ Ici 0 from not_le.mpr hx)]
    exact Kernel.id_apply x

theorem isMarkovKernel_besqTransition {ν : ℝ} (hν : 0 ≤ ν) (t : Time) :
    IsMarkovKernel (besqTransition ν t) where
  isProbabilityMeasure x := by
    by_cases ht : t = 0
    · subst t
      rw [besqTransition_zero]
      infer_instance
    · by_cases hx : 0 ≤ x
      · rw [besqTransition_apply_of_nonneg hν hx t
          (lt_of_le_of_ne (show 0 ≤ t by positivity) (Ne.symm ht))]
        exact isProbabilityMeasure_besqDensity hν hx t
          (lt_of_le_of_ne (show 0 ≤ t by positivity) (Ne.symm ht))
      · rw [besqTransition_apply_of_neg ν (lt_of_not_ge hx)]
        infer_instance

theorem hasDensityOn_besqTransition {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x)
    (t : Time) (ht : 0 < t) :
    HasDensityOn (besqTransition ν t x) volume (Ioi 0) (besqDensity ν t x) := by
  rw [besqTransition_apply_of_nonneg hν hx t ht]
  exact hasDensityOn_besqDensity hν hx t ht

theorem lintegral_besqTransition_laplace {ν x u : ℝ}
    (hν : 0 ≤ ν) (hx : 0 ≤ x) (hu : 0 ≤ u) (t : Time) (ht : 0 < t) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (-u * y)) ∂besqTransition ν t x) =
      ENNReal.ofReal ((1 + 2 * (t : ℝ) * u)^(-ν - 1) *
        Real.exp (-x * u / (1 + 2 * (t : ℝ) * u))) := by
  rw [besqTransition_apply_of_nonneg hν hx t ht, densityOn,
    lintegral_withDensity_eq_lintegral_mul _
      (continuous_besqDensity hν t x).measurable.ennreal_ofReal (by fun_prop)]
  have heq : (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (besqDensity ν t x y) *
      ENNReal.ofReal (Real.exp (-u * y))) =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u * y) * besqDensity ν t x y) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    rw [mul_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp only [Pi.mul_apply]
  rw [heq]
  exact lintegral_besqDensity_laplace hν hx hu t ht

private noncomputable def laplaceProbe : ℝ≥0 →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ≥0 => Real.exp (-(x : ℝ)))
    (by fun_prop) 1 (fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr x.prop))

private theorem laplaceProbe_pow (n : ℕ) (x : ℝ≥0) :
    (laplaceProbe x)^n = Real.exp (-(n : ℝ) * (x : ℝ)) := by
  change (Real.exp (-(x : ℝ)))^n = _
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- Laplace functions separate finite measures on the nonnegative half-line.
The algebra generated by `exp(-x)` separates points and consists of bounded
continuous functions, so Mathlib's finite-measure Stone--Weierstrass theorem applies. -/
theorem measure_eq_of_laplace_nnreal {μ η : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (hLap : ∀ u : ℝ, 0 ≤ u →
      (∫ x, Real.exp (-u * (x : ℝ)) ∂μ) = ∫ x, Real.exp (-u * (x : ℝ)) ∂η) : μ = η := by
  let A : StarSubalgebra ℝ (ℝ≥0 →ᵇ ℝ) :=
    { Algebra.adjoin ℝ {laplaceProbe} with
      star_mem' := by
        intro f hf
        have heq : star f = f := by ext x; change star (f x) = f x; exact star_trivial _
        rwa [heq] }
  have hsep : (A.map (BoundedContinuousFunction.toContinuousMapStarₐ ℝ)).SeparatesPoints := by
    intro x y hxy
    refine ⟨laplaceProbe, ?_, ?_⟩
    · refine ⟨BoundedContinuousFunction.toContinuousMapStarₐ ℝ laplaceProbe, ?_, rfl⟩
      exact StarSubalgebra.mem_map.mpr ⟨laplaceProbe, Algebra.self_mem_adjoin_singleton ℝ laplaceProbe, rfl⟩
    · change Real.exp (-(x : ℝ)) ≠ Real.exp (-(y : ℝ))
      intro heq
      apply hxy
      apply Subtype.ext
      exact neg_injective (Real.exp_injective heq)
  have hpoly (p : ℝ[X]) :
      (∫ x, (Polynomial.aeval laplaceProbe p) x ∂μ) =
        ∫ x, (Polynomial.aeval laplaceProbe p) x ∂η := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      change (∫ x, (Polynomial.aeval laplaceProbe p) x + (Polynomial.aeval laplaceProbe q) x ∂μ) =
        ∫ x, (Polynomial.aeval laplaceProbe p) x + (Polynomial.aeval laplaceProbe q) x ∂η
      rw [integral_add ((Polynomial.aeval laplaceProbe p).integrable μ)
        ((Polynomial.aeval laplaceProbe q).integrable μ),
        integral_add ((Polynomial.aeval laplaceProbe p).integrable η)
          ((Polynomial.aeval laplaceProbe q).integrable η), hp, hq]
    | monomial n r =>
      rw [Polynomial.aeval_monomial]
      change (∫ x, r * (laplaceProbe x)^n ∂μ) = ∫ x, r * (laplaceProbe x)^n ∂η
      rw [integral_const_mul, integral_const_mul]
      simp only [laplaceProbe_pow]
      rw [hLap (n : ℝ) (Nat.cast_nonneg n)]
  apply ext_of_forall_mem_subalgebra_integral_eq_of_polish hsep
  intro f hf
  change f ∈ Algebra.adjoin ℝ {laplaceProbe} at hf
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hf
  obtain ⟨p, rfl⟩ := hf
  exact hpoly p

/-- Laplace uniqueness for finite real measures concentrated on `[0,∞)`. -/
theorem measure_eq_of_laplace_nonneg {μ η : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hη : ∀ᵐ x ∂η, 0 ≤ x)
    (hLap : ∀ u : ℝ, 0 ≤ u →
      (∫⁻ x, ENNReal.ofReal (Real.exp (-u * x)) ∂μ) =
        ∫⁻ x, ENNReal.ofReal (Real.exp (-u * x)) ∂η) : μ = η := by
  have hNN : Measurable Real.toNNReal := by fun_prop
  have hreal (u : ℝ) (hu : 0 ≤ u) :
      (∫ x, Real.exp (-u * x) ∂μ) = ∫ x, Real.exp (-u * x) ∂η := by
    rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall (fun x => (Real.exp_pos _).le)) (by fun_prop),
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall (fun x => (Real.exp_pos _).le)) (by fun_prop), hLap u hu]
  have hmapped : μ.map Real.toNNReal = η.map Real.toNNReal := by
    apply measure_eq_of_laplace_nnreal
    intro u hu
    rw [integral_map hNN.aemeasurable (by fun_prop),
      integral_map hNN.aemeasurable (by fun_prop)]
    calc
      _ = ∫ x, Real.exp (-u * x) ∂μ := integral_congr_ae (hμ.mono (fun x hx => by
        simp only [Real.coe_toNNReal x hx]))
      _ = ∫ x, Real.exp (-u * x) ∂η := hreal u hu
      _ = _ := integral_congr_ae (hη.mono (fun x hx => by
        simp only [Real.coe_toNNReal x hx]))
  have hmaps := congrArg (fun ρ : Measure ℝ≥0 => ρ.map ((↑) : ℝ≥0 → ℝ)) hmapped
  rw [Measure.map_map measurable_coe_nnreal_real hNN,
    Measure.map_map measurable_coe_nnreal_real hNN] at hmaps
  have hμmap : μ.map (((↑) : ℝ≥0 → ℝ) ∘ Real.toNNReal) = μ := by
    change μ.map (fun x : ℝ => (Real.toNNReal x : ℝ)) = μ
    rw [Measure.map_congr (hμ.mono (fun x hx => Real.coe_toNNReal x hx)), Measure.map_id']
  have hηmap : η.map (((↑) : ℝ≥0 → ℝ) ∘ Real.toNNReal) = η := by
    change η.map (fun x : ℝ => (Real.toNNReal x : ℝ)) = η
    rw [Measure.map_congr (hη.mono (fun x hx => Real.coe_toNNReal x hx)), Measure.map_id']
  rwa [hμmap, hηmap] at hmaps

theorem ae_nonneg_besqTransition {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x) (t : Time) :
    ∀ᵐ y ∂besqTransition ν t x, 0 ≤ y := by
  by_cases ht : t = 0
  · subst t
    rw [besqTransition_zero, Kernel.id_apply]
    exact (ae_dirac_iff measurableSet_Ici).mpr hx
  · rw [besqTransition_apply_of_nonneg hν hx t
      (lt_of_le_of_ne (show 0 ≤ t by positivity) (Ne.symm ht)), densityOn]
    exact (withDensity_absolutelyContinuous _ _).ae_le
      ((ae_restrict_mem measurableSet_Ioi).mono (fun y hy => hy.le))

theorem lintegral_besqTransition_laplace_all {ν x u : ℝ}
    (hν : 0 ≤ ν) (hx : 0 ≤ x) (hu : 0 ≤ u) (t : Time) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (-u * y)) ∂besqTransition ν t x) =
      ENNReal.ofReal ((1 + 2 * (t : ℝ) * u)^(-ν - 1) *
        Real.exp (-x * u / (1 + 2 * (t : ℝ) * u))) := by
  by_cases ht : t = 0
  · subst t
    rw [besqTransition_zero, Kernel.id_apply, lintegral_dirac]
    simp only [NNReal.coe_zero, mul_zero, zero_mul, add_zero, Real.one_rpow, one_mul, div_one]
    congr 1
    congr 1
    ring
  · exact lintegral_besqTransition_laplace hν hx hu t
      (lt_of_le_of_ne (show 0 ≤ t by positivity) (Ne.symm ht))

theorem lintegral_comp_besqTransition_laplace {ν x u : ℝ}
    (hν : 0 ≤ ν) (hx : 0 ≤ x) (hu : 0 ≤ u) (s t : Time) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (-u * y)) ∂((besqTransition ν t).comp (besqTransition ν s)) x) =
      ENNReal.ofReal ((1 + 2 * ((s + t : Time) : ℝ) * u)^(-ν - 1) *
        Real.exp (-x * u / (1 + 2 * ((s + t : Time) : ℝ) * u))) := by
  let D : ℝ := 1 + 2 * (t : ℝ) * u
  let E : ℝ := 1 + 2 * (s : ℝ) * (u / D)
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hprod : D * E = 1 + 2 * ((s + t : Time) : ℝ) * u := by
    dsimp [E]
    dsimp [D]
    field_simp [hD.ne']
    ring
  have hexp : -x * (u / D) / E = -x * u / (1 + 2 * ((s + t : Time) : ℝ) * u) := by
    rw [← hprod]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hae : (fun y : ℝ => ∫⁻ z, ENNReal.ofReal (Real.exp (-u * z)) ∂besqTransition ν t y) =ᵐ[
      besqTransition ν s x]
      (fun y : ℝ => ENNReal.ofReal (D^(-ν - 1)) * ENNReal.ofReal (Real.exp (-(u / D) * y))) := by
    filter_upwards [ae_nonneg_besqTransition hν hx s] with y hy
    rw [lintegral_besqTransition_laplace_all hν hy hu t]
    change ENNReal.ofReal (D^(-ν - 1) * Real.exp (-y * u / D)) = _
    rw [show -y * u / D = -(u / D) * y by ring,
      ENNReal.ofReal_mul (Real.rpow_nonneg hD.le _)]
  rw [Kernel.lintegral_comp _ _ _ (by fun_prop), lintegral_congr_ae hae,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_besqTransition_laplace_all hν hx (div_nonneg hu hD.le) s]
  change ENNReal.ofReal (D^(-ν - 1)) *
    ENNReal.ofReal (E^(-ν - 1) * Real.exp (-x * (u / D) / E)) = _
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hD.le _)]
  congr 1
  rw [← mul_assoc, ← Real.mul_rpow hD.le hE.le, hprod, hexp]

/-- Chapman--Kolmogorov for the actual density, proved by Laplace uniqueness. -/
theorem besqTransition_add {ν : ℝ} (hν : 0 ≤ ν) (s t : Time) :
    besqTransition ν (s + t) = (besqTransition ν t).comp (besqTransition ν s) := by
  have := isMarkovKernel_besqTransition hν s
  have := isMarkovKernel_besqTransition hν t
  have := isMarkovKernel_besqTransition hν (s + t)
  apply Kernel.ext
  intro x
  by_cases hx : 0 ≤ x
  · apply measure_eq_of_laplace_nonneg (ae_nonneg_besqTransition hν hx (s + t))
    · apply Kernel.ae_comp_of_ae_ae measurableSet_Ici
      exact (ae_nonneg_besqTransition hν hx s).mono (fun y hy => ae_nonneg_besqTransition hν hy t)
    · intro u hu
      rw [lintegral_besqTransition_laplace_all hν hx hu,
        lintegral_comp_besqTransition_laplace hν hx hu]
  · have hxneg : x < 0 := lt_of_not_ge hx
    rw [besqTransition_apply_of_neg ν hxneg, Kernel.comp_apply,
      besqTransition_apply_of_neg ν hxneg, Measure.dirac_bind (Kernel.measurable _),
      besqTransition_apply_of_neg ν hxneg]

/-- The normalized BESQ density defines a genuine Markov semigroup on real
states; its restriction to nonnegative starts has equation (2) as density. -/
noncomputable def besqMarkovSemigroup (ν : ℝ) (hν : 0 ≤ ν) : MarkovSemigroup ℝ where
  kernel := besqTransition ν
  isMarkov := isMarkovKernel_besqTransition hν
  zero := besqTransition_zero ν
  add := besqTransition_add hν

theorem besqMarkovSemigroup_hasDensity {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x)
    (t : Time) (ht : 0 < t) :
    HasDensityOn ((besqMarkovSemigroup ν hν).kernel t x) volume (Ioi 0) (besqDensity ν t x) :=
  hasDensityOn_besqTransition hν hx t ht

end MatrixBMDrift
