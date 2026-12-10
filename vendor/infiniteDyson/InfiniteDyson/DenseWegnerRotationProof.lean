module

public import InfiniteDyson.DenseWegnerAPSSFinal
public import InfiniteDyson.DenseWegnerGaussianRotation
public import InfiniteDyson.DenseWegnerQuarticSmallValue
public import InfiniteDyson.DenseWegnerRotationPolynomial

/-! The exact Gaussian quadratic estimate needed in Theorem A, proved by
averaging the rational rotation of two independent Gaussian samples.
The proof specializes the root-count argument of Kane, arXiv:1104.1209,
Lemma 9, to the derivative of a quadratic form. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace InfiniteDyson

noncomputable section

private theorem denseGaussianQuadratic_cone_bound {ι : Type*} [Fintype ι]
    (d b : ι → ℝ) (a r : ℝ) (hr : 2 ≤ r) :
    let E := EuclideanSpace ℝ ι
    let A : Set E := {g | 0 < |(∑ i, d i * (g i + b i)^2) - a| ∧
      r * |(∑ i, d i * (g i + b i)^2) - a| ≤ Real.sqrt (∑ i, (d i)^2 * (g i + b i)^2)}
    stdGaussian E A ≤ ENNReal.ofReal ((16 / denseGaussianProbeProbability) / r) := by
  classical
  let E := EuclideanSpace ℝ ι
  let μ := stdGaussian E
  let ν := μ.prod μ
  let q : E → ℝ := fun g => (∑ i, d i * (g i + b i)^2) - a
  let u : E → E := fun g => WithLp.toLp 2 (fun i => d i * (g i + b i))
  let A : Set E := {g | 0 < |q g| ∧ r * |q g| ≤ ‖u g‖}
  have hnorm (g : E) : ‖u g‖ = Real.sqrt (∑ i, (d i)^2 * (g i + b i)^2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [u, Real.norm_eq_abs, mul_pow]
  simp only [← hnorm]
  change μ A ≤ _
  have hCoord (i : ι) : Continuous (fun g : E => g i) :=
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : ι => ℝ))
  have hq : Continuous q := by
    exact (continuous_finsetSum _ fun i _ =>
      (((hCoord i).add_const (b i)).pow 2).const_mul (d i)).sub continuous_const
  have hu : Continuous u := by
    exact (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp
      (continuous_pi fun i => ((hCoord i).add_const (b i)).const_mul (d i))
  have hA : MeasurableSet A := (measurableSet_lt measurable_const hq.abs.measurable).inter
    (measurableSet_le (measurable_const.mul hq.abs.measurable) hu.norm.measurable)
  have hne (g : E) (hg : g ∈ A) : u g ≠ 0 := by
    have hpos : 0 < ‖u g‖ := (mul_pos (by linarith : 0 < r) hg.1).trans_le hg.2
    exact norm_pos_iff.mp hpos
  let probe : Set (E × E) := {z | z.1 ∈ A ∧ ‖u z.1‖ ≤ |inner ℝ (u z.1) z.2|}
  have hProbe : MeasurableSet probe := (hA.preimage measurable_fst).inter
    (measurableSet_le (hu.norm.measurable.comp measurable_fst)
      (((hu.comp continuous_fst).inner continuous_snd).abs.measurable))
  have hLower : ENNReal.ofReal denseGaussianProbeProbability * μ A ≤ ν probe :=
    denseGaussian_probe_cone hu.measurable hA hne
  let rotate : ℝ × (E × E) → E × E := fun w =>
    denseGaussianRotatePair (gaussianRotationCos w.1) (gaussianRotationSin w.1) w.2
  have hCos : Continuous gaussianRotationCos := by
    unfold gaussianRotationCos gaussianRotationDen
    exact (by fun_prop : Continuous (fun t : ℝ => 1 - t^2)).div (by fun_prop)
      (fun t => (gaussianRotationDen_pos t).ne')
  have hSin : Continuous gaussianRotationSin := by
    unfold gaussianRotationSin gaussianRotationDen
    exact (by fun_prop : Continuous (fun t : ℝ => 2 * t)).div (by fun_prop)
      (fun t => (gaussianRotationDen_pos t).ne')
  have hRotate : Continuous rotate := by
    exact (((hCos.comp continuous_fst).smul continuous_snd.fst).add
      ((hSin.comp continuous_fst).smul continuous_snd.snd)).prodMk
      ((((hSin.comp continuous_fst).neg).smul continuous_snd.fst).add
        ((hCos.comp continuous_fst).smul continuous_snd.snd))
  let I := Icc (-1 : ℝ) 1
  let S := {w : ℝ × (E × E) | w.1 ∈ I ∧ rotate w ∈ probe}
  have hS : MeasurableSet S := (measurableSet_Icc.preimage measurable_fst).inter
    (hProbe.preimage hRotate.measurable)
  have hTime (t : ℝ) (ht : t ∈ I) : ν (Prod.mk t ⁻¹' S) = ν probe := by
    have hPres := denseGaussian_rotatePair (E := E) (gaussianRotationCos t)
      (gaussianRotationSin t) (gaussianRotationCos_sq_add_sin_sq t)
    have ht' : Prod.mk t ⁻¹' S =
        (denseGaussianRotatePair (gaussianRotationCos t) (gaussianRotationSin t)) ⁻¹' probe := by
      ext z
      simp [S, ht, rotate]
    rw [ht']
    exact hPres.measure_preimage hProbe.nullMeasurableSet
  have hSlice (z : E × E) :
      volume ((fun t : ℝ => (t,z)) ⁻¹' S) ≤ ENNReal.ofReal (32 / r) := by
    let P := gaussianRotationQuartic d b (fun i => z.1 i) (fun i => z.2 i) a
    refine (measure_mono (t := {t : ℝ | t ∈ I ∧ P.eval t ≠ 0 ∧
      r * |P.eval t| ≤ |P.derivative.eval t|}) ?_).trans ?_
    · intro t ht
      change t ∈ I ∧ rotate (t,z) ∈ probe at ht
      refine ⟨ht.1, ?_⟩
      have hq' := ht.2.1.1
      have hLarge := ht.2.1.2.trans ht.2.2
      have hInner (x y : E) : inner ℝ (u x) y = ∑ i, (d i * (x i + b i)) * y i := by
        change (∑ i, inner ℝ (d i * (x i + b i)) (y i)) = _
        exact Finset.sum_congr rfl (fun _ _ => by simp [mul_comm])
      rw [hInner] at hLarge
      exact gaussianRotationQuartic_large_derivative d b _ _ a r t hr hq' hLarge
        (abs_le.mpr ht.1)
    · exact volume_quartic_large_derivative_ratio P
        (gaussianRotationQuartic_degree d b _ _ a) r (by linarith)
  have hVol : volume I = ENNReal.ofReal 2 := by
    unfold I
    norm_num [Real.volume_Icc]
  have hLeft : volume I * (ENNReal.ofReal denseGaussianProbeProbability * μ A) ≤
      (volume.prod ν) S := by
    rw [Measure.prod_apply hS]
    calc
      _ = ∫⁻ t, I.indicator (fun _ => ENNReal.ofReal denseGaussianProbeProbability * μ A) t := by
        rw [lintegral_indicator_const measurableSet_Icc, mul_comm]
      _ ≤ _ := lintegral_mono fun t => by
        by_cases ht : t ∈ I
        · rw [indicator_of_mem ht, hTime t ht]
          exact hLower
        · rw [indicator_of_notMem ht]
          exact zero_le
  have hRight : (volume.prod ν) S ≤ ENNReal.ofReal (32 / r) := by
    rw [Measure.prod_apply_symm hS]
    exact (lintegral_mono hSlice).trans (by simp)
  have hp := denseGaussianProbeProbability_pos
  have hcommon := hLeft.trans hRight
  rw [hVol, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
    ← ENNReal.ofReal_toReal (measure_ne_top μ A), ← ENNReal.ofReal_mul (by positivity)] at hcommon
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 32 / r)).mp hcommon
  have hRealBound : (μ A).toReal ≤ (16 / denseGaussianProbeProbability) / r := by
    apply (le_div_iff₀ (by linarith : 0 < r)).mpr
    apply (le_div_iff₀ hp).mpr
    have hmul := mul_le_mul_of_nonneg_right hreal (by linarith : 0 ≤ r)
    rw [div_mul_cancel₀ _ (by linarith : r ≠ 0)] at hmul
    nlinarith only [hmul]
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ A)]
  exact ENNReal.ofReal_le_ofReal hRealBound

/-- The diagonal cone estimate of Aizenman et al., (6.5), with one
absolute constant for all finite dimensions, shifts and centers. -/
theorem denseWegnerDiagonalQuadraticTail_rotation : DenseWegnerDiagonalQuadraticTail := by
  refine ⟨max 2 (16 / denseGaussianProbeProbability), by
    exact (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _), ?_⟩
  intro ι _ _ d b a r hr
  let S : Set (ι → ℝ) := {g | 0 < |(∑ i, d i * (g i + b i)^2) - a| ∧
    r * |(∑ i, d i * (g i + b i)^2) - a| ≤ Real.sqrt (∑ i, (d i)^2 * (g i + b i)^2)}
  change (Measure.pi (fun _ : ι => gaussianReal 0 1)) S ≤ _
  have hrp := zero_lt_one.trans_le hr
  by_cases hr₂ : 2 ≤ r
  · have hS : MeasurableSet S := by
      have hq : Continuous (fun g : ι → ℝ => (∑ i, d i * (g i + b i)^2) - a) := by fun_prop
      have hn : Continuous (fun g : ι → ℝ => Real.sqrt (∑ i, (d i)^2 * (g i + b i)^2)) :=
        Real.continuous_sqrt.comp (by fun_prop)
      exact (measurableSet_lt measurable_const hq.abs.measurable).inter
        (measurableSet_le (measurable_const.mul hq.abs.measurable) hn.measurable)
    rw [← stdGaussian_map_ofLp_real ι, Measure.map_apply (WithLp.measurable_ofLp 2 _) hS]
    exact (denseGaussianQuadratic_cone_bound d b a r hr₂).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_max_right _ _) hrp.le))
  · calc
      _ ≤ (1 : ℝ≥0∞) := (measure_mono (Set.subset_univ S)).trans_eq (measure_univ)
      _ ≤ _ := by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        apply (le_div_iff₀ hrp).mpr
        simpa using (le_of_lt (lt_of_not_ge hr₂)).trans (le_max_left _ _)

/-- Theorem A of Assiotis and Li, arXiv:2609.26386v1, with all
proof inputs discharged. -/
theorem theoremA : TheoremA :=
  theoremA_of_APSS_diagonal_tail denseWegnerDiagonalQuadraticTail_rotation


end
end InfiniteDyson
