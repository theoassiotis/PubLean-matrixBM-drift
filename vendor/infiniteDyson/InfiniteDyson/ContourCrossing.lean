module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Joint integrability of the contour-crossing singularity, Lemma 3.6 and (3.6)
 in Assiotis–Li, arXiv:2609.26386v1, §3.2. -/

@[expose] public section

open MeasureTheory Set Metric

namespace InfiniteDyson

noncomputable section

/-- Euclidean coordinates centred at the crossing `(0, σ)`. -/
def crossingCoordinates (σ : ℝ) : (ℝ × ℝ) ≃ᵐ ℂ :=
  (MeasurableEquiv.subRight ((0, σ) : ℝ × ℝ)).trans Complex.measurableEquivRealProd.symm

@[simp] theorem crossingCoordinates_apply (σ : ℝ) (p : ℝ × ℝ) :
    crossingCoordinates σ p = ⟨p.1, p.2 - σ⟩ := by
  simp [crossingCoordinates, MeasurableEquiv.subRight, Equiv.subRight]

/-- The source singularity, with value zero at its single singular point. -/
def crossingSingularity (σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (Real.sqrt (p.1 ^ 2 + (p.2 - σ) ^ 2))⁻¹

theorem crossingSingularity_eq_norm_inv (σ : ℝ) (p : ℝ × ℝ) :
    crossingSingularity σ p = ‖crossingCoordinates σ p‖⁻¹ := by
  simp [crossingSingularity, Complex.norm_def, Complex.normSq_apply, pow_two]

theorem crossingCoordinates_measurePreserving (σ : ℝ) :
    MeasurePreserving (crossingCoordinates σ) volume volume :=
  (Complex.volume_preserving_equiv_real_prod.symm _).comp
    (measurePreserving_sub_right volume ((0, σ) : ℝ × ℝ))

/-- In two dimensions the inverse Euclidean radius is integrable on every disk. -/
theorem integrableOn_norm_inv_ball (R : ℝ) :
    IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (ball 0 R) := by
  rw [integrableOn_fun_norm_addHaar volume]
  simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul]
  apply (integrableOn_const (C := (1 : ℝ)) (measure_Ioo_lt_top.ne)).congr_fun _ measurableSet_Ioo
  intro r hr
  exact (mul_inv_cancel₀ hr.1.ne').symm

/-- Exact polar integral over a two-dimensional disk. -/
theorem integral_norm_inv_ball {R : ℝ} (hR : 0 ≤ R) :
    ∫ z : ℂ in ball 0 R, ‖z‖⁻¹ = 2 * Real.pi * R := by
  have hrad :
      (∫ r : ℝ in Ioi 0, r ^ (Module.finrank ℝ ℂ - 1) •
        ((Iio R).indicator (fun r : ℝ => r⁻¹) r)) = R := by
    simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul]
    calc
      _ = ∫ r : ℝ in Ioi 0, (Iio R).indicator (fun _ => (1 : ℝ)) r := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        by_cases hrR : r < R <;> simp [hrR, mul_inv_cancel₀ hr.ne']
      _ = ∫ r : ℝ in Ioi 0 ∩ Iio R, (1 : ℝ) := by
        rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
        rw [inter_comm]
      _ = R := by
        rw [Ioi_inter_Iio]
        simp [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal hR]
  calc
    _ = ∫ z : ℂ, (Iio R).indicator (fun r : ℝ => r⁻¹) ‖z‖ := by
      rw [← integral_indicator measurableSet_ball]
      apply integral_congr_ae
      filter_upwards with z
      simp [indicator]
    _ = _ := by
      rw [integral_fun_norm_addHaar volume, hrad]
      simp [Complex.finrank_real_complex, measureReal_def, Complex.volume_ball,
        smul_eq_mul]
      ring

/-- A disk in the two real integration variables, centred at `(0, σ)`. -/
def crossingDisk (σ R : ℝ) : Set (ℝ × ℝ) :=
  crossingCoordinates σ ⁻¹' ball (0 : ℂ) R

/-- The crossing square used in equation (3.6). -/
def crossingSquare (σ ρ : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1| < ρ ∧ |p.2 - σ| < ρ}

theorem integrableOn_crossingDisk (σ R : ℝ) :
    IntegrableOn (crossingSingularity σ) (crossingDisk σ R) := by
  have heq : crossingSingularity σ = (fun z : ℂ => ‖z‖⁻¹) ∘ crossingCoordinates σ :=
    funext (crossingSingularity_eq_norm_inv σ)
  rw [heq]
  exact ((crossingCoordinates_measurePreserving σ).integrableOn_comp_preimage
    (crossingCoordinates σ).measurableEmbedding).2 (integrableOn_norm_inv_ball R)

/-- The exact disk calculation behind the source's polar-coordinate argument. -/
theorem integral_crossingDisk (σ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ p in crossingDisk σ R, crossingSingularity σ p = 2 * Real.pi * R := by
  simp_rw [crossingSingularity_eq_norm_inv]
  unfold crossingDisk
  exact ((crossingCoordinates_measurePreserving σ).setIntegral_preimage_emb
    (crossingCoordinates σ).measurableEmbedding (fun z : ℂ => ‖z‖⁻¹) (ball 0 R)).trans
      (integral_norm_inv_ball hR)

theorem crossingSquare_subset_disk (σ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    crossingSquare σ ρ ⊆ crossingDisk σ (Real.sqrt 2 * ρ) := by
  intro p hp
  change crossingCoordinates σ p ∈ ball 0 (Real.sqrt 2 * ρ)
  rw [mem_ball_zero_iff]
  simp only [crossingCoordinates_apply, Complex.norm_def, Complex.normSq_apply]
  simp only [← pow_two]
  apply (Real.sqrt_lt' (mul_pos (Real.sqrt_pos.2 (by norm_num)) hρ)).2
  have hx := sq_lt_sq₀ (abs_nonneg p.1) hρ.le |>.2 hp.1
  have hy := sq_lt_sq₀ (abs_nonneg (p.2 - σ)) hρ.le |>.2 hp.2
  nlinarith [sq_abs p.1, sq_abs (p.2 - σ), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- Joint integrability on the square at a contour crossing. -/
theorem integrableOn_crossingSquare (σ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (crossingSingularity σ) (crossingSquare σ ρ) :=
  (integrableOn_crossingDisk σ _).mono_set (crossingSquare_subset_disk σ hρ)

/-- Equation (3.6), valid for every positive radius and every real crossing height. -/
theorem integral_crossingSquare_le (σ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ p in crossingSquare σ ρ, crossingSingularity σ p ≤
      2 * Real.pi * Real.sqrt 2 * ρ := by
  calc
    _ ≤ ∫ p in crossingDisk σ (Real.sqrt 2 * ρ), crossingSingularity σ p := by
      apply setIntegral_mono_set (integrableOn_crossingDisk σ _)
      · exact Filter.Eventually.of_forall (fun _ => by
          dsimp [crossingSingularity]; positivity)
      · exact Filter.Eventually.of_forall (crossingSquare_subset_disk σ hρ)
    _ = _ := by
      rw [integral_crossingDisk σ (by positivity)]
      ring

/-- The bounded horizontal rectangle from the first assertion of Lemma 3.6. -/
def crossingRectangle (A L : ℝ) : Set (ℝ × ℝ) := Icc (-A) A ×ˢ Icc (-L) L

/-- The singularity is jointly integrable on every bounded rectangle. -/
theorem integrableOn_crossingRectangle (σ A L : ℝ) :
    IntegrableOn (crossingSingularity σ) (crossingRectangle A L) := by
  apply (integrableOn_crossingDisk σ (|A| + |L| + |σ| + 1)).mono_set
  intro p hp
  change crossingCoordinates σ p ∈ ball 0 (|A| + |L| + |σ| + 1)
  rw [mem_ball_zero_iff]
  have hpA : |p.1| ≤ |A| := (abs_le.mpr hp.1).trans (le_abs_self A)
  have hpL : |p.2| ≤ |L| := (abs_le.mpr hp.2).trans (le_abs_self L)
  have hc := Complex.norm_le_abs_re_add_abs_im (crossingCoordinates σ p)
  simp only [crossingCoordinates_apply] at hc ⊢
  have hu : |p.2 - σ| ≤ |p.2| + |σ| := norm_sub_le p.2 σ
  linarith

/-- Lemma 3.6: the joint Lebesgue integral on the horizontal contour truncation is finite.
`IntegrableOn` asserts absolute integrability, including the immaterial value at the crossing. -/
theorem integrableOn_horizontal_crossing (σ L : ℝ) :
    IntegrableOn (crossingSingularity σ)
      (Icc (-Real.sqrt 3) (Real.sqrt 3) ×ˢ Icc (-L) L) :=
  integrableOn_crossingRectangle σ (Real.sqrt 3) L

/-- The polynomial Gaussian factor in the horizontal majorant (3.8). -/
def crossingGaussianWeight (c u : ℝ) : ℝ :=
  (1 + |u|) ^ 2 * Real.exp (-c * u ^ 2)

theorem crossingGaussianWeight_nonneg (c u : ℝ) : 0 ≤ crossingGaussianWeight c u := by
  unfold crossingGaussianWeight
  positivity

theorem continuous_crossingGaussianWeight (c : ℝ) : Continuous (crossingGaussianWeight c) := by
  unfold crossingGaussianWeight
  fun_prop

theorem measurable_crossingSingularity (σ : ℝ) : Measurable (crossingSingularity σ) := by
  unfold crossingSingularity
  fun_prop

/-- Polynomial growth does not obstruct integrability of the Gaussian factor. -/
theorem integrable_crossingGaussianWeight {c : ℝ} (hc : 0 < c) :
    Integrable (crossingGaussianWeight c) := by
  have h0 := integrable_exp_neg_mul_sq hc
  have h2 : Integrable (fun u : ℝ => u ^ 2 * Real.exp (-c * u ^ 2)) := by
    simpa only [Real.rpow_two] using
      (integrable_rpow_mul_exp_neg_mul_sq hc (s := 2) (by norm_num))
  apply ((h0.add h2).const_mul 2).mono'
    (continuous_crossingGaussianWeight c).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun u => by
    rw [Real.norm_of_nonneg (crossingGaussianWeight_nonneg c u)]
    unfold crossingGaussianWeight
    have habs := sq_nonneg (|u| - 1)
    have hb : (1 + |u|) ^ 2 ≤ 2 * (1 + u ^ 2) := by nlinarith [sq_abs u]
    calc
      _ ≤ (2 * (1 + u ^ 2)) * Real.exp (-c * u ^ 2) :=
        mul_le_mul_of_nonneg_right hb (Real.exp_nonneg _)
      _ = _ := by simp only [Pi.add_apply]; ring

/-- The full horizontal majorant in (3.8), apart from its harmless constant `C`. -/
def horizontalCrossingMajorant (c σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  crossingGaussianWeight c p.2 * crossingSingularity σ p

/-- On a bounded rectangle the Gaussian multiplier is continuous and bounded. -/
theorem integrableOn_horizontalCrossingMajorant_rectangle (c σ A L : ℝ) :
    IntegrableOn (horizontalCrossingMajorant c σ) (crossingRectangle A L) := by
  have h := (integrableOn_crossingRectangle σ A L).mul_continuousOn
    ((continuous_crossingGaussianWeight c).comp continuous_snd).continuousOn
    (isCompact_Icc.prod isCompact_Icc)
  unfold horizontalCrossingMajorant
  simpa only [Function.comp_apply, mul_comm] using h

/-- The polynomial Gaussian is integrable on every strip of bounded horizontal width. -/
theorem integrableOn_crossingGaussianWeight_strip {c : ℝ} (hc : 0 < c) (A : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => crossingGaussianWeight c p.2)
      (Icc (-A) A ×ˢ univ) := by
  have h := (integrableOn_const (C := (1 : ℝ)) (μ := volume) (s := Icc (-A) A)
    measure_Icc_lt_top.ne).mul_prod (integrable_crossingGaussianWeight hc)
  change Integrable _ ((volume.prod volume).restrict (Icc (-A) A ×ˢ univ))
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  simpa only [one_mul] using h

/-- Away from a bounded vertical neighbourhood the crossing singularity is at most one. -/
theorem crossingSingularity_le_one (σ : ℝ) {p : ℝ × ℝ}
    (hp : |σ| + 1 ≤ |p.2|) : crossingSingularity σ p ≤ 1 := by
  have ht : |p.2| ≤ |p.2 - σ| + |σ| := by
    simpa only [sub_add_cancel] using abs_add_le (p.2 - σ) σ
  have hu : 1 ≤ |p.2 - σ| := by linarith
  have hn : |p.2 - σ| ≤ ‖crossingCoordinates σ p‖ := by
    simpa only [crossingCoordinates_apply] using Complex.abs_im_le_norm (crossingCoordinates σ p)
  rw [crossingSingularity_eq_norm_inv]
  exact inv_le_one_of_one_le₀ (hu.trans hn)

/-- The full right-hand side of (3.8) is jointly absolutely integrable on
`[-A,A] × ℝ`. This includes the contour width `A = √3`. -/
theorem integrableOn_horizontalCrossingMajorant {c : ℝ} (hc : 0 < c) (σ A : ℝ) :
    IntegrableOn (horizontalCrossingMajorant c σ) (Icc (-A) A ×ˢ univ) := by
  let S := Icc (-A) A ×ˢ (univ : Set ℝ)
  let K := crossingRectangle A (|σ| + 1)
  have hK : IntegrableOn (horizontalCrossingMajorant c σ) K :=
    integrableOn_horizontalCrossingMajorant_rectangle c σ A (|σ| + 1)
  have htail : IntegrableOn (horizontalCrossingMajorant c σ) (S \ K) := by
    apply ((integrableOn_crossingGaussianWeight_strip hc A).mono_set sdiff_subset).mono'
    · exact ((continuous_crossingGaussianWeight c).measurable.comp measurable_snd).mul
        (measurable_crossingSingularity σ) |>.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (by
        exact (measurableSet_Icc.prod MeasurableSet.univ).diff
          (measurableSet_Icc.prod measurableSet_Icc))] with p hp
      have hσ : |σ| + 1 ≤ |p.2| := by
        have hn : p.2 ∉ Icc (-(|σ| + 1)) (|σ| + 1) := by
          intro hn
          exact hp.2 ⟨hp.1.1, hn⟩
        have := not_le.mp (fun h => hn (abs_le.mp h))
        exact this.le
      have hsing := crossingSingularity_le_one σ hσ
      rw [Real.norm_of_nonneg (by
        unfold horizontalCrossingMajorant crossingSingularity
        exact mul_nonneg (crossingGaussianWeight_nonneg _ _) (by positivity))]
      exact mul_le_of_le_one_right (crossingGaussianWeight_nonneg _ _) hsing
  apply (hK.union htail).mono_set
  intro p hp
  by_cases h : p ∈ K
  · exact Or.inl h
  · exact Or.inr ⟨hp, h⟩

/-- The source formula (3.8) on its exact horizontal domain. -/
theorem integrableOn_horizontal_majorant_source {c : ℝ} (hc : 0 < c) (σ : ℝ) :
    IntegrableOn
      (fun p : ℝ × ℝ =>
        (1 + |p.2|) ^ 2 * Real.exp (-c * p.2 ^ 2) /
          Real.sqrt (p.1 ^ 2 + (p.2 - σ) ^ 2))
      (Icc (-Real.sqrt 3) (Real.sqrt 3) ×ˢ univ) := by
  have heq : horizontalCrossingMajorant c σ =
      (fun p : ℝ × ℝ =>
        (1 + |p.2|) ^ 2 * Real.exp (-c * p.2 ^ 2) /
          Real.sqrt (p.1 ^ 2 + (p.2 - σ) ^ 2)) := by
    funext p
    simp [horizontalCrossingMajorant, crossingGaussianWeight, crossingSingularity, div_eq_mul_inv]
  rw [← heq]
  exact integrableOn_horizontalCrossingMajorant hc σ (Real.sqrt 3)

end
end InfiniteDyson
