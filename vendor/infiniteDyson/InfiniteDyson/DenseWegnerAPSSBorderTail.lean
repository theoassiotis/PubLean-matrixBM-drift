module

public import InfiniteDyson.DenseWegnerGaussianCone
public import InfiniteDyson.DenseWegnerSchurOneVector

/-! APSSS's fixed-coordinate conditioning argument for a literal Gaussian
border. The lower block can have any law with the stated almost-sure
invertibility of its deterministic deformation. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix CauchyMoments
open scoped ENNReal NNReal Matrix

namespace InfiniteDyson

abbrev DenseGaussianBorderSample (n : ℕ) :=
  HermitianMatrix n × (ℝ × EuclideanSpace ℂ (Fin n))

private abbrev DenseFixedVector (n : ℕ) := EuclideanSpace ℂ (Fin n)

noncomputable def denseGaussianBorder {n : ℕ} (p : DenseGaussianBorderSample n) :
    HermitianMatrix (n + 1) :=
  hermitianBorder p.1 p.2.1 (WithLp.ofLp p.2.2)

theorem measurable_denseGaussianBorder (n : ℕ) :
    Measurable (@denseGaussianBorder n) :=
  (hermitianBorderMeasurableEquiv n).symm.measurable.comp
    (measurable_fst.prodMk (measurable_snd.fst.prodMk
      ((WithLp.measurable_ofLp 2 (Fin n → ℂ)).comp measurable_snd.snd)))

private theorem add_denseGaussianBorder {n : ℕ} (A : HermitianMatrix (n + 1))
    (p : DenseGaussianBorderSample n) :
    A + denseGaussianBorder p =
      hermitianBorder ((hermitianBorderCoordinates A).1 + p.1)
        (p.2.1 + (hermitianBorderCoordinates A).2.1)
        (WithLp.ofLp (p.2.2 + WithLp.toLp 2 (hermitianBorderCoordinates A).2.2)) := by
  let e := hermitianBorderEquiv n
  apply e.injective
  rw [map_add]
  change hermitianBorderCoordinates A + hermitianBorderCoordinates (denseGaussianBorder p) =
    hermitianBorderCoordinates (hermitianBorder _ _ _)
  simp only [denseGaussianBorder, WithLp.ofLp_add]
  exact Prod.ext rfl (Prod.ext (add_comm _ _) (add_comm _ _))

/-- The first-coordinate estimate is uniform over all diagonal and
off-diagonal deterministic deformations. -/
theorem denseWegner_exists_first_coordinate_gaussian_border_tail
    (hAPSS : DenseWegnerComplexQuadraticTail) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (μ : Measure (HermitianMatrix n)) [IsProbabilityMeasure μ]
      (A : HermitianMatrix (n + 1)),
        (∀ᵐ D ∂μ, IsUnit (((hermitianBorderCoordinates A).1 + D : HermitianMatrix n) :
          Matrix (Fin n) (Fin n) ℂ).det) →
        ∀ r : ℝ, 1 ≤ r →
          (μ.prod ((gaussianReal 0 1).prod (denseComplexGaussianProbe n)))
            {p | r ≤ ‖(((A + denseGaussianBorder p : HermitianMatrix (n + 1)) :
              Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)⁻¹).toEuclideanLin
                (EuclideanSpace.single 0 1)‖} ≤ ENNReal.ofReal (C / r) := by
  obtain ⟨C, hC, hCone⟩ := exists_denseWegnerGaussian_schur_cone_bound hAPSS
  refine ⟨C, hC, ?_⟩
  intro n μ inst A hInv r hr
  let γ := (gaussianReal 0 1).prod (denseComplexGaussianProbe n)
  let e : DenseFixedVector (n + 1) := EuclideanSpace.single 0 1
  let S : Set (DenseGaussianBorderSample n) :=
    {p | r ≤ ‖(((A + denseGaussianBorder p : HermitianMatrix (n + 1)) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)⁻¹).toEuclideanLin e‖}
  have hMatrix : Measurable (fun p : DenseGaussianBorderSample n =>
        (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) +
          (denseGaussianBorder p : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) := by
    apply Measurable.of_eval_matrix
    intro i j
    have hRaw : Measurable (fun p : DenseGaussianBorderSample n =>
        (denseGaussianBorder p : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) :=
      measurable_subtype_coe.comp (measurable_denseGaussianBorder n)
    exact measurable_const.add (hRaw.eval_matrix (i := i) (j := j))
  have hNorm : Measurable (fun p : DenseGaussianBorderSample n =>
      ‖(((A + denseGaussianBorder p : HermitianMatrix (n + 1)) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)⁻¹).toEuclideanLin e‖) :=
    (measurable_matrix_inverse_euclidean_action.comp (hMatrix.prodMk measurable_const)).norm
  have hS : MeasurableSet S := measurableSet_le measurable_const hNorm
  change μ.prod γ S ≤ _
  rw [Measure.prod_apply hS]
  calc
    _ ≤ ∫⁻ _ : HermitianMatrix n, ENNReal.ofReal (C / r) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hInv] with D hD
      let B : HermitianMatrix n := (hermitianBorderCoordinates A).1 + D
      let Q := (B : Matrix (Fin n) (Fin n) ℂ)⁻¹
      let a := (hermitianBorderCoordinates A).2.1
      let b : DenseFixedVector n := WithLp.toLp 2 (hermitianBorderCoordinates A).2.2
      let T : Set (ℝ × DenseFixedVector n) :=
        {p | 0 < |p.1 + a - denseWegnerGaussianQuadraticForm Q (p.2 + b)| ∧
          r * |p.1 + a - denseWegnerGaussianQuadraticForm Q (p.2 + b)| ≤
            1 + ‖Q.toEuclideanLin (p.2 + b)‖}
      have hSub : Prod.mk D ⁻¹' S ⊆ T := by
        intro p hp
        let z := WithLp.ofLp (p.2 + b)
        let M := hermitianBorder B (p.1 + a) z
        have hLarge : r ≤ ‖((M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)⁻¹).toEuclideanLin e‖ := by
          change r ≤ ‖(((A + denseGaussianBorder (D, p) : HermitianMatrix (n + 1)) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)⁻¹).toEuclideanLin e‖ at hp
          rw [add_denseGaussianBorder] at hp
          exact hp
        have hM : IsUnit (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).det := by
          by_contra hNot
          rw [Matrix.nonsing_inv_apply_not_isUnit _ hNot, map_zero, LinearMap.zero_apply, norm_zero] at hLarge
          linarith
        have hSmall := denseWegner_inverse_first_large_implies_schur_small B (p.1 + a) z
          hD hM (by linarith : 0 < r) hLarge
        have hNonzero := denseWegnerSchurScalar_ne_zero B (p.1 + a) z hD hM
        change 0 < |p.1 + a - denseWegnerGaussianQuadraticForm Q (p.2 + b)| ∧
          r * |p.1 + a - denseWegnerGaussianQuadraticForm Q (p.2 + b)| ≤
            1 + ‖Q.toEuclideanLin (p.2 + b)‖
        rw [denseWegnerGaussianQuadraticForm_eq_dotProduct]
        refine ⟨abs_pos.mpr hNonzero, ?_⟩
        have hMul := (le_div_iff₀ (by linarith : 0 < r)).mp hSmall
        simpa only [mul_comm] using hMul
      exact (measure_mono hSub).trans (hCone n Q B.isHermitian.inv b a r hr)
    _ = _ := by simp

end InfiniteDyson
