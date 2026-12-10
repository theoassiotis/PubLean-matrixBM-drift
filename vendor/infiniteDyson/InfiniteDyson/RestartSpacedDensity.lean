module

public import InfiniteDyson.RestartSpacedDensityIdentity

/-! The uniform one-point bound of Proposition 6.23 for arbitrary finite
separated β=2 configurations and their natural canonical encodings. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators Classical Topology

namespace InfiniteDyson

private theorem norm_gaussian_regularized_expectation_le
    (F : ℂ → ℂ) {A θ : ℝ} (_hA : 0 ≤ A)
    (hF : ∀ z, ‖F z‖ ≤ A * Real.exp (θ * ‖z‖ ^ 2))
    (t : ℝ≥0) (ht : t ≠ 0) (hδ : 0 < 1 / (2 * (t : ℝ)) - θ) (q : ℝ) :
    ‖(gaussianPDFReal 0 t q : ℂ) *
      ∫ y : ℝ, F ((q : ℂ) + Complex.I * (y : ℂ)) ∂gaussianReal 0 t‖ ≤
      ((Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹ ^ 2 * A *
        Real.sqrt (Real.pi / (1 / (2 * (t : ℝ)) - θ))) *
          Real.exp (-(1 / (2 * (t : ℝ)) - θ) * q ^ 2) := by
  let δ := 1 / (2 * (t : ℝ)) - θ
  let K := (Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹ ^ 2 * A
  rw [integral_gaussianReal_eq_integral_smul ht, ← integral_const_mul]
  have hp (y : ℝ) :
      ‖(gaussianPDFReal 0 t q : ℂ) *
        (gaussianPDFReal 0 t y • F ((q : ℂ) + Complex.I * (y : ℂ)))‖ ≤
        (K * Real.exp (-δ * q ^ 2)) * Real.exp (-δ * y ^ 2) := by
    rw [norm_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (gaussianPDFReal_nonneg _ _ _), Real.norm_eq_abs,
      abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hF _) (gaussianPDFReal_nonneg _ _ _))
        (gaussianPDFReal_nonneg _ _ _))
    apply le_of_eq
    have hnorm : ‖(q : ℂ) + Complex.I * (y : ℂ)‖ ^ 2 = q ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    rw [hnorm]
    simp only [gaussianPDFReal_def, sub_zero]
    have he : -(q ^ 2) / (2 * (t : ℝ)) + -(y ^ 2) / (2 * (t : ℝ)) +
        θ * (q ^ 2 + y ^ 2) = -δ * q ^ 2 + -δ * y ^ 2 := by dsimp [δ]; ring
    calc
      _ = K * Real.exp (-(q ^ 2) / (2 * (t : ℝ)) + -(y ^ 2) / (2 * (t : ℝ)) +
          θ * (q ^ 2 + y ^ 2)) := by
        rw [Real.exp_add, Real.exp_add]
        dsimp [K]
        ring
      _ = _ := by rw [he, Real.exp_add]; ring
  have hInt := norm_integral_le_of_norm_le
    ((integrable_exp_neg_mul_sq hδ).const_mul (K * Real.exp (-δ * q ^ 2)))
    (Eventually.of_forall hp)
  simp only [integral_const_mul] at hInt
  rw [integral_gaussian] at hInt
  simpa only [integral_const_mul, δ, K, mul_assoc, mul_left_comm, mul_comm] using hInt

/-- Proposition 6.23's bound for every finite node set, uniformly in its size
and its location. The norm bound also controls the real one-point density. -/
theorem exists_spacedFiniteDensity_uniform_bound {d : ℝ} (hd : 0 < d)
    (t : ℝ≥0) (ht : t ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : Finset ℝ, FinsetSpaced X d → ∀ x : ℝ,
      ‖spacedFiniteDensity X t x‖ ≤ C := by
  have htR : 0 < (t : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr ht)
  let θ := 1 / (4 * (t : ℝ))
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hδ : 1 / (2 * (t : ℝ)) - θ = θ := by dsimp [θ]; ring
  obtain ⟨A, hA, hprod⟩ := exists_spacedRegularizedProduct_gaussian_bound hd hθ
  obtain ⟨G, hG, hsum⟩ := exists_spacedShiftedCenter_gaussian_sum_bound hd htR hθ
  let D := ((Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹ ^ 2 * A * Real.sqrt (Real.pi / θ))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D * G + 1, by positivity, ?_⟩
  intro X hX x
  rw [spacedFiniteDensity_eq_shifted X t ht]
  calc
    _ ≤ ∑ a ∈ X,
        ‖(gaussianPDFReal (spacedShiftedCenter X t a) t x : ℂ) *
          ∫ y : ℝ, spacedRegularizedProduct X a
            (((x - spacedShiftedCenter X t a : ℝ) : ℂ) + Complex.I * (y : ℂ)) ∂gaussianReal 0 t‖ :=
      norm_sum_le _ _
    _ ≤ ∑ a ∈ X, D * Real.exp (-θ * (x - spacedShiftedCenter X t a) ^ 2) := by
      apply Finset.sum_le_sum
      intro a ha
      have hb := norm_gaussian_regularized_expectation_le (spacedRegularizedProduct X a)
        hA.le (hprod X hX a ha) t ht (by rw [hδ]; exact hθ) (x - spacedShiftedCenter X t a)
      have hpdf : gaussianPDFReal (spacedShiftedCenter X t a) t x =
          gaussianPDFReal 0 t (x - spacedShiftedCenter X t a) := by
        simp only [gaussianPDFReal_def, sub_zero]
      rw [hpdf]
      simpa only [hδ, D] using hb
    _ = D * ∑ a ∈ X, Real.exp (-θ * (x - spacedShiftedCenter X t a) ^ 2) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ D * G := mul_le_mul_of_nonneg_left (hsum X hX x) hD
    _ ≤ D * G + 1 := by linarith

/-- The uniform β=2 one-point bound for the actual finite heat-dual kernel.
The nodes may be in any order and may include the origin. -/
theorem exists_finiteGaussianHeatDualKernel_spaced_diagonal_bound {d : ℝ} (hd : 0 < d)
    (t : ℝ≥0) (ht : t ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (a : Fin n → ℝ),
      (∀ i j, i ≠ j → d ≤ |a i - a j|) → ∀ x : ℝ,
        ‖finiteGaussianHeatDualKernel a t x t x‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_spacedFiniteDensity_uniform_bound hd t ht
  refine ⟨C, hC, ?_⟩
  intro n a hsep x
  have ha : Function.Injective a := by
    intro i j he
    by_contra hij
    have hs := hsep i j hij
    rw [he, sub_self, abs_zero] at hs
    linarith
  rw [finiteGaussianHeatDualKernel_diagonal_eq_spacedFiniteDensity a ha]
  apply hbound _ ?_ x
  intro u hu v hv huv
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
  exact hsep i j (fun he => huv (congrArg a he))



theorem exists_extendedKernel_finite_spaced_diagonal_bound {d : ℝ} (hd : 0 < d)
    (t : ℝ≥0) (ht : t ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : ℝ) (v : ExtendedInitial b) (ξ : Configuration),
      NaturalData ξ v → ∀ (I : Finset ℤ) (a : ℤ → ℝ),
        ξ.mass = countingMeasure I a →
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → d ≤ |a i - a j|) → ∀ x : ℝ,
          ‖extendedKernel v t x t x‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_finiteGaussianHeatDualKernel_spaced_diagonal_bound hd t ht
  refine ⟨C, hC, ?_⟩
  intro b v ξ hv I a hmass hsep x
  have ha : Set.InjOn a (I : Set ℤ) := by
    intro i hi j hj he
    by_contra hij
    have hs := hsep i hi j hj hij
    rw [he, sub_self, abs_zero] at hs
    linarith
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  rw [v.extendedKernel_eq_finiteGaussianHeatDualKernel_of_naturalData ξ hv I a hmass ha e t t ht ht]
  apply hbound
  intro i j hij
  exact hsep (e i) (e i).property (e j) (e j).property
    (fun he => hij (e.injective (Subtype.ext he)))

end InfiniteDyson
