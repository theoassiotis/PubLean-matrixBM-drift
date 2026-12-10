module

public import InfiniteDyson.FiniteGaussianCylinderDensity
public import InfiniteDyson.FiniteGaussianIncrements

/-!
The unrestricted bounded-Borel Gaussian chamber comparison for the unshifted
finite determinantal martingale representation (Assiotis–Li, arXiv:2609.26386v1,
Theorem 4.5, c = 0). Integrability comes from the actual independent Gaussian
increment law and terminal Vandermonde moments. The actual chamber partition
and chronological sign cancellation are in `FiniteGaussianAntisymmetrization`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped BigOperators NNReal ENNReal Topology Classical

namespace InfiniteDyson

/-- A bounded Borel observable times the terminal Vandermonde is integrable
against the actual chronological Gaussian transition product. -/
theorem integrable_finiteGaussianScalarChainWeight_bounded {m n : ℕ}
    (x : Fin n → ℝ) (v : Fin m → ℝ≥0) (hv : ∀ k, v k ≠ 0)
    (G : (Fin m → Fin n → ℝ) → ℝ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ y, ‖G y‖ ≤ C) :
    Integrable (fun y => finiteScalarChainWeight (fun k a b => gaussianPDFReal a (v k) b) x y * G y) := by
  let flat : (Fin m × Fin n → ℝ) → Fin m → Fin n → ℝ := fun y k i => y (k, i)
  let T : (Fin m × Fin n → ℝ) → Fin m → Fin n → ℝ :=
    fun y => finiteGaussianCumulativeRows x (flat y)
  let H : (Fin m → Fin n → ℝ) → ℝ :=
    fun y => G y * vandermonde (finiteChronologicalTerminalRow m x y)
  have hflat : Measurable flat := by fun_prop
  have hT : Measurable T := (finiteGaussianCumulativeEquiv x).measurable.comp hflat
  have hH : Measurable H := hG.mul
    (continuous_vandermonde.measurable.comp (measurable_finiteChronologicalTerminalRow x))
  have hi := integrable_weighted_finiteGaussian_terminal_vandermonde x v (fun y => G (T y))
    (hG.comp hT) C (fun y => hC (T y))
  have hterm (y : Fin m × Fin n → ℝ) :
      finiteChronologicalTerminalRow m x (T y) = fun i => x i + ∑ k, y (k, i) := by
    dsimp only [T]
    rw [finiteChronologicalTerminalRow_cumulative]
    funext i
    simp only [Pi.add_apply, Finset.sum_apply, flat]
  have hcomp : Integrable (H ∘ T) (Measure.pi (fun a => gaussianReal 0 (v a.1))) := by
    simpa only [H, Function.comp_def, hterm] using hi
  have hmp := (measurePreserving_finiteGaussianCumulativeRows_density x v hv).comp
    (measurePreserving_finiteGaussian_increment_rows v)
  have hweighted : Integrable H ((volume : Measure (Fin m → Fin n → ℝ)).withDensity
      (fun y => ENNReal.ofReal (finiteGaussianChronologicalDensity x v y))) :=
    (hmp.integrable_comp hH.aestronglyMeasurable).mp hcomp
  have hi' := (integrable_withDensity_iff_integrable_smul'
    (measurable_finiteGaussianChronologicalDensity x v).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hweighted
  have hreal (y : Fin m → Fin n → ℝ) :
      (ENNReal.ofReal (finiteGaussianChronologicalDensity x v y)).toReal =
        finiteGaussianChronologicalDensity x v y :=
    ENNReal.toReal_ofReal (finiteGaussianChronologicalDensity_nonneg x v y)
  simp_rw [hreal] at hi'
  simpa only [smul_eq_mul, H, finiteScalarChainWeight_eq_prod, finiteGaussianChronologicalDensity,
    mul_comm, mul_left_comm, mul_assoc] using hi'

/-- Exact chronological chamber antisymmetrization for every bounded Borel
observable symmetric independently in the particle coordinates at each time. -/
theorem integral_finiteGaussianScalarChainWeight_bounded_symmetric {m n : ℕ}
    (x : Fin n → ℝ) (v : Fin m → ℝ≥0) (hv : ∀ k, v k ≠ 0)
    (G : (Fin m → Fin n → ℝ) → ℝ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ y, ‖G y‖ ≤ C)
    (hsym : ∀ (σ : Fin m → Equiv.Perm (Fin n)) y,
      G (finiteRowCoordinatePerm σ y) = G y) :
    (∫ y, finiteScalarChainWeight (fun k a b => gaussianPDFReal a (v k) b) x y * G y) =
      ∫ y in finiteRowStrictChamber m n,
        finiteKilledChainWeight (fun k a b => gaussianPDFReal a (v k) b) x y * G y :=
  integral_finiteScalarChainWeight_symmetric _ x G hsym
    (integrable_finiteGaussianScalarChainWeight_bounded x v hv G hG C hC)

/-- The exact product-heat-density / killed-determinant comparison, including
the signed terminal-to-initial Vandermonde ratio. No integrability premise is
left in this bounded Borel statement. -/
theorem integral_finiteGaussian_chamber_ratio_bounded_symmetric {m n : ℕ}
    (x : Fin n → ℝ) (v : Fin m → ℝ≥0) (hv : ∀ k, v k ≠ 0)
    (G : (Fin m → Fin n → ℝ) → ℝ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ y, ‖G y‖ ≤ C)
    (hsym : ∀ (σ : Fin m → Equiv.Perm (Fin n)) y,
      G (finiteRowCoordinatePerm σ y) = G y) :
    (∫ y, G y * (∏ k, finiteScalarProductKernel (fun a b => gaussianPDFReal a (v k) b)
      (finiteChronologicalPreviousRow x y k) (y k)) *
      vandermonde (finiteChronologicalTerminalRow m x y) / vandermonde x) =
    ∫ y in finiteRowStrictChamber m n, G y * (∏ k, determinantKernel
      (fun a b => gaussianPDFReal a (v k) b) (finiteChronologicalPreviousRow x y k) (y k)) *
      vandermonde (finiteChronologicalTerminalRow m x y) / vandermonde x :=
  integral_finiteScalarChainWeight_symmetric_ratio _ x G hsym
    (integrable_finiteGaussianScalarChainWeight_bounded x v hv G hG C hC)

/-- The determinant-chain side is integrable on the actual product chamber. -/
theorem integrableOn_finiteGaussianKilledChainWeight_bounded_symmetric {m n : ℕ}
    (x : Fin n → ℝ) (v : Fin m → ℝ≥0) (hv : ∀ k, v k ≠ 0)
    (G : (Fin m → Fin n → ℝ) → ℝ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ y, ‖G y‖ ≤ C)
    (hsym : ∀ (σ : Fin m → Equiv.Perm (Fin n)) y,
      G (finiteRowCoordinatePerm σ y) = G y) :
    IntegrableOn (fun y => finiteKilledChainWeight (fun k a b => gaussianPDFReal a (v k) b) x y * G y)
      (finiteRowStrictChamber m n) volume :=
  integrableOn_finiteKilledChainWeight_symmetric _ x G hsym
    (integrable_finiteGaussianScalarChainWeight_bounded x v hv G hG C hC)

end InfiniteDyson
