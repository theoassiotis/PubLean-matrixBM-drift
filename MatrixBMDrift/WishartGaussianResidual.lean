module

public import MatrixBMDrift.WishartGaussianColumn

/-! The least-squares residual of an independent Gaussian column is
the orthogonal projection onto the complement of the preceding columns. -/

@[expose] public section
noncomputable section

open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped InnerProductSpace

namespace MatrixBMDrift

private def readWishartColumn {k : ℕ} (v : CMatrix k 1) : EuclideanSpace ℂ (Fin k) :=
  toLp 2 (fun i => v i 0)

private theorem readWishartColumn_mul {k n : ℕ} (A : CMatrix k n) (v : CMatrix n 1) :
    readWishartColumn (A * v) = A.toEuclideanLin (readWishartColumn v) := rfl

private theorem readWishartColumn_energy {k : ℕ} (v : CMatrix k 1) :
    ‖readWishartColumn v‖^2 = driftEnergy v := by
  simp [EuclideanSpace.norm_sq_eq, readWishartColumn, driftEnergy, Complex.normSq_eq_norm_sq]

/-- At full preceding column rank, the actual new Gaussian column has
the exact Schur-residual Gamma law. -/
theorem matrixGaussian_wishartColumnResidual_energy_gamma {k n : ℕ} (A : CMatrix k n)
    [Invertible (Aᴴ * A)] (hn : n < k) {t : Time} (ht : 0 < t) :
    (matrixGaussian k 1 t).map (fun v => driftEnergy (wishartColumnResidual A v)) =
      gammaMeasure ((k - n : ℕ) : ℝ) ((2 * (t : ℝ))⁻¹) := by
  let U := A.toEuclideanLin.range
  let S := Uᗮ.restrictScalars ℝ
  have hinj : Function.Injective A.toEuclideanLin := by
    apply Function.LeftInverse.injective (g := ((Aᴴ * A)⁻¹ * Aᴴ).toEuclideanLin)
    intro v
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_assoc,
      Matrix.inv_mul_of_invertible, Matrix.toLpLin_one, LinearMap.id_apply]
  have hU : Module.finrank ℂ U = n := by
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]
  have hS : Module.finrank ℂ Uᗮ = k - n := by
    have h := U.finrank_add_finrank_orthogonal
    rw [hU, finrank_euclideanSpace_fin] at h
    omega
  have hn' : k - n - 1 + 1 = k - n := by omega
  let eComplex := ((stdOrthonormalBasis ℂ Uᗮ).reindex (finCongr (hS.trans hn'.symm))).repr
  let e : S ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (k - n - 1 + 1)) :=
    { eComplex.toLinearEquiv.restrictScalars ℝ with norm_map' := eComplex.norm_map }
  have hp (v : CMatrix k 1) :
      S.starProjection (readWishartColumn v) =
        readWishartColumn (wishartColumnResidual A v) := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := S) ?_ ?_
    · change readWishartColumn (wishartColumnResidual A v) ∈ Uᗮ
      rw [LinearMap.orthogonal_range, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        LinearMap.mem_ker, ← readWishartColumn_mul, wishartColumnResidual_orthogonal]
      rfl
    · intro y hy
      have hy' : y ∈ Uᗮ := hy
      have hdiff : readWishartColumn v - readWishartColumn (wishartColumnResidual A v) ∈ U := by
        refine ⟨readWishartColumn ((Aᴴ * A)⁻¹ * (Aᴴ * v)), ?_⟩
        rw [← readWishartColumn_mul]
        apply WithLp.ofLp_injective
        funext i
        simp [readWishartColumn, wishartColumnResidual]
      have hz := (Submodule.mem_orthogonal U y).mp hy' _ hdiff
      have hre : ∀ x y : EuclideanSpace ℂ (Fin k),
          ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
        intro x y
        simp only [PiLp.inner_apply]
        exact (Complex.re_sum _ _).symm
      rw [hre, hz, Complex.zero_re]
  convert matrixGaussian_column_projected_norm_sq_gamma k S (k - n - 1) e ht using 1
  · congr 1
    funext v
    change driftEnergy (wishartColumnResidual A v) = ‖S.starProjection (readWishartColumn v)‖^2
    rw [hp, readWishartColumn_energy]
  · have hshape : ((k - n : ℕ) : ℝ) = ((k - n - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast hn'.symm
    rw [hshape]

end MatrixBMDrift
