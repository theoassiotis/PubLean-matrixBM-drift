module

public import MatrixBMDrift.MatrixGaussian
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

open MeasureTheory ProbabilityTheory WithLp
open scoped BigOperators Matrix NNReal

namespace MatrixBMDrift

noncomputable section

private abbrev MatrixEuclidean (k n : ℕ) :=
  EuclideanSpace ℝ ((Fin k × Fin n) × Bool)

private def complexCoordinateLinearEquiv (k n : ℕ) :
    (((Fin k × Fin n) × Bool) → ℝ) ≃ₗ[ℝ] CMatrix k n where
  toFun := complexCoordinates
  invFun := realCoordinate
  left_inv x := funext (realCoordinate_complexCoordinates x)
  right_inv := complexCoordinates_realCoordinate
  map_add' x y := by
    apply Matrix.ext
    intro i j
    exact Complex.ext rfl rfl
  map_smul' c x := by
    apply Matrix.ext
    intro i j
    apply Complex.ext
    · simp only [complexCoordinates, Matrix.of_apply, Matrix.smul_apply, Complex.smul_re,
        Pi.smul_apply, RingHom.id_apply]
    · simp only [complexCoordinates, Matrix.of_apply, Matrix.smul_apply, Complex.smul_im,
        Pi.smul_apply, RingHom.id_apply]

private def matrixCoordinates (k n : ℕ) : MatrixEuclidean k n ≃ₗ[ℝ] CMatrix k n :=
  (WithLp.linearEquiv 2 ℝ _).trans (complexCoordinateLinearEquiv k n)

private theorem measurable_matrixCoordinates (k n : ℕ) : Measurable (matrixCoordinates k n) :=
  measurable_complexCoordinates.comp (WithLp.measurable_ofLp 2 _)

private theorem driftEnergy_matrixCoordinates {k n : ℕ} (x : MatrixEuclidean k n) :
    driftEnergy (matrixCoordinates k n x) = ‖x‖ ^ 2 := by
  rw [← sum_realCoordinate_sq, EuclideanSpace.real_norm_sq_eq]
  simp [matrixCoordinates, complexCoordinateLinearEquiv]

private theorem unitary_conjTranspose_mul {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U.val)ᴴ * U.val = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp U.property

private theorem unitary_mul_conjTranspose {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    U.val * (U.val)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp U.property

private def unitaryMatrixActionLinearEquiv {k n : ℕ}
    (U : Matrix.unitaryGroup (Fin k) ℂ) (V : Matrix.unitaryGroup (Fin n) ℂ) :
    CMatrix k n ≃ₗ[ℝ] CMatrix k n where
  toFun A := U.val * A * V.val
  invFun A := (U.val)ᴴ * A * (V.val)ᴴ
  left_inv A := by
    change (U.val)ᴴ * (U.val * A * V.val) * (V.val)ᴴ = A
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, unitary_conjTranspose_mul,
      Matrix.one_mul, Matrix.mul_assoc A, unitary_mul_conjTranspose, Matrix.mul_one]
  right_inv A := by
    change U.val * ((U.val)ᴴ * A * (V.val)ᴴ) * V.val = A
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, unitary_mul_conjTranspose,
      Matrix.one_mul, Matrix.mul_assoc A, unitary_conjTranspose_mul, Matrix.mul_one]
  map_add' A B := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- Left and right unitary multiplication preserve the real Gaussian energy. -/
theorem driftEnergy_unitary {k n : ℕ}
    (U : Matrix.unitaryGroup (Fin k) ℂ) (V : Matrix.unitaryGroup (Fin n) ℂ) (A : CMatrix k n) :
    driftEnergy (U.val * A * V.val) = driftEnergy A := by
  apply Complex.ofReal_injective
  simp only [ofReal_driftEnergy, Matrix.conjTranspose_mul]
  have h : (Aᴴ * (U.val)ᴴ) * (U.val * A) = Aᴴ * A := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U.val)ᴴ, unitary_conjTranspose_mul,
      Matrix.one_mul]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Aᴴ * (U.val)ᴴ), h,
    Matrix.trace_mul_comm (V.val)ᴴ, Matrix.mul_assoc, unitary_mul_conjTranspose,
    Matrix.mul_one]

private def unitaryCoordinateIsometry {k n : ℕ}
    (U : Matrix.unitaryGroup (Fin k) ℂ) (V : Matrix.unitaryGroup (Fin n) ℂ) :
    MatrixEuclidean k n ≃ₗᵢ[ℝ] MatrixEuclidean k n where
  toLinearEquiv := (matrixCoordinates k n).trans
    ((unitaryMatrixActionLinearEquiv U V).trans (matrixCoordinates k n).symm)
  norm_map' x := by
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
    simp only [← driftEnergy_matrixCoordinates, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
    exact driftEnergy_unitary U V (matrixCoordinates k n x)

private theorem matrixGaussian_eq_stdGaussian_map (k n : ℕ) (t : Time) :
    matrixGaussian k n t =
      (stdGaussian (MatrixEuclidean k n)).map (fun z => Real.sqrt (t : ℝ) • matrixCoordinates k n z) := by
  let c : ℝ := Real.sqrt (t : ℝ)
  let S : (((Fin k × Fin n) × Bool) → ℝ) → ((Fin k × Fin n) × Bool) → ℝ :=
    fun z i => c * z i
  have hS : Measurable S := by
    unfold S
    fun_prop
  have hn : (NNReal.mk (c ^ 2) (sq_nonneg _)) = t :=
    NNReal.eq (Real.sq_sqrt t.coe_nonneg)
  have hpi : (Measure.pi (fun _ : (Fin k × Fin n) × Bool => gaussianReal 0 1)).map S =
      Measure.pi (fun _ : (Fin k × Fin n) × Bool => gaussianReal 0 t) := by
    have hscale : (gaussianReal 0 1).map (c * ·) = gaussianReal 0 t := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one, hn]
    let _ (i : (Fin k × Fin n) × Bool) :
        IsProbabilityMeasure ((gaussianReal 0 1).map (c * ·)) := by
      rw [hscale]
      infer_instance
    rw [Measure.pi_map_pi (f := fun _ => (c * ·)) (fun _ => by fun_prop), hscale]
  have hcm : Measurable (fun z => c • matrixCoordinates k n z) :=
    (measurable_matrixCoordinates k n).const_smul c
  rw [matrixGaussian, ← hpi, Measure.map_map measurable_complexCoordinates hS,
    ← map_pi_eq_stdGaussian, Measure.map_map hcm (WithLp.measurable_toLp 2 _)]
  congr 1
  funext x
  exact (complexCoordinateLinearEquiv k n).map_smul c x

/-- The centered complex matrix Gaussian is invariant under left and right
unitary multiplication, including the degenerate Gaussian at time zero. -/
theorem matrixGaussian_map_unitary {k n : ℕ} (t : Time)
    (U : Matrix.unitaryGroup (Fin k) ℂ) (V : Matrix.unitaryGroup (Fin n) ℂ) :
    (matrixGaussian k n t).map (fun A => U.val * A * V.val) = matrixGaussian k n t := by
  let c := Real.sqrt (t : ℝ)
  let e := unitaryCoordinateIsometry U V
  let f : MatrixEuclidean k n → CMatrix k n := fun z => c • matrixCoordinates k n z
  have hf : Measurable f := (measurable_matrixCoordinates k n).const_smul c
  have he : Measurable e := e.continuous.measurable
  have hA : Measurable (fun A : CMatrix k n => U.val * A * V.val) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  rw [matrixGaussian_eq_stdGaussian_map]
  calc
    _ = (stdGaussian (MatrixEuclidean k n)).map (f ∘ e) := by
      rw [Measure.map_map hA hf]
      congr 1
      funext x
      change unitaryMatrixActionLinearEquiv U V (c • matrixCoordinates k n x) =
        c • matrixCoordinates k n (e x)
      rw [LinearEquiv.map_smul]
      rfl
    _ = ((stdGaussian (MatrixEuclidean k n)).map e).map f :=
      (Measure.map_map hf he).symm
    _ = _ := congrArg (fun μ => μ.map f) (stdGaussian_map e)

end
end MatrixBMDrift
