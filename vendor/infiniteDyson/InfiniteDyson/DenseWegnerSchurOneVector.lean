module

public import CauchyMoments.HermitianBorderCoordinates
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! The deterministic one-vector Schur-complement step in APSSS (2.9),
for the actual checked first-coordinate Hermitian border and Euclidean norm. -/

@[expose] public section
open Matrix Filter Set
open scoped BigOperators Topology
namespace InfiniteDyson
noncomputable section
open CauchyMoments

def denseWegnerSchurQuadratic {n : ℕ} (D : HermitianMatrix n) (z : Fin n → ℂ) : ℂ :=
  star z ⬝ᵥ (D:Matrix (Fin n) (Fin n) ℂ)⁻¹ *ᵥ z

def denseWegnerSchurScalar {n : ℕ} (D : HermitianMatrix n) (a : ℝ) (z : Fin n → ℂ) : ℝ :=
  a-(denseWegnerSchurQuadratic D z).re

def denseWegnerSchurColumn {n : ℕ} (D : HermitianMatrix n) (z : Fin n → ℂ) : Fin (n+1) → ℂ :=
  Fin.cons 1 (-((D:Matrix (Fin n) (Fin n) ℂ)⁻¹ *ᵥ z))

theorem denseWegnerSchurQuadratic_real {n : ℕ} (D : HermitianMatrix n) (z : Fin n → ℂ) :
    (((denseWegnerSchurQuadratic D z).re:ℝ):ℂ) = denseWegnerSchurQuadratic D z := by
  exact Complex.conj_eq_iff_re.mp (D.isHermitian.inv.star_dotProduct_mulVec_comm z z)

theorem denseWegnerSchurScalar_coe {n : ℕ} (D : HermitianMatrix n) (a : ℝ) (z : Fin n → ℂ) :
    ((denseWegnerSchurScalar D a z:ℝ):ℂ) = (a:ℂ)-denseWegnerSchurQuadratic D z := by
  rw [denseWegnerSchurScalar,Complex.ofReal_sub,denseWegnerSchurQuadratic_real]

/-- Exact unnormalized Schur column equation. -/
theorem denseWegner_hermitianBorder_mul_schurColumn {n : ℕ}
    (D : HermitianMatrix n) (a : ℝ) (z : Fin n → ℂ)
    (hD : IsUnit (D:Matrix (Fin n) (Fin n) ℂ).det) :
    (hermitianBorder D a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ) *ᵥ denseWegnerSchurColumn D z =
      Fin.cons (denseWegnerSchurScalar D a z:ℂ) 0 := by
  have hDz : (D:Matrix (Fin n) (Fin n) ℂ) *ᵥ ((D:Matrix (Fin n) (Fin n) ℂ)⁻¹ *ᵥ z) = z := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hD,Matrix.one_mulVec]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,denseWegnerSchurColumn,
      Fin.cons_zero,Fin.cons_succ,hermitianBorder_zero_zero,hermitianBorder_zero_succ,
      mul_one,Pi.neg_apply,Finset.sum_neg_distrib,mul_neg]
    rw [denseWegnerSchurScalar_coe]
    rfl
  · simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,denseWegnerSchurColumn,
      Fin.cons_zero,Fin.cons_succ,hermitianBorder_succ_zero,hermitianBorder_succ_succ,
      mul_one,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
    have hj := congrFun hDz j
    change z j + -(∑ k, (D:Matrix (Fin n) (Fin n) ℂ) j k *
      ((D:Matrix (Fin n) (Fin n) ℂ)⁻¹ *ᵥ z) k) = 0
    rw [show (∑ k, (D:Matrix (Fin n) (Fin n) ℂ) j k *
      ((D:Matrix (Fin n) (Fin n) ℂ)⁻¹ *ᵥ z) k) = z j from hj]
    ring

theorem denseWegnerSchurScalar_ne_zero {n : ℕ}
    (D : HermitianMatrix n) (a : ℝ) (z : Fin n → ℂ)
    (hD : IsUnit (D:Matrix (Fin n) (Fin n) ℂ).det)
    (hB : IsUnit (hermitianBorder D a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ).det) :
    denseWegnerSchurScalar D a z ≠ 0 := by
  intro hs
  let B := (hermitianBorder D a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
  have hh := congrArg (fun v => B⁻¹ *ᵥ v) (denseWegner_hermitianBorder_mul_schurColumn D a z hD)
  change B⁻¹ *ᵥ (B *ᵥ denseWegnerSchurColumn D z) = _ at hh
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hB,Matrix.one_mulVec] at hh
  have hz : Fin.cons ((0:ℝ):ℂ) (0:Fin n → ℂ) = (0:Fin (n+1) → ℂ) := by
    ext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [hs,hz,Matrix.mulVec_zero] at hh
  have hzero := congrFun hh 0
  simpa [denseWegnerSchurColumn] using hzero

/-- Exact inverse column, before taking its Euclidean norm. -/
theorem denseWegner_hermitianBorder_inv_first_column {n : ℕ}
    (D : HermitianMatrix n) (a : ℝ) (z : Fin n → ℂ)
    (hD : IsUnit (D:Matrix (Fin n) (Fin n) ℂ).det)
    (hB : IsUnit (hermitianBorder D a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ).det) :
    (hermitianBorder D a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ)⁻¹ *ᵥ
      (Fin.cons 1 (0:Fin n → ℂ)) =
      ((denseWegnerSchurScalar D a z:ℝ):ℂ)⁻¹ • denseWegnerSchurColumn D z := by
  let B := (hermitianBorder D a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
  have hs : ((denseWegnerSchurScalar D a z:ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (denseWegnerSchurScalar_ne_zero D a z hD hB)
  have hh := congrArg (fun v => B⁻¹ *ᵥ v) (denseWegner_hermitianBorder_mul_schurColumn D a z hD)
  change B⁻¹ *ᵥ (B *ᵥ denseWegnerSchurColumn D z) = _ at hh
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hB,Matrix.one_mulVec] at hh
  have hcons : Fin.cons (denseWegnerSchurScalar D a z:ℂ) (0:Fin n → ℂ) =
      (denseWegnerSchurScalar D a z:ℂ) • (Fin.cons 1 (0:Fin n → ℂ)) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [hcons,Matrix.mulVec_smul] at hh
  have he := congrArg (fun v => ((denseWegnerSchurScalar D a z:ℝ):ℂ)⁻¹ • v) hh
  rw [← smul_assoc,smul_eq_mul,inv_mul_cancel₀ hs,one_smul] at he
  exact he.symm

theorem denseWegner_hermitianBorder_inv_euclidean_first_column {n : ℕ}
    (D : HermitianMatrix n) (a : ℝ) (z : Fin n → ℂ)
    (hD : IsUnit (D:Matrix (Fin n) (Fin n) ℂ).det)
    (hB : IsUnit (hermitianBorder D a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ).det) :
    ((hermitianBorder D a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ)⁻¹).toEuclideanLin
      (EuclideanSpace.single 0 1) =
      ((denseWegnerSchurScalar D a z:ℝ):ℂ)⁻¹ •
        (WithLp.toLp 2 (denseWegnerSchurColumn D z) : EuclideanSpace ℂ (Fin (n+1))) := by
  have he0 : (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin (n+1))) =
      WithLp.toLp 2 (Fin.cons 1 (0:Fin n → ℂ)) := by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [PiLp.single_apply]
  rw [he0]
  change WithLp.toLp 2 ((hermitianBorder D a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ)⁻¹ *ᵥ
    Fin.cons 1 (0:Fin n → ℂ)) = _
  rw [denseWegner_hermitianBorder_inv_first_column D a z hD hB]
  rfl

theorem denseWegnerSchurColumn_norm {n : ℕ} (D : HermitianMatrix n) (z : Fin n → ℂ) :
    ‖(WithLp.toLp 2 (denseWegnerSchurColumn D z):EuclideanSpace ℂ (Fin (n+1)))‖ =
      Real.sqrt (1+‖((D:Matrix (Fin n) (Fin n) ℂ)⁻¹).toEuclideanLin (WithLp.toLp 2 z)‖^2) := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
  simp only [denseWegnerSchurColumn,Fin.cons_zero,Fin.cons_succ,
    norm_one,one_pow,Pi.neg_apply,norm_neg]
  rfl

/-- APSSS (2.9), exact first inverse-column norm in the native Euclidean
space, for the actual checked Hermitian border. -/
theorem denseWegner_hermitianBorder_inverse_first_norm {n : ℕ}
    (D : HermitianMatrix n) (a : ℝ) (z : Fin n → ℂ)
    (hD : IsUnit (D:Matrix (Fin n) (Fin n) ℂ).det)
    (hB : IsUnit (hermitianBorder D a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ).det) :
    ‖((hermitianBorder D a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ)⁻¹).toEuclideanLin
      (EuclideanSpace.single 0 1)‖ =
      Real.sqrt (1+‖((D:Matrix (Fin n) (Fin n) ℂ)⁻¹).toEuclideanLin (WithLp.toLp 2 z)‖^2) /
        |a-(star z ⬝ᵥ (D:Matrix (Fin n) (Fin n) ℂ)⁻¹ *ᵥ z).re| := by
  rw [denseWegner_hermitianBorder_inv_euclidean_first_column D a z hD hB,
    norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,denseWegnerSchurColumn_norm]
  change |denseWegnerSchurScalar D a z|⁻¹ * _ = _ / |denseWegnerSchurScalar D a z|
  ring

/-- The elementary upper bound used in the one-vector probability step. -/
theorem denseWegner_hermitianBorder_inverse_first_norm_le {n : ℕ}
    (D : HermitianMatrix n) (a : ℝ) (z : Fin n → ℂ)
    (hD : IsUnit (D:Matrix (Fin n) (Fin n) ℂ).det)
    (hB : IsUnit (hermitianBorder D a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ).det) :
    ‖((hermitianBorder D a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ)⁻¹).toEuclideanLin
      (EuclideanSpace.single 0 1)‖ ≤
      (1+‖((D:Matrix (Fin n) (Fin n) ℂ)⁻¹).toEuclideanLin (WithLp.toLp 2 z)‖) /
        |a-(star z ⬝ᵥ (D:Matrix (Fin n) (Fin n) ℂ)⁻¹ *ᵥ z).re| := by
  rw [denseWegner_hermitianBorder_inverse_first_norm D a z hD hB]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  · nlinarith [norm_nonneg (((D:Matrix (Fin n) (Fin n) ℂ)⁻¹).toEuclideanLin (WithLp.toLp 2 z))]

/-- Deterministic event reduction used by the one-vector tail estimate. -/
theorem denseWegner_inverse_first_large_implies_schur_small {n : ℕ}
    (D : HermitianMatrix n) (a : ℝ) (z : Fin n → ℂ)
    (hD : IsUnit (D:Matrix (Fin n) (Fin n) ℂ).det)
    (hB : IsUnit (hermitianBorder D a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ).det)
    {τ : ℝ} (hτ : 0 < τ)
    (hlarge : τ ≤ ‖((hermitianBorder D a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ)⁻¹).toEuclideanLin
      (EuclideanSpace.single 0 1)‖) :
    |a-(star z ⬝ᵥ (D:Matrix (Fin n) (Fin n) ℂ)⁻¹ *ᵥ z).re| ≤
      (1+‖((D:Matrix (Fin n) (Fin n) ℂ)⁻¹).toEuclideanLin (WithLp.toLp 2 z)‖) / τ := by
  have hs : 0 < |a-(star z ⬝ᵥ (D:Matrix (Fin n) (Fin n) ℂ)⁻¹ *ᵥ z).re| :=
    abs_pos.mpr (denseWegnerSchurScalar_ne_zero D a z hD hB)
  have hh := (le_div_iff₀ hs).mp (hlarge.trans
    (denseWegner_hermitianBorder_inverse_first_norm_le D a z hD hB))
  exact (le_div_iff₀ hτ).mpr (by linarith)

end
end InfiniteDyson
