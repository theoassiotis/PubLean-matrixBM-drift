module

public import InfiniteDyson.DenseWegnerGaussianCone
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! Exact realification of the native complex Euclidean space and
Hermitian quadratic forms in APSSS (2.10)–(2.11). -/

@[expose] public section
open Matrix Filter Set MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ENNReal NNReal
namespace InfiniteDyson
noncomputable section

def denseWegnerComplexToReal (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℝ (Fin n × Bool) :=
  WithLp.toLp 2 (fun p => if p.2 then (z p.1).im else (z p.1).re)

def denseWegnerRealToComplex (n : ℕ) (x : EuclideanSpace ℝ (Fin n × Bool)) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun i => ⟨x (i,false),x (i,true)⟩)

def denseWegnerRealificationLinear (n : ℕ) :
    EuclideanSpace ℂ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n × Bool) where
  toFun := denseWegnerComplexToReal n
  invFun := denseWegnerRealToComplex n
  left_inv := by intro z; apply PiLp.ext; intro i; apply Complex.ext <;> rfl
  right_inv := by intro x; apply PiLp.ext; rintro ⟨i,b⟩; cases b <;> rfl
  map_add' := by
    intro z w
    apply PiLp.ext
    rintro ⟨i,b⟩
    cases b <;> simp [denseWegnerComplexToReal]
  map_smul' := by
    intro r z
    apply PiLp.ext
    rintro ⟨i,b⟩
    cases b <;> simp [denseWegnerComplexToReal,Complex.real_smul]

theorem denseWegnerComplexToReal_norm (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    ‖denseWegnerComplexToReal n z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  simp only [denseWegnerComplexToReal,Fintype.sum_bool,Bool.false_eq_true,↓reduceIte]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

/-- Exact real linear isometry, with no Gaussian rescaling. `false` is
the real coordinate and `true` is the imaginary coordinate. -/
def denseWegnerRealification (n : ℕ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n × Bool) :=
  { denseWegnerRealificationLinear n with norm_map' := denseWegnerComplexToReal_norm n }

@[simp] theorem denseWegnerRealification_apply (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) (i : Fin n) (b : Bool) :
    denseWegnerRealification n z (i,b) = if b then (z i).im else (z i).re := rfl

def denseWegnerRealifiedMatrix {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n × Bool) (Fin n × Bool) ℝ :=
  fun p q => if p.2 then (if q.2 then (Q p.1 q.1).re else (Q p.1 q.1).im)
    else (if q.2 then -(Q p.1 q.1).im else (Q p.1 q.1).re)

/-- Native Euclidean matrix action commutes exactly with realification. -/
theorem denseWegnerRealification_matrix_action {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    denseWegnerRealification n (Q.toEuclideanLin z) =
      (denseWegnerRealifiedMatrix Q).toEuclideanLin (denseWegnerRealification n z) := by
  apply PiLp.ext
  rintro ⟨i,b⟩
  cases b <;>
    simp [denseWegnerRealification_apply,denseWegnerRealifiedMatrix,Matrix.toLpLin_apply,
      Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_bool,
      map_sum,Complex.mul_re,Complex.mul_im,
      Finset.sum_add_distrib,Finset.sum_sub_distrib]
  all_goals ring

theorem denseWegnerRealifiedMatrix_symmetric {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.IsHermitian) :
    (denseWegnerRealifiedMatrix Q).IsSymm := by
  apply Matrix.IsSymm.ext
  rintro ⟨i,b⟩ ⟨j,c⟩
  have hre := congrArg Complex.re (hQ.apply i j)
  have him := congrArg Complex.im (hQ.apply i j)
  simp only [Complex.star_def,Complex.conj_re,Complex.conj_im] at hre him
  cases b <;> cases c <;> simp only [denseWegnerRealifiedMatrix,Bool.false_eq_true,↓reduceIte] <;>
    linarith

theorem denseWegner_real_inner_eq_re_complex {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) :
    inner ℝ z w = (inner ℂ z w).re := by
  simp [PiLp.inner_apply,real_inner_eq_re_inner]

/-- APSSS (2.11): the quadratic forms agree exactly, without a factor
of two; Gaussian normalization is handled separately. -/
theorem denseWegnerRealification_quadratic {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    inner ℝ (denseWegnerRealification n z)
      ((denseWegnerRealifiedMatrix Q).toEuclideanLin (denseWegnerRealification n z)) =
      denseWegnerGaussianQuadraticForm Q z := by
  rw [← denseWegnerRealification_matrix_action,(denseWegnerRealification n).inner_map_map]
  exact denseWegner_real_inner_eq_re_complex z (Q.toEuclideanLin z)

theorem denseWegnerRealification_matrix_norm {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    ‖(denseWegnerRealifiedMatrix Q).toEuclideanLin (denseWegnerRealification n z)‖ =
      ‖Q.toEuclideanLin z‖ := by
  rw [← denseWegnerRealification_matrix_action,(denseWegnerRealification n).norm_map]

end
end InfiniteDyson
