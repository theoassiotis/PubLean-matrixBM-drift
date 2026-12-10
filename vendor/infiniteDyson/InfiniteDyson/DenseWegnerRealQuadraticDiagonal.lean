module

public import InfiniteDyson.DenseWegnerComplexRealificationGaussian
public import Mathlib.Analysis.Matrix.Spectrum

/-! Exact orthogonal diagonal reduction of the real Gaussian quadratic cone. -/
@[expose] public section
open Matrix Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace InfiniteDyson
noncomputable section

/-- The literal independent-scalar Gaussian version of the APSSS quadratic cone. -/
def DenseWegnerDiagonalQuadraticTail : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (d b : ι → ℝ) (a r : ℝ), 1 ≤ r →
    (Measure.pi (fun _ : ι => gaussianReal 0 1))
      {g | 0 < |(∑ i, d i*(g i+b i)^2)-a| ∧
        r*|(∑ i, d i*(g i+b i)^2)-a| ≤
          Real.sqrt (∑ i, (d i)^2*(g i+b i)^2)} ≤ ENNReal.ofReal (C/r)

theorem denseWegner_spectral_action {ι : Type} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian) (z : EuclideanSpace ℝ ι) :
    hQ.eigenvectorBasis.repr (Q.toEuclideanLin z) =
      WithLp.toLp 2 (fun i => hQ.eigenvalues i * hQ.eigenvectorBasis.repr z i) := by
  apply PiLp.ext
  intro i
  have he : Q.toEuclideanLin (hQ.eigenvectorBasis i) =
      hQ.eigenvalues i • hQ.eigenvectorBasis i := by
    apply PiLp.ext
    intro j
    exact congrFun (hQ.mulVec_eigenvectorBasis i) j
  change hQ.eigenvectorBasis.repr (Q.toEuclideanLin z) i =
    hQ.eigenvalues i * hQ.eigenvectorBasis.repr z i
  simp only [OrthonormalBasis.repr_apply_apply]
  rw [← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hQ) _ _, he]
  simp only [inner_smul_left,conj_trivial]

theorem denseWegner_spectral_quadratic {ι : Type} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian) (z : EuclideanSpace ℝ ι) :
    inner ℝ z (Q.toEuclideanLin z) =
      ∑ i, hQ.eigenvalues i * (hQ.eigenvectorBasis.repr z i)^2 := by
  rw [← hQ.eigenvectorBasis.repr.inner_map_map, denseWegner_spectral_action hQ]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem denseWegner_spectral_norm {ι : Type} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian) (z : EuclideanSpace ℝ ι) :
    ‖Q.toEuclideanLin z‖ =
      Real.sqrt (∑ i, (hQ.eigenvalues i)^2*(hQ.eigenvectorBasis.repr z i)^2) := by
  rw [← hQ.eigenvectorBasis.repr.norm_map (Q.toEuclideanLin z),denseWegner_spectral_action hQ]
  rw [EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp [Real.norm_eq_abs,mul_pow]

/-- Orthogonal spectral coordinates preserve the standard Gaussian exactly. -/
theorem denseWegnerRealQuadraticTail_of_diagonal
    (hDiag : DenseWegnerDiagonalQuadraticTail) : DenseWegnerRealQuadraticTail := by
  obtain ⟨C,hC,hBound⟩ := hDiag
  refine ⟨C,hC,?_⟩
  intro n Q hSymm b a r hr
  let hQ : Q.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm
  let e := hQ.eigenvectorBasis.repr
  let E : Set (EuclideanSpace ℝ (Fin n × Bool)) :=
    {g | 0 < |inner ℝ (g+b) (Q.toEuclideanLin (g+b))-a| ∧
      r*|inner ℝ (g+b) (Q.toEuclideanLin (g+b))-a| ≤ ‖Q.toEuclideanLin (g+b)‖}
  have hm : MeasurableSet E := by
    have hq : Continuous (fun g : EuclideanSpace ℝ (Fin n × Bool) =>
        inner ℝ (g+b) (Q.toEuclideanLin (g+b))-a) := by fun_prop
    have hn : Continuous (fun g : EuclideanSpace ℝ (Fin n × Bool) =>
        ‖Q.toEuclideanLin (g+b)‖) := by fun_prop
    exact (measurableSet_lt measurable_const hq.abs.measurable).inter
      (measurableSet_le (measurable_const.mul hq.abs.measurable) hn.measurable)
  change stdGaussian _ E ≤ _
  rw [← stdGaussian_map e.symm, Measure.map_apply (by fun_prop) hm,
    ← map_pi_eq_stdGaussian]
  have hm' : MeasurableSet (e.symm ⁻¹' E) := hm.preimage (by fun_prop)
  rw [Measure.map_apply (by fun_prop) hm']
  have hevent : (WithLp.toLp 2) ⁻¹' (e.symm ⁻¹' E) =
      {g | 0 < |(∑ i, hQ.eigenvalues i*(g i+(e b) i)^2)-a| ∧
        r*|(∑ i, hQ.eigenvalues i*(g i+(e b) i)^2)-a| ≤
          Real.sqrt (∑ i, (hQ.eigenvalues i)^2*(g i+(e b) i)^2)} := by
    ext g
    change (0 < |inner ℝ (e.symm (WithLp.toLp 2 g)+b)
        (Q.toEuclideanLin (e.symm (WithLp.toLp 2 g)+b))-a| ∧ _) ↔ _
    rw [denseWegner_spectral_quadratic hQ,denseWegner_spectral_norm hQ]
    simp [e,map_add]
  rw [hevent]
  exact hBound _ hQ.eigenvalues (fun i => e b i) a r hr

theorem denseWegnerComplexQuadraticTail_of_diagonal
    (hDiag : DenseWegnerDiagonalQuadraticTail) : DenseWegnerComplexQuadraticTail :=
  denseWegnerComplexQuadraticTail_of_real (denseWegnerRealQuadraticTail_of_diagonal hDiag)

end
end InfiniteDyson
