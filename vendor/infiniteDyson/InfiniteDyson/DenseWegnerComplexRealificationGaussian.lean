module

public import InfiniteDyson.DenseWegnerComplexRealification

/-! Exact Gaussian normalization and transport from the real APSSS
quadratic cone to the standard complex Gaussian quadratic cone. -/

@[expose] public section
open Matrix Filter Set MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ENNReal NNReal
namespace InfiniteDyson
noncomputable section

/-- The real APSSS Lemma 2.1 cone, with its genuine noncentral shift and
positive denominator, under the native real standard Gaussian. The zero
matrix case is included (its event is empty). -/
def DenseWegnerRealQuadraticTail : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ n (Q : Matrix (Fin n × Bool) (Fin n × Bool) ℝ), Q.IsSymm →
    ∀ (b : EuclideanSpace ℝ (Fin n × Bool)) (a r : ℝ), 1 ≤ r →
      stdGaussian (EuclideanSpace ℝ (Fin n × Bool))
        {g | 0 < |inner ℝ (g+b) (Q.toEuclideanLin (g+b))-a| ∧
          r*|inner ℝ (g+b) (Q.toEuclideanLin (g+b))-a| ≤ ‖Q.toEuclideanLin (g+b)‖} ≤
        ENNReal.ofReal (C/r)

theorem denseComplexGaussianProbe_eq_realification (n : ℕ) :
    denseComplexGaussianProbe n =
      (stdGaussian (EuclideanSpace ℝ (Fin n × Bool))).map
        (fun x => (Real.sqrt 2)⁻¹ • (denseWegnerRealification n).symm x) := by
  rw [denseComplexGaussianProbe, ← stdGaussian_map (denseWegnerRealification n).symm,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem denseWegnerRealification_gaussian_shift (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n × Bool)) (b : EuclideanSpace ℂ (Fin n)) :
    denseWegnerRealification n ((Real.sqrt 2)⁻¹ • (denseWegnerRealification n).symm x + b) =
      (Real.sqrt 2)⁻¹ • (x + Real.sqrt 2 • denseWegnerRealification n b) := by
  rw [map_add,map_smul,(denseWegnerRealification n).apply_symm_apply]
  rw [smul_add,smul_smul,inv_mul_cancel₀ (by positivity : Real.sqrt 2 ≠ 0),one_smul]

theorem denseWegnerRealification_gaussian_norm {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℝ (Fin n × Bool)) (b : EuclideanSpace ℂ (Fin n)) :
    ‖Q.toEuclideanLin ((Real.sqrt 2)⁻¹ • (denseWegnerRealification n).symm x + b)‖ =
      (Real.sqrt 2)⁻¹ * ‖(denseWegnerRealifiedMatrix Q).toEuclideanLin
        (x+Real.sqrt 2 • denseWegnerRealification n b)‖ := by
  rw [← denseWegnerRealification_matrix_norm,denseWegnerRealification_gaussian_shift,map_smul,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (Real.sqrt 2)⁻¹)]

theorem denseWegnerRealification_gaussian_quadratic {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℝ (Fin n × Bool)) (b : EuclideanSpace ℂ (Fin n)) :
    denseWegnerGaussianQuadraticForm Q ((Real.sqrt 2)⁻¹ • (denseWegnerRealification n).symm x+b) =
      (1/2:ℝ) * inner ℝ (x+Real.sqrt 2 • denseWegnerRealification n b)
        ((denseWegnerRealifiedMatrix Q).toEuclideanLin (x+Real.sqrt 2 • denseWegnerRealification n b)) := by
  rw [← denseWegnerRealification_quadratic,denseWegnerRealification_gaussian_shift,map_smul,
    inner_smul_left,inner_smul_right]
  have hs : ((Real.sqrt 2)⁻¹)^2 = (1/2:ℝ) := by
    rw [inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  simp only [conj_trivial,smul_eq_mul]
  rw [← mul_assoc,← sq,hs]

/-- The exact real APSSS cone implies its standard-complex counterpart.
The threshold is `r/sqrt 2`; `[1,sqrt 2]` is handled by probability ≤ 1. -/
theorem denseWegnerComplexQuadraticTail_of_real (hReal : DenseWegnerRealQuadraticTail) :
    DenseWegnerComplexQuadraticTail := by
  obtain ⟨C,hC,hBound⟩ := hReal
  have hs : 0 < Real.sqrt 2 := by positivity
  have hs1 : (1:ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hD : Real.sqrt 2 ≤ Real.sqrt 2*C := by
    simpa using mul_le_mul_of_nonneg_left hC hs.le
  refine ⟨Real.sqrt 2*C,hs1.trans hD,?_⟩
  intro n Q hQ b a r hr
  have hrp : 0 < r := zero_lt_one.trans_le hr
  by_cases hLarge : Real.sqrt 2 ≤ r
  swap
  · exact (prob_le_one : denseComplexGaussianProbe n _ ≤ 1).trans
      (ENNReal.one_le_ofReal.mpr ((le_div_iff₀ hrp).mpr (by simpa using (le_of_not_ge hLarge).trans hD)))
  have hEvent : MeasurableSet {g : EuclideanSpace ℂ (Fin n) |
      0 < |denseWegnerGaussianQuadraticForm Q (g+b)-a| ∧
        r*|denseWegnerGaussianQuadraticForm Q (g+b)-a| ≤ ‖Q.toEuclideanLin (g+b)‖} := by
    have hq : Continuous (fun g : EuclideanSpace ℂ (Fin n) => denseWegnerGaussianQuadraticForm Q (g+b)-a) :=
      ((continuous_denseWegnerGaussianQuadraticForm Q).comp
      (continuous_id.add continuous_const)).sub continuous_const
    have hn : Continuous (fun g : EuclideanSpace ℂ (Fin n) => ‖Q.toEuclideanLin (g+b)‖) :=
      ((LinearMap.continuous_of_finiteDimensional _).comp (continuous_id.add continuous_const)).norm
    exact (measurableSet_lt measurable_const hq.abs.measurable).inter
      (measurableSet_le (measurable_const.mul hq.abs.measurable) hn.measurable)
  rw [denseComplexGaussianProbe_eq_realification,Measure.map_apply (by fun_prop) hEvent]
  let Qr := denseWegnerRealifiedMatrix Q
  let br := Real.sqrt 2 • denseWegnerRealification n b
  have hsub : (fun x : EuclideanSpace ℝ (Fin n × Bool) =>
      (Real.sqrt 2)⁻¹ • (denseWegnerRealification n).symm x) ⁻¹'
      {g | 0 < |denseWegnerGaussianQuadraticForm Q (g+b)-a| ∧
        r*|denseWegnerGaussianQuadraticForm Q (g+b)-a| ≤ ‖Q.toEuclideanLin (g+b)‖} ⊆
      {x | 0 < |inner ℝ (x+br) (Qr.toEuclideanLin (x+br))-2*a| ∧
        (r/Real.sqrt 2)*|inner ℝ (x+br) (Qr.toEuclideanLin (x+br))-2*a| ≤
          ‖Qr.toEuclideanLin (x+br)‖} := by
    intro x hx
    change 0 < |denseWegnerGaussianQuadraticForm Q
      ((Real.sqrt 2)⁻¹ • (denseWegnerRealification n).symm x+b)-a| ∧
      r*|denseWegnerGaussianQuadraticForm Q
        ((Real.sqrt 2)⁻¹ • (denseWegnerRealification n).symm x+b)-a| ≤
        ‖Q.toEuclideanLin ((Real.sqrt 2)⁻¹ • (denseWegnerRealification n).symm x+b)‖ at hx
    let d := |inner ℝ (x+br) (Qr.toEuclideanLin (x+br))-2*a|
    have hden : |denseWegnerGaussianQuadraticForm Q
        ((Real.sqrt 2)⁻¹ • (denseWegnerRealification n).symm x+b)-a| = d/2 := by
      rw [denseWegnerRealification_gaussian_quadratic]
      change |(1/2:ℝ)*inner ℝ (x+br) (Qr.toEuclideanLin (x+br))-a| = d/2
      rw [show (1/2:ℝ)*inner ℝ (x+br) (Qr.toEuclideanLin (x+br))-a =
        (inner ℝ (x+br) (Qr.toEuclideanLin (x+br))-2*a)/2 by ring, abs_div]
      norm_num [d]
    rw [hden,denseWegnerRealification_gaussian_norm] at hx
    change 0 < d ∧ (r/Real.sqrt 2)*d ≤ ‖Qr.toEuclideanLin (x+br)‖
    refine ⟨by linarith [hx.1],?_⟩
    apply (mul_le_mul_iff_left₀ (inv_pos.mpr hs)).mp
    have hc : ((Real.sqrt 2)⁻¹)^2 = (1/2:ℝ) := by
      rw [inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    have hscale : (Real.sqrt 2)⁻¹*((r/Real.sqrt 2)*d) = r*(d/2) := by
      rw [div_eq_mul_inv]
      calc
        _ = r*d*((Real.sqrt 2)⁻¹)^2 := by ring
        _ = _ := by rw [hc]; ring
    rw [mul_comm ((r/Real.sqrt 2)*d) ((Real.sqrt 2)⁻¹),hscale]
    exact hx.2.trans_eq (mul_comm _ _)
  have hb := hBound n Qr (denseWegnerRealifiedMatrix_symmetric hQ) br (2*a) (r/Real.sqrt 2)
    ((le_div_iff₀ hs).mpr (by simpa using hLarge))
  have hconst : C/(r/Real.sqrt 2) = (Real.sqrt 2*C)/r := by field_simp
  exact (measure_mono hsub).trans (by simpa only [hconst] using hb)

end
end InfiniteDyson
