module

public import InfiniteDyson.DenseSaddleZContourResidues

/-! Literal reflection of the finite positive saddle tail through the
origin. Complex negation preserves contour orientation; its differential
contributes the factor `-1` to the pulled-back integrand. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Topology Interval BigOperators
namespace InfiniteDyson

/-- The reflected contour, with reflected graph points and tangents and
the reflected left chord. This has the positive orientation on the
negative real tail. -/
def denseSaddleReflectedZContourIntegral (f : ℂ → ℂ)
    (H H' : ℝ → ℝ) (U R : ℝ) : ℂ :=
  -(∫ u in U..R, (-denseSaddleGraphTangent H' 1 u) * f (-denseSaddleGraphPoint H 1 u)) +
    finiteContourSegmentIntegral f (-denseSaddleGraphPoint H 1 U) (-denseSaddleGraphPoint H (-1) U) +
    ∫ u in U..R, (-denseSaddleGraphTangent H' (-1) u) * f (-denseSaddleGraphPoint H (-1) u)

/-- Exact origin reflection, including the Cauchy differential. -/
theorem denseSaddleReflectedZContourIntegral_eq (f : ℂ → ℂ)
    (H H' : ℝ → ℝ) (U R : ℝ) :
    denseSaddleReflectedZContourIntegral f H H' U R =
      denseSaddleZContourIntegral (fun z => -f (-z)) H H' U R := by
  unfold denseSaddleReflectedZContourIntegral denseSaddleZContourIntegral
    denseSaddleCurveIntegral finiteContourSegmentIntegral
  have hSeg (r : ℝ) : finiteContourSegment (-denseSaddleGraphPoint H 1 U)
      (-denseSaddleGraphPoint H (-1) U) r =
      -finiteContourSegment (denseSaddleGraphPoint H 1 U) (denseSaddleGraphPoint H (-1) U) r := by
    unfold finiteContourSegment
    ring
  have hDiff : denseSaddleGraphPoint H 1 U - denseSaddleGraphPoint H (-1) U =
      -(denseSaddleGraphPoint H (-1) U - denseSaddleGraphPoint H 1 U) := by ring
  simp only [neg_mul, mul_neg, neg_sub_neg, hSeg, hDiff]

/-- The negative-tail simple-pole Cauchy formula with positive sign. -/
theorem denseSaddleReflectedZContourIntegral_cauchy_inside {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) {H H' : ℝ → ℝ} {U R a : ℝ}
    (hUa : U < a) (haR : a < R) (hH : ContinuousOn H (Icc U R))
    (hPos : ∀ u ∈ Ico U R, 0 < H u) (hZero : H R = 0)
    (hdH : ∀ u ∈ Ioo U R, HasDerivAt H (H' u) u)
    (hiH : IntervalIntegrable H' volume U R) :
    denseSaddleReflectedZContourIntegral (fun z => F z / (z - (-a : ℝ))) H H' U R =
      (2 * (Real.pi : ℂ) * Complex.I) * F (-a : ℝ) := by
  rw [denseSaddleReflectedZContourIntegral_eq]
  have he : (fun z : ℂ => -(F (-z) / (-z - ((-a : ℝ) : ℂ)))) =
      (fun z : ℂ => F (-z) / (z - (a : ℂ))) := by
    funext z
    push_cast
    rw [show -z - -(a : ℂ) = -(z - (a : ℂ)) by ring, div_neg, neg_neg]
  rw [he]
  simpa only [Function.comp_def, Complex.ofReal_neg] using
    denseSaddleZContourIntegral_cauchy_inside (hF.comp differentiable_neg)
    hUa haR hH hPos hZero hdH hiH

/-- The finite rational integrand transforms exactly under `z ↦ -z`,
including the Cauchy differential and with no parity-dependent sign. -/
theorem denseSaddleFiniteRationalIntegrand_reflect {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (F : ℂ → ℂ) (w z : ℂ) :
    -denseSaddleFiniteRationalIntegrand a F w (-z) =
      denseSaddleFiniteRationalIntegrand (fun i => -a i) (fun z => F (-z)) (-w) z := by
  have hProd : (∏ i, (-w - ((-a i : ℝ) : ℂ)) / (z - ((-a i : ℝ) : ℂ))) =
      ∏ i, (w - (a i : ℂ)) / (-z - (a i : ℂ)) := by
    apply Finset.prod_congr rfl
    intro i _
    rw [show -w - ((-a i : ℝ) : ℂ) = -(w - (a i : ℂ)) by push_cast; ring,
      show z - ((-a i : ℝ) : ℂ) = -(-z - (a i : ℂ)) by push_cast; ring,
      neg_div_neg_eq]
  unfold denseSaddleFiniteRationalIntegrand
  rw [hProd, show -w - z = -(w - -z) by ring, inv_neg]
  ring

/-- Lagrange weights are invariant under simultaneous origin reflection
of the nodes and of the evaluation point. -/
theorem finiteLagrangeWeight_real_reflect {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (a : ι → ℝ) (i : ι) (w : ℂ) :
    finiteLagrangeWeight S (fun j => ((-a j : ℝ) : ℂ)) i (-w) =
      finiteLagrangeWeight S (fun j => (a j : ℂ)) i w := by
  apply Finset.prod_congr rfl
  intro j _
  rw [show -w - ((-a j : ℝ) : ℂ) = -(w - (a j : ℂ)) by push_cast; ring,
    show ((-a i : ℝ) : ℂ) - ((-a j : ℝ) : ℂ) = -((a i : ℂ) - (a j : ℂ)) by push_cast; ring,
    neg_div_neg_eq]

/-- The complete finite rational negative-tail residue formula. A pole
`w` to the right of the negative tail contributes no crossing residue. -/
theorem denseSaddleReflectedZContourIntegral_finite_rational
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (ha : Function.Injective a) {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {H H' : ℝ → ℝ} {U R : ℝ} {w : ℂ} (hUR : U < R) (hw : -U < w.re)
    (hUa : ∀ i, a i ≠ -U) (hRa : ∀ i, a i ≠ -R)
    (hH : ContinuousOn H (Icc U R)) (hPos : ∀ u ∈ Ico U R, 0 < H u)
    (hZero : H R = 0) (hdH : ∀ u ∈ Ioo U R, HasDerivAt H (H' u) u)
    (hiH : IntervalIntegrable H' volume U R) :
    denseSaddleReflectedZContourIntegral (denseSaddleFiniteRationalIntegrand a F w) H H' U R =
      (2 * (Real.pi : ℂ) * Complex.I) *
        ∑ i, if -R < a i ∧ a i < -U then
          finiteLagrangeWeight Finset.univ (fun i => (a i : ℂ)) i w * F (a i : ℂ) else 0 := by
  rw [denseSaddleReflectedZContourIntegral_eq]
  have he : (fun z => -denseSaddleFiniteRationalIntegrand a F w (-z)) =
      denseSaddleFiniteRationalIntegrand (fun i => -a i) (fun z => F (-z)) (-w) := by
    funext z
    exact denseSaddleFiniteRationalIntegrand_reflect a F w z
  rw [he]
  have hh := denseSaddleZContourIntegral_finite_rational_outside (fun i => -a i)
    (fun i j hij => ha (neg_injective hij)) (hF.comp differentiable_neg) hUR
    (Or.inl (show (-w).re < U by simp only [Complex.neg_re]; linarith))
    (fun i h => hUa i (by linarith)) (fun i h => hRa i (by linarith))
    hH hPos hZero hdH hiH
  simp only [Function.comp_def] at hh
  rw [hh]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hiff : U < -a i ∧ -a i < R ↔ -R < a i ∧ a i < -U := by constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hWeight := finiteLagrangeWeight_real_reflect Finset.univ a i w
  simp only [Complex.ofReal_neg] at hWeight
  simp only [hiff, Complex.ofReal_neg, neg_neg, hWeight]

end InfiniteDyson
