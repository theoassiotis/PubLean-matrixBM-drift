module

public import InfiniteDyson.DenseSaddleVerticalPhaseIntegral

/-! The literal finite paired-polynomial amplitude on a local graph,
Assiotis–Li v1, Proposition 5.12, equations (5.36)–(5.37). -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace InfiniteDyson

/-- Quadratic part of the finite source phase. -/
def denseSaddleQuadraticPhase (t x : ℝ) (z : ℂ) : ℂ :=
  (z - (x : ℂ)) ^ 2 / (2 * (t : ℂ))

/-- The single-valued real part of the finite phase. It is only used as
a source phase at nonzero polynomial values, or almost everywhere. -/
def denseSaddleRealPhase (a : ℕ → ℝ) (N : ℕ) (t x : ℝ) (z : ℂ) : ℝ :=
  (denseSaddleQuadraticPhase t x z).re + Real.log ‖denseSaddlePairedPolynomial a N z‖

theorem denseSaddleRealPhase_vertical (a : ℕ → ℝ) (N : ℕ) (t u x s : ℝ) :
    denseSaddleRealPhase a N t x ((u : ℂ) + Complex.I * (s : ℂ)) =
      denseSaddleVerticalPhase a N t u x s := by
  unfold denseSaddleRealPhase denseSaddleVerticalPhase denseSaddleQuadraticPhase
  congr 1
  rw [show (2 : ℂ) * (t : ℂ) = ((2 * t : ℝ) : ℂ) by push_cast; rfl,
    Complex.div_ofReal_re]
  simp [pow_two, Complex.mul_re, Complex.mul_im]

/-- The exact rational exponential integrand before the graph tangent
and constant normalization. The vertical and graph variables are literal. -/
def denseSaddleGraphAmplitude (a : ℕ → ℝ) (N : ℕ) (t x u : ℝ)
    (H : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  let w := (u : ℂ) + Complex.I * (p.2 : ℂ)
  let z := (p.1 : ℂ) + Complex.I * (H p.1 : ℂ)
  Complex.exp (denseSaddleQuadraticPhase t x w - denseSaddleQuadraticPhase t x z) *
    (denseSaddlePairedPolynomial a N w / denseSaddlePairedPolynomial a N z) / (w - z)

private theorem norm_exp_mul_quotient_le (A B P Q : ℂ) (hQ : Q ≠ 0) :
    ‖Complex.exp (A - B) * (P / Q)‖ ≤
      Real.exp ((A.re + Real.log ‖P‖) - (B.re + Real.log ‖Q‖)) := by
  by_cases hP : P = 0
  · simp only [hP, zero_div, mul_zero, norm_zero]
    exact (Real.exp_pos _).le
  · have hPn : 0 < ‖P‖ := norm_pos_iff.mpr hP
    have hQn : 0 < ‖Q‖ := norm_pos_iff.mpr hQ
    rw [norm_mul, Complex.norm_exp, norm_div, Complex.sub_re,
      show A.re + Real.log ‖P‖ - (B.re + Real.log ‖Q‖) =
        (A.re - B.re) + Real.log ‖P‖ - Real.log ‖Q‖ by ring,
]
    simp only [Real.exp_sub, Real.exp_add, Real.exp_log hPn, Real.exp_log hQn]
    exact le_of_eq (by ring)

/-- Actual rational amplitudes satisfy the real-phase bound even at a
zero numerator: that amplitude is zero, whereas the total real logarithm
is not asserted to be the source phase there. -/
theorem norm_denseSaddleGraphAmplitude_le (a : ℕ → ℝ) (N : ℕ) (t x u : ℝ)
    (H : ℝ → ℝ) (p : ℝ × ℝ)
    (hQ : denseSaddlePairedPolynomial a N ((p.1 : ℂ) + Complex.I * (H p.1 : ℂ)) ≠ 0) :
    ‖denseSaddleGraphAmplitude a N t x u H p‖ ≤
      Real.exp (denseSaddleVerticalPhase a N t u x p.2 -
        denseSaddleRealPhase a N t x ((p.1 : ℂ) + Complex.I * (H p.1 : ℂ))) *
      ‖((u : ℂ) + Complex.I * (p.2 : ℂ)) - ((p.1 : ℂ) + Complex.I * (H p.1 : ℂ))‖⁻¹ := by
  unfold denseSaddleGraphAmplitude
  rw [norm_div, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hh := norm_exp_mul_quotient_le
    (denseSaddleQuadraticPhase t x ((u : ℂ) + Complex.I * (p.2 : ℂ)))
    (denseSaddleQuadraticPhase t x ((p.1 : ℂ) + Complex.I * (H p.1 : ℂ)))
    (denseSaddlePairedPolynomial a N ((u : ℂ) + Complex.I * (p.2 : ℂ)))
    (denseSaddlePairedPolynomial a N ((p.1 : ℂ) + Complex.I * (H p.1 : ℂ))) hQ
  change _ ≤ Real.exp (denseSaddleRealPhase a N t x ((u : ℂ) + Complex.I * (p.2 : ℂ)) -
    denseSaddleRealPhase a N t x ((p.1 : ℂ) + Complex.I * (H p.1 : ℂ))) at hh
  rw [denseSaddleRealPhase_vertical a N t u x p.2] at hh
  exact hh

/-- Continuity of the graph on its finite interval suffices for joint
measurability of the actual rational amplitude, including inverse zero. -/
theorem aestronglyMeasurable_denseSaddleGraphAmplitude
    (a : ℕ → ℝ) (N : ℕ) (t x u A B : ℝ) {H : ℝ → ℝ}
    (hH : ContinuousOn H (Icc A B)) :
    AEStronglyMeasurable (denseSaddleGraphAmplitude a N t x u H)
      (volume.restrict (Icc A B ×ˢ (univ : Set ℝ))) := by
  have hHc : ContinuousOn (fun p : ℝ × ℝ => H p.1) (Icc A B ×ˢ (univ : Set ℝ)) :=
    hH.comp continuous_fst.continuousOn (fun p hp => hp.1)
  have hHm := hHc.aemeasurable (μ := volume) (measurableSet_Icc.prod MeasurableSet.univ)
  have hw : AEMeasurable (fun p : ℝ × ℝ => (u : ℂ) + Complex.I * (p.2 : ℂ))
      (volume.restrict (Icc A B ×ˢ (univ : Set ℝ))) := by fun_prop
  have hz : AEMeasurable (fun p : ℝ × ℝ => (p.1 : ℂ) + Complex.I * (H p.1 : ℂ))
      (volume.restrict (Icc A B ×ˢ (univ : Set ℝ))) := by
    exact (Complex.measurable_ofReal.comp_aemeasurable measurable_fst.aemeasurable).add
      (aemeasurable_const.mul (Complex.measurable_ofReal.comp_aemeasurable hHm))
  have hPoly : Measurable (denseSaddlePairedPolynomial a N) := by
    unfold denseSaddlePairedPolynomial
    fun_prop
  have hQuad : Measurable (denseSaddleQuadraticPhase t x) := by
    unfold denseSaddleQuadraticPhase
    fun_prop
  exact ((((hQuad.comp_aemeasurable hw).sub (hQuad.comp_aemeasurable hz)).cexp.mul
    ((hPoly.comp_aemeasurable hw).div (hPoly.comp_aemeasurable hz))).div
      (hw.sub hz)).aestronglyMeasurable

/-- Actual finite polynomial integrability on a local graph. Its only
horizontal hypotheses are the literal quadratic real-phase gap and
Lipschitz shear estimate. The vertical gap is discharged by Lemma 5.10. -/
theorem integrableOn_and_norm_integral_denseSaddleGraphAmplitude_le
    {a : ℕ → ℝ} {N : ℕ} (ha : ∀ j < N, a (j + 1) ≠ 0)
    {t x u v c C A B : ℝ} {H : ℝ → ℝ}
    (ht : 0 < t) (hv : 0 < v) (hc : 0 < c) (hC : 0 ≤ C)
    (hcritical : t * denseSaddleResolvent a N 2 u v = 1)
    (hcount : c * v ^ 2 ≤ (densePairRoots a N (Icc (u - v) (u + v))).toReal)
    (hH : ContinuousOn H (Icc A B))
    (hLip : ∀ r ∈ Icc A B, |H r - v| ≤ C * |r - u|)
    (hQ : ∀ r ∈ Icc A B, denseSaddlePairedPolynomial a N ((r : ℂ) + Complex.I * (H r : ℂ)) ≠ 0)
    (hgap : ∀ r ∈ Icc A B,
      (c / 24) * (r - u) ^ 2 ≤ denseSaddleRealPhase a N t x ((r : ℂ) + Complex.I * (H r : ℂ)) -
        denseSaddleVerticalPhase a N t u x v) :
    IntegrableOn (denseSaddleGraphAmplitude a N t x u H) (Icc A B ×ˢ (univ : Set ℝ)) ∧
      ‖∫ p in Icc A B ×ˢ (univ : Set ℝ), denseSaddleGraphAmplitude a N t x u H p‖ ≤
        (1 + C) * (2 * Real.pi * Real.sqrt (Real.pi / (c / 24))) := by
  suffices hb : ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Icc A B ×ˢ (univ : Set ℝ)),
      ‖denseSaddleGraphAmplitude a N t x u H p‖ ≤
        1 * (Real.exp (-(c / 24) * ((p.1 - u) ^ 2 + (|p.2| - v) ^ 2)) *
          ‖((u : ℂ) + Complex.I * (p.2 : ℂ)) - ((p.1 : ℂ) + Complex.I * (H p.1 : ℂ))‖⁻¹) by
    simpa only [one_mul] using
      integrableOn_and_norm_integral_le_dense_graph_bound (c := c / 24) (M := 1)
        (by positivity) hv.le hC zero_le_one hLip
        (aestronglyMeasurable_denseSaddleGraphAmplitude a N t x u A B hH) hb
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ),
    ae_restrict_of_ae (by
      rw [Measure.volume_eq_prod ℝ ℝ]
      exact (Measure.ae_prod_iff_ae_ae (by measurability : MeasurableSet {p : ℝ × ℝ | p.2 ≠ 0})).mpr
        (Eventually.of_forall (fun _ => Measure.ae_ne volume (0 : ℝ))))] with p hp hs
  have hV := denseSaddleVerticalPhase_quadratic_gap_off_zero (x := x) ha ht hv hc.le hcritical hcount hs
  have hR := hgap p.1 hp.1
  have hsum : denseSaddleVerticalPhase a N t u x p.2 -
      denseSaddleRealPhase a N t x ((p.1 : ℂ) + Complex.I * (H p.1 : ℂ)) ≤
      -(c / 24) * ((p.1 - u) ^ 2 + (|p.2| - v) ^ 2) := by nlinarith
  simpa only [one_mul] using
    (norm_denseSaddleGraphAmplitude_le a N t x u H p (hQ p.1 hp.1)).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsum) (by positivity))

/-- Uniform L1 control of the literal local Q_N amplitude, for arclength
factors and absolute-continuity removal of crossing arcs. -/
theorem integral_norm_denseSaddleGraphAmplitude_le
    {a : ℕ → ℝ} {N : ℕ} (ha : ∀ j < N, a (j + 1) ≠ 0)
    {t x u v c C A B : ℝ} {H : ℝ → ℝ}
    (ht : 0 < t) (hv : 0 < v) (hc : 0 < c) (hC : 0 ≤ C)
    (hcritical : t * denseSaddleResolvent a N 2 u v = 1)
    (hcount : c * v ^ 2 ≤ (densePairRoots a N (Icc (u - v) (u + v))).toReal)
    (hH : ContinuousOn H (Icc A B))
    (hLip : ∀ r ∈ Icc A B, |H r - v| ≤ C * |r - u|)
    (hQ : ∀ r ∈ Icc A B, denseSaddlePairedPolynomial a N ((r : ℂ) + Complex.I * (H r : ℂ)) ≠ 0)
    (hgap : ∀ r ∈ Icc A B,
      (c / 24) * (r - u) ^ 2 ≤ denseSaddleRealPhase a N t x ((r : ℂ) + Complex.I * (H r : ℂ)) -
        denseSaddleVerticalPhase a N t u x v) :
    (∫ p in Icc A B ×ˢ (univ : Set ℝ), ‖denseSaddleGraphAmplitude a N t x u H p‖) ≤
        (1 + C) * (2 * Real.pi * Real.sqrt (Real.pi / (c / 24))) := by
  suffices hb : ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Icc A B ×ˢ (univ : Set ℝ)),
      ‖denseSaddleGraphAmplitude a N t x u H p‖ ≤
        1 * (Real.exp (-(c / 24) * ((p.1 - u) ^ 2 + (|p.2| - v) ^ 2)) *
          ‖((u : ℂ) + Complex.I * (p.2 : ℂ)) - ((p.1 : ℂ) + Complex.I * (H p.1 : ℂ))‖⁻¹) by
    simpa only [one_mul] using
      integral_norm_le_dense_graph_bound (c := c / 24) (M := 1)
        (by positivity) hv.le hC zero_le_one hLip
        (aestronglyMeasurable_denseSaddleGraphAmplitude a N t x u A B hH) hb
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ),
    ae_restrict_of_ae (by
      rw [Measure.volume_eq_prod ℝ ℝ]
      exact (Measure.ae_prod_iff_ae_ae (by measurability : MeasurableSet {p : ℝ × ℝ | p.2 ≠ 0})).mpr
        (Eventually.of_forall (fun _ => Measure.ae_ne volume (0 : ℝ))))] with p hp hs
  have hV := denseSaddleVerticalPhase_quadratic_gap_off_zero (x := x) ha ht hv hc.le hcritical hcount hs
  have hR := hgap p.1 hp.1
  have hsum : denseSaddleVerticalPhase a N t u x p.2 -
      denseSaddleRealPhase a N t x ((p.1 : ℂ) + Complex.I * (H p.1 : ℂ)) ≤
      -(c / 24) * ((p.1 - u) ^ 2 + (|p.2| - v) ^ 2) := by nlinarith
  simpa only [one_mul] using
    (norm_denseSaddleGraphAmplitude_le a N t x u H p (hQ p.1 hp.1)).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsum) (by positivity))

end InfiniteDyson
