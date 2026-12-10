module

public import InfiniteDyson.DenseSaddleCrossingResidue
public import InfiniteDyson.DenseSaddleOuterPhase
public import InfiniteDyson.DenseSaddleVerticalPhaseGraph
public import InfiniteDyson.DenseSaddleVerticalShiftIntegrated

/-! Actual local positive-abscissa graph chart bounds in Proposition
5.12 of Assiotis–Li v1. Reflection concerns only the vertical variable;
the bounded measurable tangent need not respect conjugation. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace InfiniteDyson

private theorem local_chart_product_measure (A B : ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict (Icc A B ×ˢ (univ : Set ℝ)) =
      (volume.restrict (Icc A B)).prod volume := by
  rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ]

/-- The upper chart is exactly the previously controlled rational
polynomial amplitude, multiplied by its actual tangent. -/
theorem denseVerticalChartIntegrand_upper_eq (a : ℕ → ℝ) (N : ℕ) (t x u : ℝ)
    (H : ℝ → ℝ) (g : ℝ → ℂ) (p : ℝ × ℝ) :
    denseVerticalChartIntegrand a N false t x (denseSaddleGraphPoint H 1) g u p =
      g p.1 * denseSaddleGraphAmplitude a N t x u H p := by
  simp [denseVerticalChartIntegrand, denseVerticalSourceKernel, denseVerticalShiftNumerator,
    denseSaddleGraphAmplitude, denseSaddleGraphPoint, denseVerticalLinePoint]

/-- Conjugation of the actual amplitude changes the graph sign and
reflects only the inner vertical parameter. -/
theorem denseSaddleGraphAmplitude_neg_height
    (a : ℕ → ℝ) (N : ℕ) (t x u : ℝ) (H : ℝ → ℝ) (p : ℝ × ℝ) :
    denseSaddleGraphAmplitude a N t x u (fun r => -H r) p =
      starRingEnd ℂ (denseSaddleGraphAmplitude a N t x u H (p.1, -p.2)) := by
  simp [denseSaddleGraphAmplitude, denseSaddleQuadraticPhase, denseSaddlePairedPolynomial,
    map_prod, map_div₀, ← Complex.exp_conj]
  rw [show starRingEnd ℂ (2 : ℂ) = 2 from Complex.conj_ofReal (2 : ℝ)]

/-- Reflection of the vertical coordinate preserves the actual product
measure on every finite outer-chart interval. -/
theorem measurePreserving_local_vertical_reflection (A B : ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ => (p.1, -p.2))
      ((volume.restrict (Icc A B)).prod volume) ((volume.restrict (Icc A B)).prod volume) := by
  exact (MeasurePreserving.id (volume.restrict (Icc A B))).prod (Measure.measurePreserving_neg volume)

/-- Reflected amplitudes have the same L1 integral on the chart strip. -/
theorem local_vertical_reflection_integral_norm {f : ℝ × ℝ → ℂ} {A B : ℝ}
    (hf : IntegrableOn f (Icc A B ×ˢ (univ : Set ℝ))) :
    IntegrableOn (fun p : ℝ × ℝ => ‖f (p.1, -p.2)‖) (Icc A B ×ˢ (univ : Set ℝ)) ∧
      (∫ p in Icc A B ×ˢ (univ : Set ℝ), ‖f (p.1, -p.2)‖) =
        ∫ p in Icc A B ×ˢ (univ : Set ℝ), ‖f p‖ := by
  change Integrable f _ at hf
  rw [local_chart_product_measure] at hf
  have href := (measurePreserving_local_vertical_reflection A B).integrable_comp_of_integrable hf.norm
  have href' : Integrable (fun p : ℝ × ℝ => ‖f (p.1, -p.2)‖)
      ((volume.restrict (Icc A B)).prod volume) := href
  constructor
  · change Integrable _ _
    rwa [local_chart_product_measure]
  · rw [local_chart_product_measure, integral_prod _ href', integral_prod _ hf.norm]
    apply integral_congr_ae
    exact Eventually.of_forall (fun r => integral_neg_eq_self (fun s => ‖f (r, s)‖) volume)

private theorem integrableOn_and_integral_norm_fst_mul
    {f : ℝ × ℝ → ℂ} {g : ℝ → ℂ} {A B G : ℝ} (_hG : 0 ≤ G)
    (hf : IntegrableOn f (Icc A B ×ˢ (univ : Set ℝ)))
    (hg : AEStronglyMeasurable g (volume.restrict (Icc A B)))
    (hbound : ∀ r ∈ Icc A B, ‖g r‖ ≤ G) :
    IntegrableOn (fun p : ℝ × ℝ => g p.1 * f p) (Icc A B ×ˢ (univ : Set ℝ)) ∧
      (∫ p in Icc A B ×ˢ (univ : Set ℝ), ‖g p.1 * f p‖) ≤
        G * ∫ p in Icc A B ×ˢ (univ : Set ℝ), ‖f p‖ := by
  have hgm : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1)
      (volume.restrict (Icc A B ×ˢ (univ : Set ℝ))) := by
    rw [local_chart_product_measure]
    exact hg.comp_fst
  have hb : ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Icc A B ×ˢ (univ : Set ℝ)),
      ‖g p.1 * f p‖ ≤ G * ‖f p‖ := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with p hp
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbound p.1 hp.1) (norm_nonneg _)
  have hi := (hf.norm.const_mul G).mono' (hgm.mul hf.aestronglyMeasurable) hb
  refine ⟨hi, ?_⟩
  exact (integral_mono_ae hi.norm (hf.norm.const_mul G) hb).trans_eq (integral_const_mul _ _)

/-- The actual chart integrand on either signed graph is its literal
rational polynomial amplitude times the given tangent. -/
theorem denseVerticalChartIntegrand_graph_eq (a : ℕ → ℝ) (N : ℕ) (t x u sign : ℝ)
    (H : ℝ → ℝ) (g : ℝ → ℂ) (p : ℝ × ℝ) :
    denseVerticalChartIntegrand a N false t x (denseSaddleGraphPoint H sign) g u p =
      g p.1 * denseSaddleGraphAmplitude a N t x u (fun r => sign * H r) p := by
  simp [denseVerticalChartIntegrand, denseVerticalSourceKernel, denseVerticalShiftNumerator,
    denseSaddleGraphAmplitude, denseSaddleGraphPoint, denseVerticalLinePoint]

/-- Uniform actual local-chart integrability and L1 control on both
upper and lower graphs. The same positive saddle is used for both;
vertical reflection and conjugation supply the lower graph estimate. -/
theorem integrableOn_and_integral_norm_denseSaddleLocalChart_le
    {a : ℕ → ℝ} {N : ℕ} (ha : ∀ j < N, a (j + 1) ≠ 0)
    {t x u c L G A B sign : ℝ} {H : ℝ → ℝ} {g : ℝ → ℂ}
    (ht : 0 < t) (hv : 0 < H u) (hc : 0 < c) (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hcritical : t * denseSaddleResolvent a N 2 u (H u) = 1)
    (hcount : c * (H u) ^ 2 ≤ (densePairRoots a N (Icc (u - H u) (u + H u))).toReal)
    (hH : ContinuousOn H (Icc A B)) (hHpos : ∀ r ∈ Icc A B, 0 < H r)
    (hLip : ∀ r ∈ Icc A B, |H r - H u| ≤ L * |r - u|)
    (hgap : ∀ r ∈ Icc A B,
      (c / 24) * (r - u) ^ 2 ≤ denseSaddleRealPhase a N t x ((r : ℂ) + Complex.I * (H r : ℂ)) -
        denseSaddleVerticalPhase a N t u x (H u))
    (hg : AEStronglyMeasurable g (volume.restrict (Icc A B)))
    (hgBound : ∀ r ∈ Icc A B, ‖g r‖ ≤ G) (hSign : |sign| = 1) :
    IntegrableOn (denseVerticalChartIntegrand a N false t x (denseSaddleGraphPoint H sign) g u)
      (Icc A B ×ˢ (univ : Set ℝ)) ∧
      (∫ p in Icc A B ×ˢ (univ : Set ℝ),
        ‖denseVerticalChartIntegrand a N false t x (denseSaddleGraphPoint H sign) g u p‖) ≤
        G * (1 + L) * (2 * Real.pi * Real.sqrt (Real.pi / (c / 24))) := by
  have hQ : ∀ r ∈ Icc A B, denseSaddlePairedPolynomial a N ((r : ℂ) + Complex.I * (H r : ℂ)) ≠ 0 := by
    intro r hr
    apply denseSaddlePairedPolynomial_ne_zero_of_im_ne_zero ha
    simpa [Complex.mul_im] using (hHpos r hr).ne'
  have hPlus := (integrableOn_and_norm_integral_denseSaddleGraphAmplitude_le ha ht hv hc hL
    hcritical hcount hH hLip hQ hgap).1
  have hPlusL1 := integral_norm_denseSaddleGraphAmplitude_le ha ht hv hc hL hcritical hcount hH hLip hQ hgap
  have hRef := local_vertical_reflection_integral_norm hPlus
  have hMinusMeas := aestronglyMeasurable_denseSaddleGraphAmplitude a N t x u A B hH.neg
  have hNorm (p : ℝ × ℝ) :
      ‖denseSaddleGraphAmplitude a N t x u (fun r => -H r) p‖ =
        ‖denseSaddleGraphAmplitude a N t x u H (p.1, -p.2)‖ := by
    rw [denseSaddleGraphAmplitude_neg_height, Complex.norm_conj]
  have hMinus : IntegrableOn (denseSaddleGraphAmplitude a N t x u (fun r => -H r))
      (Icc A B ×ˢ (univ : Set ℝ)) := by
    apply hRef.1.mono' hMinusMeas
    exact Eventually.of_forall (fun p => (hNorm p).le)
  have hMinusL1 : (∫ p in Icc A B ×ˢ (univ : Set ℝ),
      ‖denseSaddleGraphAmplitude a N t x u (fun r => -H r) p‖) ≤
        (1 + L) * (2 * Real.pi * Real.sqrt (Real.pi / (c / 24))) := by
    calc
      _ = ∫ p in Icc A B ×ˢ (univ : Set ℝ),
          ‖denseSaddleGraphAmplitude a N t x u H (p.1, -p.2)‖ :=
        integral_congr_ae (Eventually.of_forall hNorm)
      _ = _ := hRef.2
      _ ≤ _ := hPlusL1
  have hsgn : sign = 1 ∨ sign = -1 := by
    by_cases hs : 0 ≤ sign
    · exact Or.inl (by simpa only [abs_of_nonneg hs] using hSign)
    · exact Or.inr (by rw [abs_of_neg (lt_of_not_ge hs)] at hSign; linarith)
  have heq : denseVerticalChartIntegrand a N false t x (denseSaddleGraphPoint H sign) g u =
      fun p : ℝ × ℝ => g p.1 * denseSaddleGraphAmplitude a N t x u (fun r => sign * H r) p := by
    funext p
    exact denseVerticalChartIntegrand_graph_eq a N t x u sign H g p
  rw [heq]
  rcases hsgn with rfl | rfl
  · simp only [one_mul]
    obtain ⟨hi, hb⟩ := integrableOn_and_integral_norm_fst_mul hG hPlus hg hgBound
    refine ⟨hi, ?_⟩
    exact hb.trans (by nlinarith [mul_le_mul_of_nonneg_left hPlusL1 hG])
  · simp only [neg_one_mul]
    obtain ⟨hi, hb⟩ := integrableOn_and_integral_norm_fst_mul hG hMinus hg hgBound
    refine ⟨hi, ?_⟩
    exact hb.trans (by nlinarith [mul_le_mul_of_nonneg_left hMinusL1 hG])

/-- Specialization to the source graph tangent. A measurable height
slope bounded by `L` gives the explicit square shear/arclength constant. -/
theorem integrableOn_and_integral_norm_denseSaddleLocalGraphTangent_le
    {a : ℕ → ℝ} {N : ℕ} (ha : ∀ j < N, a (j + 1) ≠ 0)
    {t x u c L A B sign : ℝ} {H H' : ℝ → ℝ}
    (ht : 0 < t) (hv : 0 < H u) (hc : 0 < c) (hL : 0 ≤ L)
    (hcritical : t * denseSaddleResolvent a N 2 u (H u) = 1)
    (hcount : c * (H u) ^ 2 ≤ (densePairRoots a N (Icc (u - H u) (u + H u))).toReal)
    (hH : ContinuousOn H (Icc A B)) (hHpos : ∀ r ∈ Icc A B, 0 < H r)
    (hLip : ∀ r ∈ Icc A B, |H r - H u| ≤ L * |r - u|)
    (hgap : ∀ r ∈ Icc A B,
      (c / 24) * (r - u) ^ 2 ≤ denseSaddleRealPhase a N t x ((r : ℂ) + Complex.I * (H r : ℂ)) -
        denseSaddleVerticalPhase a N t u x (H u))
    (hSlopeMeas : AEStronglyMeasurable H' (volume.restrict (Icc A B)))
    (hSlope : ∀ r ∈ Icc A B, |H' r| ≤ L) (hSign : |sign| = 1) :
    IntegrableOn (denseVerticalChartIntegrand a N false t x (denseSaddleGraphPoint H sign)
      (denseSaddleGraphTangent H' sign) u) (Icc A B ×ˢ (univ : Set ℝ)) ∧
      (∫ p in Icc A B ×ˢ (univ : Set ℝ),
        ‖denseVerticalChartIntegrand a N false t x (denseSaddleGraphPoint H sign)
          (denseSaddleGraphTangent H' sign) u p‖) ≤
        (1 + L) ^ 2 * (2 * Real.pi * Real.sqrt (Real.pi / (c / 24))) := by
  have hm : AEStronglyMeasurable (denseSaddleGraphTangent H' sign) (volume.restrict (Icc A B)) := by
    have hc : Continuous (fun y : ℝ => (1 : ℂ) + Complex.I * ((sign * y : ℝ) : ℂ)) := by fun_prop
    unfold denseSaddleGraphTangent
    simpa only [Function.comp_def] using hc.comp_aestronglyMeasurable hSlopeMeas
  have hb : ∀ r ∈ Icc A B, ‖denseSaddleGraphTangent H' sign r‖ ≤ 1 + L := by
    intro r hr
    exact (norm_denseSaddleGraphTangent_le H' hSign r).trans (add_le_add_right (hSlope r hr) 1)
  simpa only [pow_two] using
    integrableOn_and_integral_norm_denseSaddleLocalChart_le ha ht hv hc hL (by linarith : 0 ≤ 1 + L)
      hcritical hcount hH hHpos hLip hgap hm hb hSign

end InfiniteDyson
