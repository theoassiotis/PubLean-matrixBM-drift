module

public import InfiniteDyson.DenseSaddleFiniteHeatBridgeSource
public import InfiniteDyson.DenseSaddleVerticalShiftRightChart
public import InfiniteDyson.DenseSaddleTailChart
public import InfiniteDyson.DenseSaddleNaturalKernel

/-! A common oriented real-chart API for the actual finite source contour.
Orientation is carried by the tangent; each carrier is a closed interval. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Polynomial Finset Set Filter
open scoped NNReal BigOperators Polynomial Topology
namespace InfiniteDyson
noncomputable section

structure DenseSaddleContourChart where
  position : ℝ → ℂ
  tangent : ℝ → ℂ
  lower : ℝ
  upper : ℝ

def DenseSaddleContourChart.carrier (C : DenseSaddleContourChart) : Set ℝ :=
  Icc C.lower C.upper

def DenseSaddleContourChart.integral (C : DenseSaddleContourChart) (f : ℂ → ℂ) : ℂ :=
  ∫ r in C.carrier, C.tangent r * f (C.position r)

def DenseSaddleContourChart.verticalIntegral (C : DenseSaddleContourChart)
    (a : ℕ → ℝ) (N : ℕ) (origin : Bool) (t x B : ℝ) : ℂ :=
  denseVerticalChartIntegral a N origin t x C.position C.tangent C.carrier B

/-- Upper graph (right to left), closing chord, lower graph (left to
right). Reflection negates both the position and the oriented tangent. -/
def denseSaddleLoopCharts (reflect : Bool) (H H' : ℝ → ℝ) (U R : ℝ) :
    Fin 3 → DenseSaddleContourChart :=
  ![⟨denseTailGraphPoint reflect H 1, fun r => -denseTailGraphTangent reflect H' 1 r, U, R⟩,
    ⟨finiteContourSegment (denseTailGraphPoint reflect H 1 U) (denseTailGraphPoint reflect H (-1) U),
      fun _ => denseTailGraphPoint reflect H (-1) U - denseTailGraphPoint reflect H 1 U, 0, 1⟩,
    ⟨denseTailGraphPoint reflect H (-1), denseTailGraphTangent reflect H' (-1), U, R⟩]

@[simp] theorem denseSaddleLoopCharts_zero_position (reflect : Bool) (H H' : ℝ → ℝ) (U R : ℝ) :
    (denseSaddleLoopCharts reflect H H' U R 0).position = denseTailGraphPoint reflect H 1 := rfl
@[simp] theorem denseSaddleLoopCharts_zero_tangent (reflect : Bool) (H H' : ℝ → ℝ) (U R : ℝ) :
    (denseSaddleLoopCharts reflect H H' U R 0).tangent = fun r => -denseTailGraphTangent reflect H' 1 r := rfl
@[simp] theorem denseSaddleLoopCharts_zero_lower (reflect : Bool) (H H' : ℝ → ℝ) (U R : ℝ) :
    (denseSaddleLoopCharts reflect H H' U R 0).lower = U := rfl
@[simp] theorem denseSaddleLoopCharts_zero_upper (reflect : Bool) (H H' : ℝ → ℝ) (U R : ℝ) :
    (denseSaddleLoopCharts reflect H H' U R 0).upper = R := rfl
@[simp] theorem denseSaddleLoopCharts_one_position (reflect : Bool) (H H' : ℝ → ℝ) (U R : ℝ) :
    (denseSaddleLoopCharts reflect H H' U R 1).position =
      finiteContourSegment (denseTailGraphPoint reflect H 1 U) (denseTailGraphPoint reflect H (-1) U) := rfl
@[simp] theorem denseSaddleLoopCharts_one_tangent (reflect : Bool) (H H' : ℝ → ℝ) (U R : ℝ) :
    (denseSaddleLoopCharts reflect H H' U R 1).tangent =
      fun _ => denseTailGraphPoint reflect H (-1) U - denseTailGraphPoint reflect H 1 U := rfl
@[simp] theorem denseSaddleLoopCharts_one_lower (reflect : Bool) (H H' : ℝ → ℝ) (U R : ℝ) :
    (denseSaddleLoopCharts reflect H H' U R 1).lower = 0 := rfl
@[simp] theorem denseSaddleLoopCharts_one_upper (reflect : Bool) (H H' : ℝ → ℝ) (U R : ℝ) :
    (denseSaddleLoopCharts reflect H H' U R 1).upper = 1 := rfl
@[simp] theorem denseSaddleLoopCharts_two_position (reflect : Bool) (H H' : ℝ → ℝ) (U R : ℝ) :
    (denseSaddleLoopCharts reflect H H' U R 2).position = denseTailGraphPoint reflect H (-1) := rfl
@[simp] theorem denseSaddleLoopCharts_two_tangent (reflect : Bool) (H H' : ℝ → ℝ) (U R : ℝ) :
    (denseSaddleLoopCharts reflect H H' U R 2).tangent = denseTailGraphTangent reflect H' (-1) := rfl
@[simp] theorem denseSaddleLoopCharts_two_lower (reflect : Bool) (H H' : ℝ → ℝ) (U R : ℝ) :
    (denseSaddleLoopCharts reflect H H' U R 2).lower = U := rfl
@[simp] theorem denseSaddleLoopCharts_two_upper (reflect : Bool) (H H' : ℝ → ℝ) (U R : ℝ) :
    (denseSaddleLoopCharts reflect H H' U R 2).upper = R := rfl

abbrev DenseSaddleSourceChartIndex (a : ℕ → ℝ) (m : ℕ) :=
  (Bool ⊕ ↥(denseCoreCenters a m)) × Fin 3

def denseSaddleSourceCharts (a : ℕ → ℝ) (m : ℕ) (δ : ℝ)
    (H H' : ℝ → ℝ) (U R : ℝ) : DenseSaddleSourceChartIndex a m → DenseSaddleContourChart :=
  fun p => match p.1 with
    | Sum.inl reflect => denseSaddleLoopCharts reflect H H' U R p.2
    | Sum.inr c => denseSaddleLoopCharts false (denseCoreHeight c δ) (fun _ => -1) (c-δ) (c+δ) p.2

@[simp] theorem denseSaddleSourceCharts_tail (a : ℕ → ℝ) (m : ℕ) (δ : ℝ)
    (H H' : ℝ → ℝ) (U R : ℝ) (reflect : Bool) (j : Fin 3) :
    denseSaddleSourceCharts a m δ H H' U R (Sum.inl reflect, j) =
      denseSaddleLoopCharts reflect H H' U R j := rfl
@[simp] theorem denseSaddleSourceCharts_core (a : ℕ → ℝ) (m : ℕ) (δ : ℝ)
    (H H' : ℝ → ℝ) (U R : ℝ) (c : ↥(denseCoreCenters a m)) (j : Fin 3) :
    denseSaddleSourceCharts a m δ H H' U R (Sum.inr c, j) =
      denseSaddleLoopCharts false (denseCoreHeight c δ) (fun _ => -1) (c-δ) (c+δ) j := rfl

theorem sum_integral_denseSaddleLoopCharts (reflect : Bool) (H H' : ℝ → ℝ)
    {U R : ℝ} (hUR : U ≤ R) (f : ℂ → ℂ) :
    (∑ j : Fin 3, (denseSaddleLoopCharts reflect H H' U R j).integral f) =
      denseSaddleSignedZContourIntegral reflect f H H' U R := by
  rw [Fin.sum_univ_three]
  simp only [DenseSaddleContourChart.integral, DenseSaddleContourChart.carrier,
    denseSaddleLoopCharts_zero_position, denseSaddleLoopCharts_zero_tangent,
    denseSaddleLoopCharts_zero_lower, denseSaddleLoopCharts_zero_upper,
    denseSaddleLoopCharts_one_position, denseSaddleLoopCharts_one_tangent,
    denseSaddleLoopCharts_one_lower, denseSaddleLoopCharts_one_upper,
    denseSaddleLoopCharts_two_position, denseSaddleLoopCharts_two_tangent,
    denseSaddleLoopCharts_two_lower, denseSaddleLoopCharts_two_upper]
  cases reflect <;>
    simp only [denseTailGraphPoint, denseTailGraphTangent, Bool.false_eq_true, ↓reduceIte,
      denseSaddleSignedZContourIntegral, denseSaddleZContourIntegral,
      denseSaddleReflectedZContourIntegral, denseSaddleCurveIntegral, finiteContourSegmentIntegral,
      intervalIntegral.integral_of_le hUR, intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc, neg_mul, integral_neg, neg_neg]

/-- The finite chart family is exactly the actual source contour, with
the same upper/chord/lower orientations on both tails and every core loop. -/
theorem sum_integral_denseSaddleSourceCharts (a : ℕ → ℝ) (m : ℕ)
    {δ U R : ℝ} (hδ : 0 ≤ δ) (hUR : U ≤ R) (H H' : ℝ → ℝ) (f : ℂ → ℂ) :
    (∑ j : DenseSaddleSourceChartIndex a m, (denseSaddleSourceCharts a m δ H H' U R j).integral f) =
      denseSaddleSourceZContourIntegral a m δ f H H' U R := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [denseSaddleSourceCharts_tail, denseSaddleSourceCharts_core,
    sum_integral_denseSaddleLoopCharts _ H H' hUR,
    Fintype.sum_bool, denseSaddleSignedZContourIntegral, Bool.false_eq_true, ↓reduceIte]
  have hc (c : ↥(denseCoreCenters a m)) :
      (∑ j : Fin 3, (denseSaddleLoopCharts false (denseCoreHeight c δ) (fun _ => -1)
        (c-δ) (c+δ) j).integral f) =
      denseSaddleZContourIntegral f (denseCoreHeight c δ) (fun _ => -1) (c-δ) (c+δ) :=
    sum_integral_denseSaddleLoopCharts false _ _ (by linarith) f
  simp_rw [hc]
  unfold denseSaddleSourceZContourIntegral
  rw [← Finset.sum_coe_sort (denseCoreCenters a m) (fun c =>
    denseSaddleZContourIntegral f (denseCoreHeight c δ) (fun _ => -1) (c-δ) (c+δ))]
  ring

theorem DenseSaddleContourChart.integrable_right
    (C : DenseSaddleContourChart) (a : ℕ → ℝ) (N : ℕ) (origin : Bool)
    {t : ℝ} (ht : 0 < t) (x B : ℝ)
    (hC : ContinuousOn C.position C.carrier)
    (hT : IntegrableOn C.tangent C.carrier)
    (hQ : ∀ r ∈ C.carrier, denseSaddlePairedPolynomial a N (C.position r) ≠ 0)
    (h0 : ∀ r ∈ C.carrier, origin = true → C.position r ≠ 0)
    (hB : ∀ r ∈ C.carrier, (C.position r).re < B) :
    IntegrableOn (denseVerticalChartIntegrand a N origin t x C.position C.tangent B)
      (C.carrier ×ˢ (univ : Set ℝ)) :=
  integrableOn_denseVerticalChartIntegrand_right a N origin ht x hC hT hQ h0 hB

theorem DenseSaddleContourChart.integral_const_mul (C : DenseSaddleContourChart)
    (c : ℂ) (f : ℂ → ℂ) :
    C.integral (fun z => c*f z) = c*C.integral f := by
  unfold DenseSaddleContourChart.integral
  calc
    _ = ∫ r in C.carrier, c*(C.tangent r * f (C.position r)) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun _ => by ring
    _ = _ := MeasureTheory.integral_const_mul _ _

theorem denseVerticalSourceKernel_factor_native (a : ℕ → ℝ) (N : ℕ) (origin : Bool)
    (t : ℝ≥0) (x : ℝ) (z w : ℂ) :
    denseVerticalSourceKernel a N origin (t:ℝ) x z w =
      Complex.exp (((w-x)^2)/(2*(t:ℂ))) *
        (Complex.exp (-((z-x)^2)/(2*(t:ℂ))) * ((w-z)⁻¹ *
          (denseSaddleNativePolynomial a origin N w / denseSaddleNativePolynomial a origin N z))) := by
  have hr : (denseSaddlePairedPolynomial a N w / denseSaddlePairedPolynomial a N z) *
      (w/z)^(if origin then 1 else 0 : ℕ) =
      denseSaddleNativePolynomial a origin N w / denseSaddleNativePolynomial a origin N z := by
    cases origin <;> simp [denseSaddleNativePolynomial, div_mul_div_comm, mul_comm]
  unfold denseVerticalSourceKernel denseVerticalShiftNumerator denseSaddleQuadraticPhase
  rw [sub_eq_add_neg, Complex.exp_add]
  rw [show -( (z-(x:ℂ))^2 / (2*(t:ℂ))) = -((z-x)^2)/(2*(t:ℂ)) by ring]
  rw [← hr]
  ring

theorem DenseSaddleContourChart.verticalIntegral_eq_reverse_iterated
    (C : DenseSaddleContourChart) (a : ℕ → ℝ) (N : ℕ) (origin : Bool) (t x B : ℝ)
    (hf : IntegrableOn (denseVerticalChartIntegrand a N origin t x C.position C.tangent B)
      (C.carrier ×ˢ (univ : Set ℝ))) :
    C.verticalIntegral a N origin t x B =
      Complex.I * ∫ s : ℝ, C.integral (fun z =>
        denseVerticalSourceKernel a N origin t x z (denseVerticalLinePoint B s)) := by
  have hμ : (volume : Measure (ℝ×ℝ)).restrict (C.carrier ×ˢ (univ : Set ℝ)) =
      (volume.restrict C.carrier).prod volume := by
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
  change Integrable _ _ at hf
  rw [hμ] at hf
  unfold DenseSaddleContourChart.verticalIntegral denseVerticalChartIntegral
  rw [hμ, integral_prod_symm _ hf]
  rfl

theorem DenseSaddleContourChart.integrable_reverse_iterated
    (C : DenseSaddleContourChart) (a : ℕ → ℝ) (N : ℕ) (origin : Bool) (t x B : ℝ)
    (hf : IntegrableOn (denseVerticalChartIntegrand a N origin t x C.position C.tangent B)
      (C.carrier ×ˢ (univ : Set ℝ))) :
    Integrable (fun s : ℝ => C.integral (fun z =>
      denseVerticalSourceKernel a N origin t x z (denseVerticalLinePoint B s))) volume := by
  have hμ : (volume : Measure (ℝ×ℝ)).restrict (C.carrier ×ˢ (univ : Set ℝ)) =
      (volume.restrict C.carrier).prod volume := by
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
  change Integrable _ _ at hf
  rw [hμ] at hf
  exact hf.integral_prod_right

theorem sum_verticalIntegral_eq_reverse_iterated
    {ι : Type*} [Fintype ι] (C : ι → DenseSaddleContourChart)
    (a : ℕ → ℝ) (N : ℕ) (origin : Bool) (t x B : ℝ)
    (hf : ∀ i, IntegrableOn (denseVerticalChartIntegrand a N origin t x (C i).position (C i).tangent B)
      ((C i).carrier ×ˢ (univ : Set ℝ))) :
    (∑ i, (C i).verticalIntegral a N origin t x B) =
      Complex.I * ∫ s : ℝ, ∑ i, (C i).integral (fun z =>
        denseVerticalSourceKernel a N origin t x z (denseVerticalLinePoint B s)) := by
  simp_rw [DenseSaddleContourChart.verticalIntegral_eq_reverse_iterated _ a N origin t x B (hf _)]
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun i _ =>
    (C i).integrable_reverse_iterated a N origin t x B (hf i))]

/-- Fubini matches the chart convention, including its upward `i ds`
Jacobian, to the literal finite source contour integral. -/
theorem sum_verticalIntegral_denseSaddleSourceCharts
    (a : ℕ → ℝ) (m N : ℕ) (origin : Bool) {δ U R : ℝ}
    (hδ : 0 ≤ δ) (hUR : U ≤ R) (H H' : ℝ → ℝ) (t : ℝ≥0) (x B : ℝ)
    (hf : ∀ j : DenseSaddleSourceChartIndex a m,
      let C := denseSaddleSourceCharts a m δ H H' U R j
      IntegrableOn (denseVerticalChartIntegrand a N origin (t:ℝ) x C.position C.tangent B)
        (C.carrier ×ˢ (univ : Set ℝ))) :
    (∑ j : DenseSaddleSourceChartIndex a m,
      (denseSaddleSourceCharts a m δ H H' U R j).verticalIntegral a N origin (t:ℝ) x B) =
      Complex.I * ∫ s : ℝ, denseSaddleVerticalGaussian t x B s *
        denseSaddleSourceZContourIntegral a m δ
          (fun z : ℂ => Complex.exp (-((z-x)^2)/(2*(t:ℂ))) *
            ((((B:ℂ)+Complex.I*(s:ℂ))-z)⁻¹ *
              (denseSaddleNativePolynomial a origin N ((B:ℂ)+Complex.I*(s:ℂ)) /
                denseSaddleNativePolynomial a origin N z))) H H' U R := by
  rw [sum_verticalIntegral_eq_reverse_iterated _ a N origin (t:ℝ) x B hf]
  congr 1
  apply integral_congr_ae
  filter_upwards with s
  have he : (fun z => denseVerticalSourceKernel a N origin (t:ℝ) x z (denseVerticalLinePoint B s)) =
      (fun z => denseSaddleVerticalGaussian t x B s *
        (Complex.exp (-((z-x)^2)/(2*(t:ℂ))) *
          ((((B:ℂ)+Complex.I*(s:ℂ))-z)⁻¹ *
            (denseSaddleNativePolynomial a origin N ((B:ℂ)+Complex.I*(s:ℂ)) /
              denseSaddleNativePolynomial a origin N z)))) := by
    funext z
    exact denseVerticalSourceKernel_factor_native a N origin t x z (denseVerticalLinePoint B s)
  rw [he]
  simp_rw [DenseSaddleContourChart.integral_const_mul]
  rw [← Finset.mul_sum, sum_integral_denseSaddleSourceCharts a m hδ hUR]

/-- Exact native finite kernel as the sum of the actual joint charts,
with the source prefactor `1 / ((2πi)^2 t)`. -/
theorem finiteGaussianHeatDualKernel_diagonal_chart_sum_of_integrable
    {n : ℕ} {a : ℕ → ℝ} (ha : PositiveRootSequence a) (origin : Bool)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (e : Fin n ≃ denseSaddleNativePoleIndex origin N) {U R δ : ℝ}
    (hLeft : a m < U) (hRight : U < a (m+1)) (hUR : U < R) (hR : a N < R) (hδ : 0 < δ)
    (hinside : ∀ c ∈ denseCoreCenters a m, |c|+δ < U)
    (hsep : ∀ c ∈ denseCoreCenters a m, ∀ d ∈ denseCoreCenters a m, c ≠ d → 2*δ < |c-d|)
    (t : ℝ≥0) (ht : t ≠ 0) (x B : ℝ) (hB : R < B)
    {H H' : ℝ → ℝ} (hH : ContinuousOn H (Icc U R))
    (hPos : ∀ u ∈ Ico U R, 0 < H u) (hZero : H R = 0)
    (hdH : ∀ u ∈ Ioo U R, HasDerivAt H (H' u) u)
    (hiH : IntervalIntegrable H' volume U R)
    (hf : ∀ j : DenseSaddleSourceChartIndex a m,
      let C := denseSaddleSourceCharts a m δ H H' U R j
      IntegrableOn (denseVerticalChartIntegrand a N origin (t:ℝ) x C.position C.tangent B)
        (C.carrier ×ˢ (univ : Set ℝ))) :
    finiteGaussianHeatDualKernel (fun i => denseSaddleNativePoleNode a origin N (e i)) t x t x =
      ((2*(Real.pi:ℂ)*Complex.I)^2*(t:ℂ))⁻¹ *
        ∑ j : DenseSaddleSourceChartIndex a m,
          (denseSaddleSourceCharts a m δ H H' U R j).verticalIntegral a N origin (t:ℝ) x B := by
  rw [sum_verticalIntegral_denseSaddleSourceCharts a m N origin hδ.le hUR.le H H' t x B hf]
  rw [finiteGaussianHeatDualKernel_diagonal_source ha origin hm hN e hLeft hRight hUR hR hδ
    hinside hsep t ht x B hB hH hPos hZero hdH hiH]
  let f := fun s : ℝ => denseSaddleVerticalGaussian t x B s *
    denseSaddleSourceZContourIntegral a m δ
      (fun z : ℂ => Complex.exp (-((z-x)^2)/(2*(t:ℂ))) *
        ((((B:ℂ)+Complex.I*(s:ℂ))-z)⁻¹ *
          (denseSaddleNativePolynomial a origin N ((B:ℂ)+Complex.I*(s:ℂ)) /
            denseSaddleNativePolynomial a origin N z))) H H' U R
  have hcomm : (fun s : ℝ => denseSaddleVerticalGaussian t x B s *
      ((2*(Real.pi:ℂ)*Complex.I)⁻¹ *
        denseSaddleSourceZContourIntegral a m δ
          (fun z : ℂ => Complex.exp (-((z-x)^2)/(2*(t:ℂ))) *
            ((((B:ℂ)+Complex.I*(s:ℂ))-z)⁻¹ *
              (denseSaddleNativePolynomial a origin N ((B:ℂ)+Complex.I*(s:ℂ)) /
                denseSaddleNativePolynomial a origin N z))) H H' U R)) =
      (fun s => (2*(Real.pi:ℂ)*Complex.I)⁻¹ * f s) := by funext s; dsimp [f]; ring
  rw [hcomm, MeasureTheory.integral_const_mul]
  change (((2*Real.pi*(t:ℝ):ℝ):ℂ))⁻¹ * ((2*(Real.pi:ℂ)*Complex.I)⁻¹ * ∫ s, f s) =
    ((2*(Real.pi:ℂ)*Complex.I)^2*(t:ℂ))⁻¹ * (Complex.I * ∫ s, f s)
  have htC : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  push_cast
  field_simp [htC, Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

theorem continuousOn_denseSaddleLoopCharts (reflect : Bool) {H H' : ℝ → ℝ}
    {U R : ℝ} (hH : ContinuousOn H (Icc U R)) (j : Fin 3) :
    ContinuousOn (denseSaddleLoopCharts reflect H H' U R j).position
      (denseSaddleLoopCharts reflect H H' U R j).carrier := by
  have hg (sign : ℝ) : ContinuousOn (denseTailGraphPoint reflect H sign) (Icc U R) := by
    have hh : ContinuousOn (denseSaddleGraphPoint H sign) (Icc U R) := by
      exact Complex.continuous_ofReal.continuousOn.add
        ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hH)).const_mul Complex.I)
    cases reflect
    · exact hh
    · exact hh.neg
  fin_cases j
  · exact hg 1
  · apply Continuous.continuousOn
    change Continuous ((denseSaddleLoopCharts reflect H H' U R 1).position)
    rw [denseSaddleLoopCharts_one_position]
    unfold finiteContourSegment
    fun_prop
  · exact hg (-1)

theorem integrableOn_denseSaddleLoopCharts_tangent (reflect : Bool) {H H' : ℝ → ℝ}
    {U R : ℝ} (hUR : U ≤ R) (hiH : IntervalIntegrable H' volume U R) (j : Fin 3) :
    IntegrableOn (denseSaddleLoopCharts reflect H H' U R j).tangent
      (denseSaddleLoopCharts reflect H H' U R j).carrier := by
  have hg (sign : ℝ) : IntegrableOn (denseTailGraphTangent reflect H' sign) (Icc U R) := by
    have hh := (intervalIntegrable_iff_integrableOn_Icc_of_le hUR).mp
      (intervalIntegrable_denseSaddleGraphTangent hiH sign)
    cases reflect
    · exact hh
    · exact hh.neg
  fin_cases j
  · exact (hg 1).neg
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le (zero_le_one : (0:ℝ) ≤ 1)).mp
      intervalIntegrable_const
  · exact hg (-1)

@[simp] theorem denseSaddleLoopCharts_one_re (reflect : Bool) (H H' : ℝ → ℝ) (U R r : ℝ) :
    ((denseSaddleLoopCharts reflect H H' U R 1).position r).re = if reflect then -U else U := by
  cases reflect <;> simp [denseSaddleLoopCharts_one_position, denseTailGraphPoint,
    finiteContourSegment, denseSaddleGraphPoint, Complex.mul_re]

theorem denseSaddleLoopCharts_ne_real (reflect : Bool) {H H' : ℝ → ℝ}
    {U R b : ℝ} (hU : 0 < U) (hUR : U ≤ R)
    (hPos : ∀ u ∈ Ico U R, 0 < H u) (hCut : |b| ≠ U) (hBound : |b| < R)
    (j : Fin 3) {r : ℝ} (hr : r ∈ (denseSaddleLoopCharts reflect H H' U R j).carrier) :
    (denseSaddleLoopCharts reflect H H' U R j).position r ≠ (b:ℂ) := by
  have hg (sign : ℝ) (hs : sign ≠ 0) (hr : r ∈ Icc U R) :
      denseTailGraphPoint reflect H sign r ≠ (b:ℂ) := by
    intro he
    by_cases hrR : r < R
    · have hIm : (denseTailGraphPoint reflect H sign r).im ≠ 0 := by
        have hh := mul_ne_zero hs (hPos r ⟨hr.1,hrR⟩).ne'
        cases reflect <;> simpa [denseTailGraphPoint, denseSaddleGraphPoint, Complex.mul_im] using hh
      exact hIm (by rw [he]; rfl)
    · have heR : r = R := le_antisymm hr.2 (le_of_not_gt hrR)
      have hre := congrArg Complex.re he
      rw [denseTailGraphPoint_re, heR] at hre
      simp only [Complex.ofReal_re] at hre
      have hR : 0 < R := hU.trans_le hUR
      have habs : |b| = R := by
        rw [← hre]
        cases reflect <;> simp [abs_of_pos hR]
      exact (ne_of_lt hBound) habs
  fin_cases j
  · exact hg 1 one_ne_zero hr
  · intro he
    have hre := congrArg Complex.re he
    change ((denseSaddleLoopCharts reflect H H' U R 1).position r).re = b at hre
    rw [denseSaddleLoopCharts_one_re] at hre
    apply hCut
    rw [← hre]
    cases reflect <;> simp [abs_of_pos hU]
  · exact hg (-1) (by norm_num) hr

theorem denseSaddleLoopCharts_re_le (reflect : Bool) (H H' : ℝ → ℝ)
    {U R : ℝ} (hU : 0 ≤ U) (hUR : U ≤ R) (j : Fin 3) {r : ℝ}
    (hr : r ∈ (denseSaddleLoopCharts reflect H H' U R j).carrier) :
    ((denseSaddleLoopCharts reflect H H' U R j).position r).re ≤ R := by
  have hg (sign : ℝ) (hrange : r ∈ Icc U R) :
      (denseTailGraphPoint reflect H sign r).re ≤ R := by
    rw [denseTailGraphPoint_re]
    cases reflect <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith [hrange.1,hrange.2]
  fin_cases j
  · exact hg 1 hr
  · change ((denseSaddleLoopCharts reflect H H' U R 1).position r).re ≤ R
    rw [denseSaddleLoopCharts_one_re]
    cases reflect <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  · exact hg (-1) hr

theorem denseSaddleLoopCharts_core_mem_trace (c δ : ℝ) (j : Fin 3) {r : ℝ}
    (hr : r ∈ (denseSaddleLoopCharts false (denseCoreHeight c δ) (fun _ => -1) (c-δ) (c+δ) j).carrier) :
    (denseSaddleLoopCharts false (denseCoreHeight c δ) (fun _ => -1) (c-δ) (c+δ) j).position r ∈
      denseCoreLoopTrace c δ := by
  fin_cases j
  · exact Or.inl (Or.inl ⟨r,hr,rfl⟩)
  · exact Or.inr ⟨r,hr,rfl⟩
  · exact Or.inl (Or.inr ⟨r,hr,rfl⟩)

theorem denseSaddleLoopCharts_core_ne_source
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) {m : ℕ} {U δ c b : ℝ}
    (hRight : U < a (m+1)) (hδ : 0 < δ)
    (hinside : ∀ c ∈ denseCoreCenters a m, |c|+δ < U)
    (hsep : ∀ c ∈ denseCoreCenters a m, ∀ d ∈ denseCoreCenters a m, c ≠ d → 2*δ < |c-d|)
    (hc : c ∈ denseCoreCenters a m) (hb : denseCoreSource a b)
    (j : Fin 3) {r : ℝ}
    (hr : r ∈ (denseSaddleLoopCharts false (denseCoreHeight c δ) (fun _ => -1) (c-δ) (c+δ) j).carrier) :
    (denseSaddleLoopCharts false (denseCoreHeight c δ) (fun _ => -1) (c-δ) (c+δ) j).position r ≠ (b:ℂ) := by
  obtain ⟨hl,hu⟩ := denseCore_interval_endpoints_ne_source ha hRight hδ hinside hsep hc hb
  exact denseCoreLoopTrace_ne_real hl hu _ (denseSaddleLoopCharts_core_mem_trace c δ j hr)

theorem denseSaddleLoopCharts_core_re_le (c : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (j : Fin 3) {r : ℝ}
    (hr : r ∈ (denseSaddleLoopCharts false (denseCoreHeight c δ) (fun _ => -1) (c-δ) (c+δ) j).carrier) :
    ((denseSaddleLoopCharts false (denseCoreHeight c δ) (fun _ => -1) (c-δ) (c+δ) j).position r).re ≤ |c|+δ := by
  fin_cases j
  · change (denseCoreGraph c δ 1 r).re ≤ |c|+δ
    change r ∈ Icc (c-δ) (c+δ) at hr
    simp only [denseCoreGraph, denseSaddleGraphPoint, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, zero_mul, mul_zero, sub_self, add_zero]
    exact hr.2.trans (by linarith [le_abs_self c])
  · change ((denseSaddleLoopCharts false (denseCoreHeight c δ) (fun _ => -1) (c-δ) (c+δ) 1).position r).re ≤ |c|+δ
    rw [denseSaddleLoopCharts_one_re]
    simp only [Bool.false_eq_true, ↓reduceIte]
    linarith [le_abs_self c]
  · change (denseCoreGraph c δ (-1) r).re ≤ |c|+δ
    change r ∈ Icc (c-δ) (c+δ) at hr
    simp only [denseCoreGraph, denseSaddleGraphPoint, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, zero_mul, mul_zero, sub_self, add_zero]
    exact hr.2.trans (by linarith [le_abs_self c])

theorem denseSaddleSourceCharts_ne_source_le
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) {m N : ℕ} (hm : 1 ≤ m)
    {U R δ : ℝ} (hLeft : a m < U) (hRight : U < a (m+1)) (hUR : U < R)
    (hR : a N < R) (hδ : 0 < δ)
    (hinside : ∀ c ∈ denseCoreCenters a m, |c|+δ < U)
    (hsep : ∀ c ∈ denseCoreCenters a m, ∀ d ∈ denseCoreCenters a m, c ≠ d → 2*δ < |c-d|)
    (H H' : ℝ → ℝ) (hPos : ∀ u ∈ Ico U R, 0 < H u)
    (j : DenseSaddleSourceChartIndex a m) {r b : ℝ}
    (hr : r ∈ (denseSaddleSourceCharts a m δ H H' U R j).carrier)
    (hb : denseCoreSource a b) (hBound : |b| ≤ a N) :
    (denseSaddleSourceCharts a m δ H H' U R j).position r ≠ (b:ℂ) := by
  rcases j with ⟨reflect | c,k⟩
  · exact denseSaddleLoopCharts_ne_real reflect ((ha.1 m hm).trans hLeft) hUR.le hPos
      (denseCore_cut_abs_ne_source ha hm hLeft hRight hb) (hBound.trans_lt hR) k hr
  · exact denseSaddleLoopCharts_core_ne_source ha hRight hδ hinside hsep c.property hb k hr

/-- Every actual source chart is jointly absolutely integrable on the
right line. Pole exclusion, compactness and tangent integrability are
derived from the source cut gap and the given saddle/core geometry. -/
theorem denseSaddleSourceCharts_integrable_right
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {U R δ : ℝ} (hLeft : a m < U) (hRight : U < a (m+1)) (hUR : U < R)
    (hR : a N < R) (hδ : 0 < δ)
    (hinside : ∀ c ∈ denseCoreCenters a m, |c|+δ < U)
    (hsep : ∀ c ∈ denseCoreCenters a m, ∀ d ∈ denseCoreCenters a m, c ≠ d → 2*δ < |c-d|)
    {H H' : ℝ → ℝ} (hH : ContinuousOn H (Icc U R))
    (hPos : ∀ u ∈ Ico U R, 0 < H u) (hiH : IntervalIntegrable H' volume U R)
    (origin : Bool) {t : ℝ} (ht : 0 < t) (x B : ℝ) (hB : R < B)
    (j : DenseSaddleSourceChartIndex a m) :
    let C := denseSaddleSourceCharts a m δ H H' U R j
    IntegrableOn (denseVerticalChartIntegrand a N origin t x C.position C.tangent B)
      (C.carrier ×ˢ (univ : Set ℝ)) := by
  let C := denseSaddleSourceCharts a m δ H H' U R j
  have hAvoid (b : ℝ) (hb : denseCoreSource a b) (hBound : |b| ≤ a N)
      (r : ℝ) (hr : r ∈ C.carrier) : C.position r ≠ (b:ℂ) :=
    denseSaddleSourceCharts_ne_source_le ha hm hLeft hRight hUR hR hδ hinside hsep H H' hPos j hr hb hBound
  have hQ (r : ℝ) (hr : r ∈ C.carrier) : denseSaddlePairedPolynomial a N (C.position r) ≠ 0 := by
    apply denseSaddlePairedPolynomial_ne_zero_of_not_roots (fun k _ => (ha.1 _ (by omega)).ne')
    · intro k hk
      exact hAvoid _ (Or.inr ⟨k+1,by omega,Or.inl rfl⟩)
        (by rw [abs_of_pos (ha.1 _ (by omega))]; exact ha.2.1.monotoneOn (show 1 ≤ k+1 by omega) hN (show k+1 ≤ N by omega)) r hr
    · intro k hk
      simpa only [Complex.ofReal_neg] using hAvoid (-a (k+1))
        (Or.inr ⟨k+1,by omega,Or.inr rfl⟩)
        (by rw [abs_neg, abs_of_pos (ha.1 _ (by omega))]; exact ha.2.1.monotoneOn (show 1 ≤ k+1 by omega) hN (show k+1 ≤ N by omega)) r hr
  have h0 (r : ℝ) (hr : r ∈ C.carrier) (_ : origin = true) : C.position r ≠ 0 := by
    simpa only [Complex.ofReal_zero] using hAvoid 0 (Or.inl rfl)
      (by simpa using (ha.1 N hN).le) r hr
  refine C.integrable_right a N origin ht x B ?_ ?_ hQ h0 ?_
  · rcases j with ⟨reflect | c,k⟩
    · exact continuousOn_denseSaddleLoopCharts reflect (H' := H') hH k
    · exact continuousOn_denseSaddleLoopCharts false (H' := fun _ => -1) (U := c-δ) (R := c+δ)
        (continuous_denseCoreHeight c δ).continuousOn k
  · rcases j with ⟨reflect | c,k⟩
    · exact integrableOn_denseSaddleLoopCharts_tangent reflect (H := H) hUR.le hiH k
    · exact integrableOn_denseSaddleLoopCharts_tangent false (H := denseCoreHeight c δ)
        (U := c-δ) (R := c+δ) (by linarith) intervalIntegrable_const k
  · intro r hr
    rcases j with ⟨reflect | c,k⟩
    · exact (denseSaddleLoopCharts_re_le reflect H H' ((ha.1 m hm).trans hLeft).le hUR.le k hr).trans_lt hB
    · exact (denseSaddleLoopCharts_core_re_le c hδ.le k hr).trans_lt
        ((hinside c c.property).trans (hUR.trans hB))

/-- The full finite right-line Fubini/native identity. Every actual
chart's joint integrability is proved, rather than assumed, from the
source roots and saddle/core geometry. -/
theorem finiteGaussianHeatDualKernel_diagonal_chart_sum
    {n : ℕ} {a : ℕ → ℝ} (ha : PositiveRootSequence a) (origin : Bool)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (e : Fin n ≃ denseSaddleNativePoleIndex origin N) {U R δ : ℝ}
    (hLeft : a m < U) (hRight : U < a (m+1)) (hUR : U < R) (hR : a N < R) (hδ : 0 < δ)
    (hinside : ∀ c ∈ denseCoreCenters a m, |c|+δ < U)
    (hsep : ∀ c ∈ denseCoreCenters a m, ∀ d ∈ denseCoreCenters a m, c ≠ d → 2*δ < |c-d|)
    (t : ℝ≥0) (ht : t ≠ 0) (x B : ℝ) (hB : R < B)
    {H H' : ℝ → ℝ} (hH : ContinuousOn H (Icc U R))
    (hPos : ∀ u ∈ Ico U R, 0 < H u) (hZero : H R = 0)
    (hdH : ∀ u ∈ Ioo U R, HasDerivAt H (H' u) u)
    (hiH : IntervalIntegrable H' volume U R) :
    finiteGaussianHeatDualKernel (fun i => denseSaddleNativePoleNode a origin N (e i)) t x t x =
      ((2*(Real.pi:ℂ)*Complex.I)^2*(t:ℂ))⁻¹ *
        ∑ j : DenseSaddleSourceChartIndex a m,
          (denseSaddleSourceCharts a m δ H H' U R j).verticalIntegral a N origin (t:ℝ) x B := by
  have htR : 0 < (t:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr ht)
  exact finiteGaussianHeatDualKernel_diagonal_chart_sum_of_integrable ha origin hm hN e
    hLeft hRight hUR hR hδ hinside hsep t ht x B hB hH hPos hZero hdH hiH
    (denseSaddleSourceCharts_integrable_right ha hm hN hLeft hRight hUR hR hδ hinside hsep
      hH hPos hiH origin htR x B hB)



theorem ExtendedInitial.diagonal_eq_denseSaddleSource_chart_sum
    {b : ℝ} (v : ExtendedInitial b) (ζ : Configuration) (hNat : NaturalData ζ v)
    {n : ℕ} {a : ℕ → ℝ} (ha : PositiveRootSequence a) (origin : Bool)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (hmass : ζ.mass = denseRootsWithOrigin a origin N)
    (e : Fin n ≃ denseSaddleNativePoleIndex origin N) {U R δ : ℝ}
    (hLeft : a m < U) (hRight : U < a (m+1)) (hUR : U < R) (hR : a N < R) (hδ : 0 < δ)
    (hinside : ∀ c ∈ denseCoreCenters a m, |c|+δ < U)
    (hsep : ∀ c ∈ denseCoreCenters a m, ∀ d ∈ denseCoreCenters a m, c ≠ d → 2*δ < |c-d|)
    {t : ℝ} (ht : 0 < t) (x B : ℝ) (hB : R < B)
    {H H' : ℝ → ℝ} (hH : ContinuousOn H (Icc U R))
    (hPos : ∀ u ∈ Ico U R, 0 < H u) (hZero : H R = 0)
    (hdH : ∀ u ∈ Ioo U R, HasDerivAt H (H' u) u)
    (hiH : IntervalIntegrable H' volume U R) :
    extendedKernel v t x t x = ((2*(Real.pi:ℂ)*Complex.I)^2*(t:ℂ))⁻¹ *
      ∑ j : DenseSaddleSourceChartIndex a m,
        (denseSaddleSourceCharts a m δ H H' U R j).verticalIntegral a N origin t x B := by
  rw [v.diagonal_eq_denseSaddleNativeHeatDualKernel ζ hNat ha origin N hmass e ht x]
  simpa only [Real.coe_toNNReal t ht.le] using
    finiteGaussianHeatDualKernel_diagonal_chart_sum ha origin hm hN e hLeft hRight hUR hR hδ
      hinside hsep t.toNNReal (ne_of_gt (Real.toNNReal_pos.mpr ht)) x B hB hH hPos hZero hdH hiH

end
end InfiniteDyson
