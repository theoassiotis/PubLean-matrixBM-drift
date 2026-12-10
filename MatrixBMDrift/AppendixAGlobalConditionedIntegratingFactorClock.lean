module

public import MatrixBMDrift.AppendixAGlobalConditionedIntegratingFactor
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Process.Stopping

/-! A fixed bounded stopping clock and the deterministic integrating
factor for the stopped complex generator equation. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace MatrixBMDrift

/-- Ordinary time primitive of a process with values in a real Banach space. -/
def appendixTimePrimitive {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ≥0 → Ω → E) (t : ℝ≥0) (ω : Ω) : E := ∫ r in (0 : ℝ)..(t : ℝ), A r.toNNReal ω

theorem appendixTimePrimitive_continuous {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ≥0 → Ω → E) (hA : ∀ ω, Continuous fun t => A t ω) (ω : Ω) :
    Continuous (fun t => appendixTimePrimitive A t ω) := by
  let f (r : ℝ) := A r.toNNReal ω
  have hf : Continuous f := (hA ω).comp continuous_real_toNNReal
  exact (intervalIntegral.continuous_primitive (fun s t => hf.intervalIntegrable s t) 0).comp
    (continuous_subtype_val : Continuous ((↑) : ℝ≥0 → ℝ))

theorem appendixTimePrimitive_adapted {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} (A : ℝ≥0 → Ω → E) (hA : IsStronglyProgressive ℱ A) :
    StronglyAdapted ℱ (appendixTimePrimitive A) := by
  intro t
  let c (r : ℝ) : Iic t := ⟨min r.toNNReal t,min_le_right _ _⟩
  have hc : Measurable c := (continuous_real_toNNReal.min continuous_const).measurable.subtype_mk
  have he : (fun ω => ∫ r in Ioc (0 : ℝ) (t : ℝ), A (c r).val ω) = appendixTimePrimitive A t := by
    funext ω
    rw [appendixTimePrimitive, intervalIntegral.integral_of_le t.coe_nonneg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hrt : r.toNNReal ≤ t := (Real.toNNReal_le_iff_le_coe).mpr hr.2
    exact congrArg (fun u => A u ω) (min_eq_left hrt)
  rw [← he]
  letI : MeasurableSpace Ω := ℱ t
  have hm : StronglyMeasurable (fun p : ℝ × Ω => A (c p.1).val p.2) :=
    (hA t).comp_measurable (hc.prodMap measurable_id)
  exact hm.integral_prod_left' (μ := (volume : Measure ℝ).restrict (Ioc 0 (t : ℝ)))

/-- Cutting an integral at a clock is the integral of its density
with the strict time indicator. The clock endpoint has zero Lebesgue mass. -/
theorem appendix_integral_lt_clock {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (s t q : ℝ) (hst : s ≤ t) :
    (∫ r in Ioc s t, if r < q then f r else 0) = ∫ r in min s q..min t q, f r := by
  rw [intervalIntegral.integral_of_le (min_le_min_right _ hst)]
  by_cases hsq : q ≤ s
  · have hzero : ∀ r ∈ Ioc s t, (if r < q then f r else 0) = 0 := by
      intro r hr
      exact ite_eq_right (not_lt.mpr (hsq.trans hr.1.le))
    rw [setIntegral_congr_fun measurableSet_Ioc hzero, min_eq_right hsq, min_eq_right (hsq.trans hst)]
    simp
  · have hsq' : s < q := lt_of_not_ge hsq
    rw [min_eq_left hsq'.le]
    by_cases htq : t < q
    · rw [min_eq_left htq.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun r hr => ite_eq_left (hr.2.trans_lt htq)
    · have hqt : q ≤ t := le_of_not_gt htq
      have heq : (∫ r in Ioc s q, f r) = ∫ r in Ioo s q, f r := integral_Ioc_eq_integral_Ioo
      rw [min_eq_right hqt, heq]
      change (∫ r in Ioc s t, (Iio q).indicator f r) = _
      rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
      have he : Iio q ∩ Ioc s t = Ioo s q := by
        ext r
        simp only [mem_inter_iff,mem_Iio,mem_Ioc,mem_Ioo]
        exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans hqt⟩⟩
      rw [he]

/-- The pathwise product rule for the stopped exponential integrating
factor. The only nonsmooth time is the literal cutoff of the clock. -/
theorem appendix_complex_stopped_factor_pathwise
    (A Z : ℝ≥0 → ℂ) (hA : Continuous A) (hZ : Continuous Z) (q : ℝ≥0)
    (s t : ℝ≥0) (hst : s ≤ t) :
    let H (t : ℝ≥0) := Complex.exp (-(∫ r in (0 : ℝ)..(min t q : ℝ), A r.toNNReal))
    let C (t : ℝ≥0) := ∫ r in (0 : ℝ)..(min t q : ℝ), A r.toNNReal*Z r.toNNReal
    let G (t : ℝ≥0) := if t < q then -(H t * A t) else 0
    (H t-H s = ∫ r in Ioc (s : ℝ) (t : ℝ), G r.toNNReal) ∧
    (H t*C t-H s*C s = -(∫ r in Ioc (s : ℝ) (t : ℝ), G r.toNNReal * (Z (min r.toNNReal q)-C r.toNNReal))) := by
  dsimp only
  let a (r : ℝ) := A r.toNNReal
  let z (r : ℝ) := Z r.toNNReal
  let h (r : ℝ) := Complex.exp (-(∫ u in (0 : ℝ)..r, a u))
  let c (r : ℝ) := ∫ u in (0 : ℝ)..r, a u*z u
  have ha : Continuous a := hA.comp continuous_real_toNNReal
  have hz : Continuous z := hZ.comp continuous_real_toNNReal
  have hhc : Continuous h :=
    Complex.continuous_exp.comp (intervalIntegral.continuous_primitive (fun s t => ha.intervalIntegrable s t) 0).neg
  have hcc : Continuous c := intervalIntegral.continuous_primitive (fun s t => (ha.mul hz).intervalIntegrable s t) 0
  have hd (r : ℝ) : HasDerivAt h (-(h r*a r)) r := by
    have hh : HasDerivAt (fun r => -(∫ u in (0 : ℝ)..r, a u)) (-(a r)) r :=
      (intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 r)
        ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt).neg
    have he := (Complex.hasStrictFDerivAt_exp_real (-(∫ u in (0 : ℝ)..r, a u))).hasFDerivAt
    simpa [h, Function.comp_def, smul_eq_mul, mul_neg] using (he.comp r hh.hasFDerivAt).hasDerivAt
  have hcd (r : ℝ) : HasDerivAt c (a r*z r) r :=
    intervalIntegral.integral_hasDerivAt_right ((ha.mul hz).intervalIntegrable 0 r)
      (ha.mul hz).stronglyMeasurable.stronglyMeasurableAtFilter (ha.mul hz).continuousAt
  have hdc (r : ℝ) : HasDerivAt (fun r => h r*c r) (h r*a r*(z r-c r)) r := by
    convert (hd r).mul (hcd r) using 1 <;> ring
  have hmin : ∀ y : ℝ≥0, ((min y q : ℝ≥0) : ℝ) = min (y : ℝ) (q : ℝ) := by
    intro y
    exact_mod_cast NNReal.coe_min y q
  have hlt (r : ℝ) (hr : r ∈ Ioc (s : ℝ) (t : ℝ)) : r.toNNReal < q ↔ r < (q : ℝ) := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (s.coe_nonneg.trans hr.1.le)]
  have hEval (r : ℝ) (hr : r ∈ Ioc (s : ℝ) (t : ℝ)) (hrq : r < (q : ℝ)) :
      min r.toNNReal q = r.toNNReal := min_eq_left ((hlt r hr).mpr hrq).le
  constructor
  · change h (↑(min t q)) - h (↑(min s q)) = _
    rw [hmin t,hmin s, ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      ((hhc.mul ha).neg.intervalIntegrable _ _), ← appendix_integral_lt_clock _ (s : ℝ) (t : ℝ) (q : ℝ)
        (by exact_mod_cast hst)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    dsimp only
    by_cases hrq : r < (q : ℝ)
    · rw [ite_eq_left hrq, ite_eq_left ((hlt r hr).mpr hrq), ← hmin,
        hEval r hr hrq, Real.coe_toNNReal _ (s.coe_nonneg.trans hr.1.le)]
    · rw [ite_eq_right hrq, ite_eq_right (fun h => hrq ((hlt r hr).mp h))]
  · change h (↑(min t q))*c (↑(min t q)) - h (↑(min s q))*c (↑(min s q)) = _
    rw [hmin t,hmin s, ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hdc r)
      (((hhc.mul ha).mul (hz.sub hcc)).intervalIntegrable _ _), ← appendix_integral_lt_clock _ (s : ℝ) (t : ℝ)
        (q : ℝ) (by exact_mod_cast hst), ← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    dsimp only
    by_cases hrq : r < (q : ℝ)
    · rw [ite_eq_left hrq, ite_eq_left ((hlt r hr).mpr hrq), ← hmin,
        hEval r hr hrq, Real.coe_toNNReal _ (s.coe_nonneg.trans hr.1.le)]
      simp only [neg_mul,neg_neg]
      rfl
    · rw [ite_eq_right hrq, ite_eq_right (fun h => hrq ((hlt r hr).mp h)),zero_mul,neg_zero]

end MatrixBMDrift
