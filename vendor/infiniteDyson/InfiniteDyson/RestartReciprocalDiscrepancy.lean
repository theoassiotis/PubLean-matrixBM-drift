module

public import InfiniteDyson.RestartReciprocalTailMoments
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Reciprocal discrepancy estimates for Assiotis–Li v1 Lemma 6.13.
The finite Abel identity (6.13), density-measure adapters, and original
configuration principal-value conclusions are all proved on actual measures. -/

@[expose] public section
open Filter Set MeasureTheory
open scoped Topology BigOperators

namespace InfiniteDyson
noncomputable section

/-- The finite Stieltjes integration-by-parts expression in (6.13). -/
def reciprocalAbelExpression (H : ℝ → ℝ) (L K : ℝ) : ℝ :=
  H K / K - H L / L + ∫ r in L..K, H r / r^2

/-- The exact limiting discrepancy represented by the Abel expression. -/
def reciprocalAbelLimit (H : ℝ → ℝ) (L : ℝ) : ℝ :=
  -H L / L + ∫ r in Ioi L, H r / r^2

/-- A sublinear cumulative discrepancy gives an integrable reciprocal tail. -/
theorem integrable_reciprocal_discrepancy
    {H : ℝ → ℝ} (hm : Measurable H) {δ A L : ℝ}
    (hδ : δ < 1) (_hA : 0 ≤ A) (hL : 0 < L)
    (hH : ∀ r ≥ L, |H r| ≤ A*r^δ) :
    IntegrableOn (fun r => H r / r^2) (Ioi L) := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by linarith : δ-2 < -1) hL).const_mul A
  apply hi.mono'
  · exact (hm.div (measurable_id.pow_const 2)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 := hL.trans hr
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hr0]
    calc
      |H r| / r^2 ≤ A*r^δ / r^2 := div_le_div_of_nonneg_right (hH r hr.le) (sq_nonneg r)
      _ = A*r^(δ-2) := by rw [Real.rpow_sub hr0, Real.rpow_two]; ring

/-- The upper endpoint term in (6.13) tends to zero. -/
theorem tendsto_reciprocal_discrepancy_endpoint
    {H : ℝ → ℝ} {δ A L : ℝ} (hδ : δ < 1) (_hA : 0 ≤ A)
    (hH : ∀ r ≥ L, |H r| ≤ A*r^δ) :
    Tendsto (fun K : ℝ => H K / K) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun K : ℝ => A*K^(δ-1))
  · filter_upwards [eventually_gt_atTop (max L 0)] with K hK
    have hK0 : 0 < K := lt_of_le_of_lt (le_max_right L 0) hK
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hK0]
    calc
      |H K| / K ≤ A*K^δ / K := div_le_div_of_nonneg_right
        (hH K (le_of_lt (lt_of_le_of_lt (le_max_left L 0) hK))) hK0.le
      _ = A*K^(δ-1) := by rw [Real.rpow_sub hK0, Real.rpow_one]; ring
  · have he : δ-1 = -(1-δ) := by ring
    rw [he]
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hδ)).const_mul A

/-- The Abel expressions have a genuine limit, with no absolute convergence
assumption on the original reciprocal statistic. -/
theorem tendsto_reciprocalAbelExpression
    {H : ℝ → ℝ} (hm : Measurable H) {δ A L : ℝ}
    (hδ : δ < 1) (hA : 0 ≤ A) (hL : 0 < L)
    (hH : ∀ r ≥ L, |H r| ≤ A*r^δ) :
    Tendsto (reciprocalAbelExpression H L) atTop (𝓝 (reciprocalAbelLimit H L)) := by
  have hi := integrable_reciprocal_discrepancy hm hδ hA hL hH
  have hleft := (tendsto_reciprocal_discrepancy_endpoint hδ hA hH).sub_const (H L/L)
  have hright := intervalIntegral_tendsto_integral_Ioi L hi tendsto_id
  change Tendsto (fun K : ℝ => H K/K-H L/L+∫ r in L..K, H r/r^2) atTop _
  simpa only [reciprocalAbelLimit, zero_sub, neg_div, id_eq] using hleft.add hright

/-- The analytic tail bound, with the exact constant of (6.11) when A=2C₀. -/
theorem abs_reciprocalAbelLimit_le
    {H : ℝ → ℝ} (hm : Measurable H) {δ A L : ℝ}
    (hδ : δ < 1) (hA : 0 ≤ A) (hL : 0 < L)
    (hH : ∀ r ≥ L, |H r| ≤ A*r^δ) :
    |reciprocalAbelLimit H L| ≤ A*(2-δ)/(1-δ)*L^(δ-1) := by
  have hi := integrable_reciprocal_discrepancy hm hδ hA hL hH
  have hp := (integrableOn_Ioi_rpow_of_lt (by linarith : δ-2 < -1) hL).const_mul A
  have hpoint : ∀ r ∈ Ioi L, ‖H r/r^2‖ ≤ A*r^(δ-2) := by
    intro r hr
    have hr0 := hL.trans hr
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hr0]
    calc
      |H r|/r^2 ≤ A*r^δ/r^2 := div_le_div_of_nonneg_right (hH r hr.le) (sq_nonneg r)
      _ = A*r^(δ-2) := by rw [Real.rpow_sub hr0, Real.rpow_two]; ring
  have hint : |∫ r in Ioi L, H r/r^2| ≤ A/(1-δ)*L^(δ-1) := by
    calc
      _ ≤ ∫ r in Ioi L, ‖H r/r^2‖ := by exact norm_integral_le_integral_norm (fun r : ℝ => H r/r^2)
      _ ≤ ∫ r in Ioi L, A*r^(δ-2) := integral_mono_ae hi.norm hp
        ((ae_restrict_mem measurableSet_Ioi).mono (fun r hr => hpoint r hr))
      _ = _ := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : δ-2 < -1) hL]
        have he : δ-2+1 = δ-1 := by ring
        rw [he]
        field_simp [show 1-δ ≠ 0 by linarith, show δ-1 ≠ 0 by linarith]
        ring
  have hedge : |H L|/L ≤ A*L^(δ-1) := by
    calc
      _ ≤ A*L^δ/L := div_le_div_of_nonneg_right (hH L le_rfl) hL.le
      _ = _ := by rw [Real.rpow_sub hL, Real.rpow_one]; ring
  calc
    _ ≤ |H L|/L + |∫ r in Ioi L, H r/r^2| := by
      unfold reciprocalAbelLimit
      simpa only [abs_div, abs_neg, abs_of_pos hL] using abs_add_le (-H L/L) (∫ r in Ioi L, H r/r^2)
    _ ≤ A*L^(δ-1) + A/(1-δ)*L^(δ-1) := add_le_add hedge hint
    _ = _ := by field_simp [show 1-δ ≠ 0 by linarith]; ring


/-- The analytic conclusion of Lemma 6.13 once its exact finite Stieltjes
identity (6.13) has been established for the two reciprocal statistics. -/
theorem reciprocal_limit_of_abel_identity
    {H : ℝ → ℝ} (hm : Measurable H) {δ A L : ℝ}
    (hδ : δ < 1) (hA : 0 ≤ A) (hL : 0 < L)
    (hH : ∀ r ≥ L, |H r| ≤ A*r^δ)
    {pK qK : ℝ → ℝ} {q : ℝ} (hq : Tendsto qK atTop (𝓝 q))
    (hAbel : ∀ K ≥ L, pK K-qK K = reciprocalAbelExpression H L K) :
    ∃ p : ℝ, Tendsto pK atTop (𝓝 p) ∧
      |p-q| ≤ A*(2-δ)/(1-δ)*L^(δ-1) := by
  refine ⟨q+reciprocalAbelLimit H L, ?_, ?_⟩
  · apply (hq.add (tendsto_reciprocalAbelExpression hm hδ hA hL hH)).congr'
    filter_upwards [eventually_ge_atTop L] with K hK
    have hh := hAbel K hK
    linarith
  · rw [add_sub_cancel_left]
    exact abs_reciprocalAbelLimit_le hm hδ hA hL hH

/-- The exact source coefficient 2C₀(2−δ)/(1−δ) in (6.11), and the
additional deterministic density-tail term in (6.12). -/
theorem reciprocal_limit_bound_of_abel_identity
    {H : ℝ → ℝ} (hm : Measurable H) {δ C₀ L C₂ ν : ℝ}
    (hδ : δ < 1) (hC₀ : 0 ≤ C₀) (hL : 0 < L)
    (hH : ∀ r ≥ L, |H r| ≤ 2*C₀*r^δ)
    {pK qK : ℝ → ℝ} {q : ℝ} (hq : Tendsto qK atTop (𝓝 q))
    (hAbel : ∀ K ≥ L, pK K-qK K = reciprocalAbelExpression H L K)
    (hqbound : |q| ≤ C₂*L^(-ν)) :
    ∃ p : ℝ, Tendsto pK atTop (𝓝 p) ∧
      |p-q| ≤ (2*C₀*(2-δ)/(1-δ))*L^(δ-1) ∧
      |p| ≤ C₂*L^(-ν)+(2*C₀*(2-δ)/(1-δ))*L^(δ-1) := by
  obtain ⟨p,hp,hpq⟩ := reciprocal_limit_of_abel_identity hm hδ (by positivity : 0 ≤ 2*C₀)
    hL hH hq hAbel
  refine ⟨p,hp,hpq,?_⟩
  calc
    |p| = |q+(p-q)| := by congr 1; ring
    _ ≤ |q|+|p-q| := abs_add_le _ _
    _ ≤ _ := add_le_add hqbound hpq

/-- Positive-endpoint inverse-square integration, with half-open conventions. -/
theorem integral_inv_sq_Ioc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ r in Ioc a b, (r^2)⁻¹) = a⁻¹-b⁻¹ := by
  have hz := integral_zpow (a := a) (b := b) (n := (-2 : ℤ))
    (Or.inr ⟨by norm_num, by rw [uIcc_of_le hab]; simp only [mem_Icc, not_and]; intro h; linarith⟩)
  rw [intervalIntegral.integral_of_le hab] at hz
  norm_num [zpow_neg] at hz
  linarith

/-- The bounded Fubini kernel for the actual count-measure Abel identity. -/
def reciprocalCountKernel (u r : ℝ) : ℝ := if u ≤ r then (r^2)⁻¹ else 0

/-- Bounded Fubini on actual locally finite measures converts the cumulative
count integral to the reciprocal kernel before any signed subtraction. -/
theorem integral_cumulative_reciprocal_kernel (μ : Measure ℝ) [IsLocallyFiniteMeasure μ]
    {L K : ℝ} (hL : 0 < L) (_hLK : L ≤ K) :
    (∫ r in Ioc L K, (μ (Ioc 0 r)).toReal / r^2) =
      ∫ u in Ioc 0 K, (∫ r in Ioc L K, reciprocalCountKernel u r) ∂μ := by
  have : IsFiniteMeasure (μ.restrict (Ioc 0 K)) := isFiniteMeasure_restrict.mpr (ne_of_lt measure_Ioc_lt_top)
  have hm : Measurable (Function.uncurry reciprocalCountKernel) := by
    unfold reciprocalCountKernel Function.uncurry
    exact Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      ((measurable_snd.pow_const 2).inv) measurable_const
  have hi : Integrable (Function.uncurry reciprocalCountKernel)
      ((μ.restrict (Ioc 0 K)).prod (volume.restrict (Ioc L K))) := by
    apply (integrable_const ((L^2)⁻¹) : Integrable
      (fun _ : ℝ × ℝ => (L^2)⁻¹) ((μ.restrict (Ioc 0 K)).prod (volume.restrict (Ioc L K)))).mono'
    · exact hm.aestronglyMeasurable
    · apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hm.norm measurable_const)).mpr
      exact Filter.Eventually.of_forall (fun u =>
        (ae_restrict_mem measurableSet_Ioc).mono (fun r hr => by
          dsimp only [Function.uncurry, reciprocalCountKernel]
          split_ifs
          · rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg r))]
            exact (inv_le_inv₀ (sq_pos_of_pos (hL.trans hr.1)) (sq_pos_of_pos hL)).mpr
              (by nlinarith [hr.1])
          · simp only [norm_zero]; positivity))
  have hinner (r : ℝ) (hr : r ∈ Ioc L K) :
      (∫ u in Ioc 0 K, reciprocalCountKernel u r ∂μ) = (μ (Ioc 0 r)).toReal/r^2 := by
    change (∫ u in Ioc 0 K, (Iic r).indicator (fun _ => (r^2)⁻¹) u ∂μ) = _
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have he : Iic r ∩ Ioc (0 : ℝ) K = Ioc 0 r := by
      ext u
      simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨hu,hu0,huK⟩
        exact ⟨hu0,hu⟩
      · rintro ⟨hu0,hu⟩
        exact ⟨hu,hu0,hu.trans hr.2⟩
    rw [he]
    simp only [integral_const, Measure.restrict_apply_univ, smul_eq_mul, Measure.real, div_eq_mul_inv]
  calc
    _ = ∫ r in Ioc L K, ∫ u in Ioc 0 K, reciprocalCountKernel u r ∂μ := by
      apply integral_congr_ae
      exact (ae_restrict_mem measurableSet_Ioc).mono (fun r hr => (hinner r hr).symm)
    _ = _ := (integral_integral_swap hi).symm

/-- Evaluate the bounded Fubini kernel with its exact endpoint convention. -/
theorem integral_reciprocalCountKernel {L K u : ℝ} (hL : 0 < L) (hLK : L ≤ K)
    (huK : u ≤ K) :
    (∫ r in Ioc L K, reciprocalCountKernel u r) =
      if u ≤ L then L⁻¹-K⁻¹ else u⁻¹-K⁻¹ := by
  by_cases hu : u ≤ L
  · rw [ite_eq_left hu]
    calc
      _ = ∫ r in Ioc L K, (r^2)⁻¹ := by
        apply integral_congr_ae
        exact (ae_restrict_mem measurableSet_Ioc).mono (fun r hr => by
          simp only [reciprocalCountKernel, ite_eq_left (hu.trans hr.1.le)])
      _ = _ := integral_inv_sq_Ioc hL hLK
  · rw [ite_eq_right hu]
    change (∫ r in Ioc L K, (Ici u).indicator (fun r => (r^2)⁻¹) r) = _
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
    have he : Ici u ∩ Ioc L K = Icc u K := by
      ext r
      simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
      constructor
      · rintro ⟨hur,hrL,hrK⟩; exact ⟨hur,hrK⟩
      · rintro ⟨hur,hrK⟩; exact ⟨hur, lt_of_lt_of_le (lt_of_not_ge hu) hur, hrK⟩
    rw [he, integral_Icc_eq_integral_Ioc, integral_inv_sq_Ioc (hL.trans (lt_of_not_ge hu)) huK]

/-- The actual unsigned locally finite measure identity underlying (6.13).
There is no signed-measure finiteness assumption or integration-by-parts
premise in this declaration. -/
theorem reciprocal_measure_abel_identity (μ : Measure ℝ) [IsLocallyFiniteMeasure μ]
    {L K : ℝ} (hL : 0 < L) (hLK : L ≤ K) :
    (∫ u in Ioc L K, u⁻¹ ∂μ) = (μ (Ioc 0 K)).toReal/K - (μ (Ioc 0 L)).toReal/L +
      ∫ r in L..K, (μ (Ioc 0 r)).toReal/r^2 := by
  let g : ℝ → ℝ := fun u => ∫ r in Ioc L K, reciprocalCountKernel u r
  have hK : 0 < K := hL.trans_le hLK
  have hInv : IntegrableOn (fun u : ℝ => u⁻¹) (Ioc L K) μ := by
    have hi : IntegrableOn (fun u : ℝ => u⁻¹) (Icc L K) μ :=
      ContinuousOn.integrableOn_compact isCompact_Icc
        (continuousOn_id.inv₀ (fun u hu => ne_of_gt (hL.trans_le hu.1)))
    exact hi.mono_set Ioc_subset_Icc_self
  have hg1 : IntegrableOn g (Ioc 0 L) μ := by
    apply (integrableOn_const (C := L⁻¹-K⁻¹) (ne_of_lt measure_Ioc_lt_top)).congr_fun _ measurableSet_Ioc
    intro u hu
    exact (by simp only [g, integral_reciprocalCountKernel hL hLK (hu.2.trans hLK), ite_eq_left hu.2])
  have hg2 : IntegrableOn g (Ioc L K) μ := by
    apply (hInv.sub (integrableOn_const (C := K⁻¹) (ne_of_lt measure_Ioc_lt_top))).congr_fun _ measurableSet_Ioc
    intro u hu
    exact (by simp only [Pi.sub_apply, g, integral_reciprocalCountKernel hL hLK hu.2, ite_eq_right (not_le.mpr hu.1)])
  have hhead : (∫ u in Ioc 0 L, g u ∂μ) = (μ (Ioc 0 L)).toReal*(L⁻¹-K⁻¹) := by
    calc
      _ = ∫ _u in Ioc 0 L, L⁻¹-K⁻¹ ∂μ := by
        apply integral_congr_ae
        exact (ae_restrict_mem measurableSet_Ioc).mono (fun u hu => by
          simp only [g, integral_reciprocalCountKernel hL hLK (hu.2.trans hLK), ite_eq_left hu.2])
      _ = _ := by simp only [integral_const, Measure.restrict_apply_univ, smul_eq_mul, Measure.real]
  have htail : (∫ u in Ioc L K, g u ∂μ) =
      (∫ u in Ioc L K, u⁻¹ ∂μ) - (μ (Ioc L K)).toReal*K⁻¹ := by
    calc
      _ = ∫ u in Ioc L K, u⁻¹-K⁻¹ ∂μ := by
        apply integral_congr_ae
        exact (ae_restrict_mem measurableSet_Ioc).mono (fun u hu => by
          simp only [g, integral_reciprocalCountKernel hL hLK hu.2, ite_eq_right (not_le.mpr hu.1)])
      _ = _ := by
        rw [integral_sub hInv (integrableOn_const (C := K⁻¹) (ne_of_lt measure_Ioc_lt_top))]
        simp only [integral_const, Measure.restrict_apply_univ, smul_eq_mul, Measure.real]
  have hu : Ioc (0 : ℝ) L ∪ Ioc L K = Ioc 0 K := by
    ext u
    simp only [mem_union, mem_Ioc]
    constructor
    · rintro (⟨h0,hL'⟩ | ⟨hL',hK'⟩)
      · exact ⟨h0,hL'.trans hLK⟩
      · exact ⟨hL.trans hL',hK'⟩
    · rintro ⟨h0,hK'⟩
      by_cases huL : u ≤ L
      · exact Or.inl ⟨h0,huL⟩
      · exact Or.inr ⟨lt_of_not_ge huL,hK'⟩
  have hd : Disjoint (Ioc (0 : ℝ) L) (Ioc L K) := by
    apply disjoint_left.mpr
    intro u hu hv
    exact not_lt.mpr hu.2 hv.1
  have hmass : (μ (Ioc 0 K)).toReal = (μ (Ioc 0 L)).toReal+(μ (Ioc L K)).toReal := by
    rw [← hu, measure_union hd measurableSet_Ioc,
      ENNReal.toReal_add (ne_of_lt measure_Ioc_lt_top) (ne_of_lt measure_Ioc_lt_top)]
  rw [intervalIntegral.integral_of_le hLK, integral_cumulative_reciprocal_kernel μ hL hLK]
  change _ = _ + ∫ u in Ioc 0 K, g u ∂μ
  rw [hmass, ← hu, setIntegral_union hd measurableSet_Ioc hg1 hg2, hhead, htail]
  ring

/-- Measurability of the actual one-sided cumulative count of a locally finite
measure, including all real endpoints. -/
theorem measurable_positive_measure_count (μ : Measure ℝ) :
    Measurable (fun r : ℝ => (μ (Ioc 0 r)).toReal) := by
  have hm : Monotone (fun r : ℝ => μ (Ioc 0 r)) := by
    intro r s hrs
    exact measure_mono (Ioc_subset_Ioc le_rfl hrs)
  exact hm.measurable.ennreal_toReal

/-- Local integrability of each cumulative-count Abel integrand. -/
theorem integrable_cumulative_count_inv_sq (μ : Measure ℝ) [IsLocallyFiniteMeasure μ]
    {L K : ℝ} (hL : 0 < L) :
    IntegrableOn (fun r => (μ (Ioc 0 r)).toReal/r^2) (Ioc L K) := by
  have hi : IntegrableOn (fun r : ℝ => (r^2)⁻¹) (Ioc L K) := by
    apply IntegrableOn.mono_set (t := Icc L K) _ Ioc_subset_Icc_self
    exact ContinuousOn.integrableOn_compact isCompact_Icc
      ((continuousOn_id.pow 2).inv₀ (fun r hr => ne_of_gt (sq_pos_of_pos (hL.trans_le hr.1))))
  have hh := hi.bdd_mul (measurable_positive_measure_count μ).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono (fun r hr => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono (ne_of_lt measure_Ioc_lt_top)
        (measure_mono (Ioc_subset_Ioc le_rfl hr.2))))
  simpa only [IntegrableOn, div_eq_mul_inv] using hh

/-- A signed discrepancy is represented as a difference of actual locally
finite positive measures, avoiding an artificial finite-total-variation
assumption on the whole real line. -/
def positiveMeasureDiscrepancy (μ ν : Measure ℝ) (r : ℝ) : ℝ :=
  (μ (Ioc 0 r)).toReal-(ν (Ioc 0 r)).toReal

def positiveReciprocalDifference (μ ν : Measure ℝ) (L K : ℝ) : ℝ :=
  (∫ u in Ioc L K, u⁻¹ ∂μ)-(∫ u in Ioc L K, u⁻¹ ∂ν)

/-- The exact finite signed Abel identity (6.13), proved by subtracting the
checked actual positive-measure formulas. -/
theorem positiveReciprocalDifference_eq_abel (μ ν : Measure ℝ)
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    {L K : ℝ} (hL : 0 < L) (hLK : L ≤ K) :
    positiveReciprocalDifference μ ν L K =
      reciprocalAbelExpression (positiveMeasureDiscrepancy μ ν) L K := by
  have hiμ : IntervalIntegrable (fun r => (μ (Ioc 0 r)).toReal/r^2) volume L K :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hLK).mpr (integrable_cumulative_count_inv_sq μ hL)
  have hiν : IntervalIntegrable (fun r => (ν (Ioc 0 r)).toReal/r^2) volume L K :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hLK).mpr (integrable_cumulative_count_inv_sq ν hL)
  unfold positiveReciprocalDifference reciprocalAbelExpression positiveMeasureDiscrepancy
  rw [reciprocal_measure_abel_identity μ hL hLK, reciprocal_measure_abel_identity ν hL hLK]
  have hf : (fun r : ℝ => ((μ (Ioc 0 r)).toReal-(ν (Ioc 0 r)).toReal)/r^2) =
      (fun r => (μ (Ioc 0 r)).toReal/r^2-(ν (Ioc 0 r)).toReal/r^2) := by funext r; ring
  rw [hf, intervalIntegral.integral_sub hiμ hiν]
  ring

/-- Genuine reciprocal-difference convergence and its power error bound for
locally finite measures. The finite Abel identity is proved internally. -/
theorem positiveReciprocalDifference_limit (μ ν : Measure ℝ)
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    {δ A L : ℝ} (hδ : δ < 1) (hA : 0 ≤ A) (hL : 0 < L)
    (hH : ∀ r ≥ L, |positiveMeasureDiscrepancy μ ν r| ≤ A*r^δ) :
    ∃ p : ℝ, Tendsto (positiveReciprocalDifference μ ν L) atTop (𝓝 p) ∧
      |p| ≤ A*(2-δ)/(1-δ)*L^(δ-1) := by
  have hm := (measurable_positive_measure_count μ).sub (measurable_positive_measure_count ν)
  refine ⟨reciprocalAbelLimit (positiveMeasureDiscrepancy μ ν) L, ?_,
    abs_reciprocalAbelLimit_le hm hδ hA hL hH⟩
  apply (tendsto_reciprocalAbelExpression hm hδ hA hL hH).congr'
  filter_upwards [eventually_ge_atTop L] with K hK
  exact (positiveReciprocalDifference_eq_abel μ ν hL hK).symm

/-- The reflected actual measure used to put both one-sided counts on (0,∞). -/
def restartMirrorMeasure (μ : Measure ℝ) : Measure ℝ := μ.map (fun x : ℝ => -x)

instance restartMirrorMeasure_locallyFinite (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] :
    IsLocallyFiniteMeasure (restartMirrorMeasure μ) := by
  have he : restartMirrorMeasure μ = μ.comap (fun x : ℝ => -x) :=
    (MeasurableEquiv.neg ℝ).map_symm
  rw [he]
  have : IsFiniteMeasureOnCompacts (μ.comap (fun x : ℝ => -x)) :=
    IsFiniteMeasureOnCompacts.comap' μ continuous_neg (MeasurableEquiv.neg ℝ).measurableEmbedding
  infer_instance

/-- Positive reflected counts are exactly the original negative-side counts
with the paper's half-open convention. -/
theorem restartMirrorMeasure_Ioc (μ : Measure ℝ) (r : ℝ) :
    restartMirrorMeasure μ (Ioc 0 r) = μ (Ico (-r) 0) := by
  change (μ.map (MeasurableEquiv.neg ℝ)) (Ioc 0 r) = _
  rw [MeasurableEquiv.map_apply]
  congr 1
  ext u
  simp only [mem_preimage, MeasurableEquiv.neg_apply, mem_Ioc, mem_Ico]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

/-- Exact reciprocal transformation on the negative half-line. -/
theorem integral_restartMirrorMeasure_inv (μ : Measure ℝ) (L K : ℝ) :
    (∫ u in Ioc L K, u⁻¹ ∂restartMirrorMeasure μ) =
      -(∫ u in Ico (-K) (-L), u⁻¹ ∂μ) := by
  rw [← integral_indicator measurableSet_Ioc]
  change (∫ u, (Ioc L K).indicator (fun u : ℝ => u⁻¹) u ∂μ.map (MeasurableEquiv.neg ℝ)) = _
  rw [integral_map_equiv]
  rw [← integral_indicator measurableSet_Ico, ← integral_neg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun u => by
    have he : -u ∈ Ioc L K ↔ u ∈ Ico (-K) (-L) := by
      simp only [mem_Ioc, mem_Ico]
      constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
    by_cases hu : u ∈ Ico (-K) (-L)
    · simp only [MeasurableEquiv.neg_apply, indicator_of_mem hu, indicator_of_mem (he.mpr hu), inv_neg]
    · simp only [MeasurableEquiv.neg_apply, indicator_of_notMem hu, indicator_of_notMem (he.not.mpr hu), neg_zero])

/-- The paper's finite symmetric reciprocal cutoff, for an actual measure. -/
def symmetricReciprocalCutoff (μ : Measure ℝ) (L K : ℝ) : ℝ :=
  ∫ u in {u : ℝ | L < |u| ∧ |u| ≤ K}, u⁻¹ ∂μ

/-- The symmetric cutoff is the difference of the two positive radial
reciprocal integrals; endpoints agree exactly with Definition 6.10. -/
theorem symmetricReciprocalCutoff_eq_positive_sub_mirror
    (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] {L K : ℝ}
    (hL : 0 < L) (_hLK : L ≤ K) :
    symmetricReciprocalCutoff μ L K =
      (∫ u in Ioc L K, u⁻¹ ∂μ)-(∫ u in Ioc L K, u⁻¹ ∂restartMirrorMeasure μ) := by
  have hp : IntegrableOn (fun u : ℝ => u⁻¹) (Ioc L K) μ := by
    apply IntegrableOn.mono_set (t := Icc L K) _ Ioc_subset_Icc_self
    exact ContinuousOn.integrableOn_compact isCompact_Icc
      (continuousOn_id.inv₀ (fun u hu => ne_of_gt (hL.trans_le hu.1)))
  have hn : IntegrableOn (fun u : ℝ => u⁻¹) (Ico (-K) (-L)) μ := by
    apply IntegrableOn.mono_set (t := Icc (-K) (-L)) _ Ico_subset_Icc_self
    exact ContinuousOn.integrableOn_compact isCompact_Icc
      (continuousOn_id.inv₀ (fun u hu => ne_of_lt (hu.2.trans_lt (neg_lt_zero.mpr hL))))
  have hs : {u : ℝ | L < |u| ∧ |u| ≤ K} = Ioc L K ∪ Ico (-K) (-L) := by
    ext u
    simp only [mem_ofPred_eq, mem_union, mem_Ioc, mem_Ico]
    by_cases hu : 0 ≤ u
    · rw [abs_of_nonneg hu]
      constructor
      · exact Or.inl
      · rintro (h | h)
        · exact h
        · linarith [h.2]
    · rw [abs_of_neg (lt_of_not_ge hu)]
      constructor
      · rintro ⟨h1,h2⟩; right; constructor <;> linarith
      · rintro (h | h)
        · linarith [h.1]
        · constructor <;> linarith [h.1,h.2]
  have hd : Disjoint (Ioc L K) (Ico (-K) (-L)) := by
    apply disjoint_left.mpr
    intro u hu hv
    linarith [hu.1,hv.2]
  rw [symmetricReciprocalCutoff, hs, setIntegral_union hd measurableSet_Ico hp hn,
    integral_restartMirrorMeasure_inv, sub_neg_eq_add]

/-- Reciprocal integrability on any interval bounded away from zero. -/
theorem integrableOn_inv_Ioc_of_pos (μ : Measure ℝ) [IsLocallyFiniteMeasure μ]
    {L K : ℝ} (hL : 0 < L) : IntegrableOn (fun u : ℝ => u⁻¹) (Ioc L K) μ := by
  apply IntegrableOn.mono_set (t := Icc L K) _ Ioc_subset_Icc_self
  exact ContinuousOn.integrableOn_compact isCompact_Icc
    (continuousOn_id.inv₀ (fun u hu => ne_of_gt (hL.trans_le hu.1)))

/-- The two discrepancies in the actual one-sided half-open intervals. -/
def twoSidedMeasureDiscrepancy (μ ν : Measure ℝ) (r : ℝ) : ℝ :=
  ((μ (Ioc 0 r)).toReal-(ν (Ioc 0 r)).toReal)-
    ((μ (Ico (-r) 0)).toReal-(ν (Ico (-r) 0)).toReal)

theorem positiveMeasureDiscrepancy_add_mirrors (μ ν : Measure ℝ)
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν] (r : ℝ) :
    positiveMeasureDiscrepancy (μ+restartMirrorMeasure ν) (ν+restartMirrorMeasure μ) r =
      twoSidedMeasureDiscrepancy μ ν r := by
  unfold positiveMeasureDiscrepancy twoSidedMeasureDiscrepancy
  rw [Measure.add_apply, Measure.add_apply,
    ENNReal.toReal_add (ne_of_lt measure_Ioc_lt_top) (ne_of_lt measure_Ioc_lt_top),
    ENNReal.toReal_add (ne_of_lt measure_Ioc_lt_top) (ne_of_lt measure_Ioc_lt_top),
    restartMirrorMeasure_Ioc, restartMirrorMeasure_Ioc]
  ring

/-- The actual symmetric signed reciprocal statistic becomes a difference of
positive radial measures. No infinite signed measure is introduced. -/
theorem positiveReciprocalDifference_add_mirrors (μ ν : Measure ℝ)
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    {L K : ℝ} (hL : 0 < L) (hLK : L ≤ K) :
    positiveReciprocalDifference (μ+restartMirrorMeasure ν) (ν+restartMirrorMeasure μ) L K =
      symmetricReciprocalCutoff μ L K-symmetricReciprocalCutoff ν L K := by
  rw [symmetricReciprocalCutoff_eq_positive_sub_mirror μ hL hLK,
    symmetricReciprocalCutoff_eq_positive_sub_mirror ν hL hLK]
  unfold positiveReciprocalDifference
  rw [Measure.restrict_add, Measure.restrict_add,
    integral_add_measure (integrableOn_inv_Ioc_of_pos μ hL)
      (integrableOn_inv_Ioc_of_pos (restartMirrorMeasure ν) hL),
    integral_add_measure (integrableOn_inv_Ioc_of_pos ν hL)
      (integrableOn_inv_Ioc_of_pos (restartMirrorMeasure μ) hL)]
  ring

/-- Finite sums of locally finite positive measures remain locally finite. -/
theorem restart_add_locallyFinite (μ ν : Measure ℝ)
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν] : IsLocallyFiniteMeasure (μ+ν) := by
  have : IsFiniteMeasureOnCompacts (μ+ν) := ⟨fun K hK => by
    rw [Measure.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top,hK.measure_lt_top⟩⟩
  infer_instance

/-- Lemma 6.13 for actual locally finite measures. Applying ν=density(x)dx gives
precisely the configuration–density statement; the finite Abel identity is
proved internally, and both half-open count conventions are preserved. -/
theorem symmetricReciprocalCutoff_limit_of_count_discrepancy
    (μ ν : Measure ℝ) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    {δ C₀ L : ℝ} (hδ : δ < 1) (hC₀ : 0 ≤ C₀) (hL : 0 < L)
    (hplus : ∀ r ≥ L, |(μ (Ioc 0 r)).toReal-(ν (Ioc 0 r)).toReal| ≤ C₀*r^δ)
    (hminus : ∀ r ≥ L, |(μ (Ico (-r) 0)).toReal-(ν (Ico (-r) 0)).toReal| ≤ C₀*r^δ)
    {q : ℝ} (hq : Tendsto (symmetricReciprocalCutoff ν L) atTop (𝓝 q)) :
    ∃ p : ℝ, Tendsto (symmetricReciprocalCutoff μ L) atTop (𝓝 p) ∧
      |p-q| ≤ (2*C₀*(2-δ)/(1-δ))*L^(δ-1) := by
  let μ' := μ+restartMirrorMeasure ν
  let ν' := ν+restartMirrorMeasure μ
  have : IsLocallyFiniteMeasure μ' := restart_add_locallyFinite μ (restartMirrorMeasure ν)
  have : IsLocallyFiniteMeasure ν' := restart_add_locallyFinite ν (restartMirrorMeasure μ)
  have hH : ∀ r ≥ L, |positiveMeasureDiscrepancy μ' ν' r| ≤ (2*C₀)*r^δ := by
    intro r hr
    rw [positiveMeasureDiscrepancy_add_mirrors]
    calc
      _ ≤ |(μ (Ioc 0 r)).toReal-(ν (Ioc 0 r)).toReal|+
          |(μ (Ico (-r) 0)).toReal-(ν (Ico (-r) 0)).toReal| := abs_sub _ _
      _ ≤ C₀*r^δ+C₀*r^δ := add_le_add (hplus r hr) (hminus r hr)
      _ = _ := by ring
  obtain ⟨d,hd,hbound⟩ := positiveReciprocalDifference_limit μ' ν' hδ (by positivity) hL hH
  refine ⟨q+d, ?_, ?_⟩
  · apply (hq.add hd).congr'
    filter_upwards [eventually_ge_atTop L] with K hK
    rw [positiveReciprocalDifference_add_mirrors μ ν hL hK]
    ring
  · simpa only [add_sub_cancel_left] using hbound

/-- The actual positive measure density(x)dx for a locally integrable density. -/
def restartDensityMeasure (density : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (density x))

theorem restartDensityMeasure_locallyFinite {density : ℝ → ℝ} (hdensity : LocallyIntegrable density volume) :
    IsLocallyFiniteMeasure (restartDensityMeasure density) := by
  have : IsFiniteMeasureOnCompacts (restartDensityMeasure density) := ⟨fun K hK => by
    rw [restartDensityMeasure, withDensity_apply _ hK.measurableSet]
    have hi := hdensity.integrableOn_isCompact hK
    have hh : (∫⁻ x in K, ENNReal.ofReal ‖density x‖) < ⊤ :=
      (hasFiniteIntegral_iff_norm density).mp hi.hasFiniteIntegral
    apply lt_of_le_of_lt _ hh
    exact lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (Real.le_norm_self _))⟩
  infer_instance

/-- Counts of the density measure equal the original Lebesgue density integrals. -/
theorem restartDensityMeasure_mass {density : ℝ → ℝ} (hpos : ∀ x, 0 ≤ density x)
    {A : Set ℝ} (hA : MeasurableSet A) (hi : IntegrableOn density A) :
    (restartDensityMeasure density A).toReal = ∫ x in A, density x := by
  rw [restartDensityMeasure, withDensity_apply _ hA]
  exact (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hpos) hi.aestronglyMeasurable).symm

/-- The symmetric reciprocal integral of density(x)dx is exactly the density statistic
in Lemma 6.13, even when density is only Lebesgue locally integrable. -/
theorem symmetricReciprocalCutoff_density {density : ℝ → ℝ}
    (hdensity : LocallyIntegrable density volume) (hpos : ∀ x, 0 ≤ density x) (L K : ℝ) :
    symmetricReciprocalCutoff (restartDensityMeasure density) L K =
      ∫ x in {x : ℝ | L < |x| ∧ |x| ≤ K}, density x/x := by
  have hA : MeasurableSet {x : ℝ | L < |x| ∧ |x| ≤ K} :=
    (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  rw [symmetricReciprocalCutoff, restartDensityMeasure,
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀
      hdensity.aestronglyMeasurable.aemeasurable.ennreal_ofReal.restrict
      (Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)) _ hA]
  simp only [ENNReal.toReal_ofReal (hpos _), smul_eq_mul, div_eq_mul_inv]




theorem Configuration.reciprocal_tail_limit_of_count_discrepancy
    (ξ : Configuration) {density : ℝ → ℝ}
    (hdensity : LocallyIntegrable density volume) (hpos : ∀ x, 0 ≤ density x)
    {δ C₀ L : ℝ} (hδ : δ < 1) (hC₀ : 0 ≤ C₀) (hL : 0 < L)
    (hplus : ∀ r ≥ L, |(ξ.mass (Ioc 0 r)).toReal-(∫ x in (0 : ℝ)..r, density x)| ≤ C₀*r^δ)
    (hminus : ∀ r ≥ L, |(ξ.mass (Ico (-r) 0)).toReal-(∫ x in (-r)..(0 : ℝ), density x)| ≤ C₀*r^δ)
    {q : ℝ} (hq : Tendsto
      (fun K : ℝ => ∫ x in {x : ℝ | L < |x| ∧ |x| ≤ K}, density x/x) atTop (𝓝 q)) :
    ∃ p : ℝ, Tendsto (symmetricReciprocalCutoff ξ.mass L) atTop (𝓝 p) ∧
      Tendsto (reciprocalPartial ξ L) atTop (𝓝 p) ∧
      |p-q| ≤ (2*C₀*(2-δ)/(1-δ))*L^(δ-1) := by
  have : IsLocallyFiniteMeasure ξ.mass := ξ.locallyFinite
  have : IsLocallyFiniteMeasure (restartDensityMeasure density) := restartDensityMeasure_locallyFinite hdensity
  have hp' : ∀ r ≥ L, |(ξ.mass (Ioc 0 r)).toReal-
      (restartDensityMeasure density (Ioc 0 r)).toReal| ≤ C₀*r^δ := by
    intro r hr
    rw [restartDensityMeasure_mass hpos measurableSet_Ioc
      ((hdensity.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self),
      ← intervalIntegral.integral_of_le (hL.trans_le hr).le]
    exact hplus r hr
  have hm' : ∀ r ≥ L, |(ξ.mass (Ico (-r) 0)).toReal-
      (restartDensityMeasure density (Ico (-r) 0)).toReal| ≤ C₀*r^δ := by
    intro r hr
    rw [restartDensityMeasure_mass hpos measurableSet_Ico
      ((hdensity.integrableOn_isCompact isCompact_Icc).mono_set Ico_subset_Icc_self),
      integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (neg_nonpos.mpr (hL.trans_le hr).le)]
    exact hminus r hr
  have hq' : Tendsto (symmetricReciprocalCutoff (restartDensityMeasure density) L) atTop (𝓝 q) := by
    apply hq.congr'
    exact Filter.Eventually.of_forall (fun K => (symmetricReciprocalCutoff_density hdensity hpos L K).symm)
  obtain ⟨p,hp,hpq⟩ := symmetricReciprocalCutoff_limit_of_count_discrepancy ξ.mass
    (restartDensityMeasure density) hδ hC₀ hL hp' hm' hq'
  refine ⟨p,hp,?_,hpq⟩
  unfold reciprocalPartial
  simpa only [symmetricReciprocalCutoff, Function.comp_def] using
    hp.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)

/-- The final bound (6.12) on the actual principal value, with no Abel or
measure-adapter premise remaining. -/
theorem Configuration.reciprocal_tail_bound_of_count_discrepancy
    (ξ : Configuration) {density : ℝ → ℝ}
    (hdensity : LocallyIntegrable density volume) (hpos : ∀ x, 0 ≤ density x)
    {δ C₀ L C₂ ν : ℝ} (hδ : δ < 1) (hC₀ : 0 ≤ C₀) (hL : 0 < L)
    (hplus : ∀ r ≥ L, |(ξ.mass (Ioc 0 r)).toReal-(∫ x in (0 : ℝ)..r, density x)| ≤ C₀*r^δ)
    (hminus : ∀ r ≥ L, |(ξ.mass (Ico (-r) 0)).toReal-(∫ x in (-r)..(0 : ℝ), density x)| ≤ C₀*r^δ)
    {q : ℝ} (hq : Tendsto
      (fun K : ℝ => ∫ x in {x : ℝ | L < |x| ∧ |x| ≤ K}, density x/x) atTop (𝓝 q))
    (hqbound : |q| ≤ C₂*L^(-ν)) :
    ∃ p : ℝ, Tendsto (reciprocalPartial ξ L) atTop (𝓝 p) ∧
      |p| ≤ C₂*L^(-ν)+(2*C₀*(2-δ)/(1-δ))*L^(δ-1) := by
  obtain ⟨p,_,hp,hpq⟩ := ξ.reciprocal_tail_limit_of_count_discrepancy hdensity hpos hδ hC₀ hL
    hplus hminus hq
  refine ⟨p,hp,?_⟩
  calc
    |p| = |q+(p-q)| := by congr 1; ring
    _ ≤ |q|+|p-q| := abs_add_le _ _
    _ ≤ _ := add_le_add hqbound hpq

/-- Lemma 6.13, (6.11), with the original common lower cutoff, original
parameter ranges, and existence of every density principal value. -/
theorem Configuration.reciprocal_tails_of_count_discrepancies
    (ξ : Configuration) {density : ℝ → ℝ}
    (hdensity : LocallyIntegrable density volume) (hpos : ∀ x, 0 ≤ density x)
    {δ C₀ L₀ : ℝ} (hδ : δ ∈ Ioo 0 1) (hC₀ : 0 < C₀) (hL₀ : 0 < L₀)
    (hplus : ∀ r ≥ L₀, |(ξ.mass (Ioc 0 r)).toReal-(∫ x in (0 : ℝ)..r, density x)| ≤ C₀*r^δ)
    (hminus : ∀ r ≥ L₀, |(ξ.mass (Ico (-r) 0)).toReal-(∫ x in (-r)..(0 : ℝ), density x)| ≤ C₀*r^δ)
    (hbar : ∀ L ≥ L₀, ∃ q : ℝ, Tendsto
      (fun K : ℝ => ∫ x in {x : ℝ | L < |x| ∧ |x| ≤ K}, density x/x) atTop (𝓝 q)) :
    ∀ L ≥ L₀, ∃ p q : ℝ, Tendsto
      (fun K : ℝ => ∫ x in {x : ℝ | L < |x| ∧ |x| ≤ K}, density x/x) atTop (𝓝 q) ∧
      Tendsto (reciprocalPartial ξ L) atTop (𝓝 p) ∧
      |p-q| ≤ (2*C₀*(2-δ)/(1-δ))*L^(δ-1) := by
  intro L hL
  obtain ⟨q,hq⟩ := hbar L hL
  obtain ⟨p,_,hp,hpq⟩ := ξ.reciprocal_tail_limit_of_count_discrepancy hdensity hpos hδ.2
    hC₀.le (hL₀.trans_le hL) (fun r hr => hplus r (hL.trans hr))
    (fun r hr => hminus r (hL.trans hr)) hq
  exact ⟨p,q,hq,hp,hpq⟩

/-- Lemma 6.13, (6.12), in its source ranges and uniformly over all cutoffs
above L₀. The density tail and discrepancy terms retain their exact exponents. -/
theorem Configuration.reciprocal_tail_bounds_of_count_discrepancies
    (ξ : Configuration) {density : ℝ → ℝ}
    (hdensity : LocallyIntegrable density volume) (hpos : ∀ x, 0 ≤ density x)
    {δ C₀ L₀ C₂ ν : ℝ} (hδ : δ ∈ Ioo 0 1) (hC₀ : 0 < C₀) (hL₀ : 0 < L₀)
    (hplus : ∀ r ≥ L₀, |(ξ.mass (Ioc 0 r)).toReal-(∫ x in (0 : ℝ)..r, density x)| ≤ C₀*r^δ)
    (hminus : ∀ r ≥ L₀, |(ξ.mass (Ico (-r) 0)).toReal-(∫ x in (-r)..(0 : ℝ), density x)| ≤ C₀*r^δ)
    (hbar : ∀ L ≥ L₀, ∃ q : ℝ, Tendsto
      (fun K : ℝ => ∫ x in {x : ℝ | L < |x| ∧ |x| ≤ K}, density x/x) atTop (𝓝 q) ∧
      |q| ≤ C₂*L^(-ν)) :
    ∀ L ≥ L₀, ∃ p : ℝ, Tendsto (reciprocalPartial ξ L) atTop (𝓝 p) ∧
      |p| ≤ C₂*L^(-ν)+(2*C₀*(2-δ)/(1-δ))*L^(δ-1) := by
  intro L hL
  obtain ⟨q,hq,hqb⟩ := hbar L hL
  exact ξ.reciprocal_tail_bound_of_count_discrepancy hdensity hpos hδ.2 hC₀.le (hL₀.trans_le hL)
    (fun r hr => hplus r (hL.trans hr)) (fun r hr => hminus r (hL.trans hr)) hq hqb

/-- The signed discrepancy alone converges along all real outer cutoffs,
independently of whether the reference reciprocal statistic has a limit. -/
theorem symmetricReciprocalDifference_limit_of_count_discrepancy
    (μ ν : Measure ℝ) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    {δ C₀ L : ℝ} (hδ : δ < 1) (hC₀ : 0 ≤ C₀) (hL : 0 < L)
    (hplus : ∀ r ≥ L, |(μ (Ioc 0 r)).toReal-(ν (Ioc 0 r)).toReal| ≤ C₀*r^δ)
    (hminus : ∀ r ≥ L, |(μ (Ico (-r) 0)).toReal-(ν (Ico (-r) 0)).toReal| ≤ C₀*r^δ) :
    ∃ d : ℝ, Tendsto (fun K => symmetricReciprocalCutoff μ L K-
      symmetricReciprocalCutoff ν L K) atTop (𝓝 d) ∧
      |d| ≤ (2*C₀*(2-δ)/(1-δ))*L^(δ-1) := by
  let μ' := μ+restartMirrorMeasure ν
  let ν' := ν+restartMirrorMeasure μ
  have : IsLocallyFiniteMeasure μ' := restart_add_locallyFinite μ (restartMirrorMeasure ν)
  have : IsLocallyFiniteMeasure ν' := restart_add_locallyFinite ν (restartMirrorMeasure μ)
  have hH : ∀ r ≥ L, |positiveMeasureDiscrepancy μ' ν' r| ≤ (2*C₀)*r^δ := by
    intro r hr
    rw [positiveMeasureDiscrepancy_add_mirrors]
    calc
      _ ≤ |(μ (Ioc 0 r)).toReal-(ν (Ioc 0 r)).toReal|+
          |(μ (Ico (-r) 0)).toReal-(ν (Ico (-r) 0)).toReal| := abs_sub _ _
      _ ≤ C₀*r^δ+C₀*r^δ := add_le_add (hplus r hr) (hminus r hr)
      _ = _ := by ring
  obtain ⟨d,hd,hbound⟩ := positiveReciprocalDifference_limit μ' ν' hδ (by positivity) hL hH
  refine ⟨d,?_,hbound⟩
  apply hd.congr'
  filter_upwards [eventually_ge_atTop L] with K hK
  exact positiveReciprocalDifference_add_mirrors μ ν hL hK



def densityReciprocalPartial (density : ℝ → ℝ) (L : ℝ) (N : ℕ) : ℝ :=
  ∫ x in {x : ℝ | L < |x| ∧ |x| ≤ (N : ℝ)}, density x/x

/-- Lemma 6.13 requires only integer outer-cutoff convergence of the density
principal value. This version therefore preserves the minimal principal-value
convention stated at the start of Section 6. -/
theorem Configuration.reciprocal_tail_limit_integerOuter_of_count_discrepancy
    (ξ : Configuration) {density : ℝ → ℝ}
    (hdensity : LocallyIntegrable density volume) (hpos : ∀ x, 0 ≤ density x)
    {δ C₀ L : ℝ} (hδ : δ < 1) (hC₀ : 0 ≤ C₀) (hL : 0 < L)
    (hplus : ∀ r ≥ L, |(ξ.mass (Ioc 0 r)).toReal-(∫ x in (0 : ℝ)..r, density x)| ≤ C₀*r^δ)
    (hminus : ∀ r ≥ L, |(ξ.mass (Ico (-r) 0)).toReal-(∫ x in (-r)..(0 : ℝ), density x)| ≤ C₀*r^δ)
    {q : ℝ} (hq : Tendsto (densityReciprocalPartial density L) atTop (𝓝 q)) :
    ∃ p : ℝ, Tendsto (reciprocalPartial ξ L) atTop (𝓝 p) ∧
      |p-q| ≤ (2*C₀*(2-δ)/(1-δ))*L^(δ-1) := by
  have : IsLocallyFiniteMeasure ξ.mass := ξ.locallyFinite
  have : IsLocallyFiniteMeasure (restartDensityMeasure density) := restartDensityMeasure_locallyFinite hdensity
  have hp' : ∀ r ≥ L, |(ξ.mass (Ioc 0 r)).toReal-
      (restartDensityMeasure density (Ioc 0 r)).toReal| ≤ C₀*r^δ := by
    intro r hr
    rw [restartDensityMeasure_mass hpos measurableSet_Ioc
      ((hdensity.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self),
      ← intervalIntegral.integral_of_le (hL.trans_le hr).le]
    exact hplus r hr
  have hm' : ∀ r ≥ L, |(ξ.mass (Ico (-r) 0)).toReal-
      (restartDensityMeasure density (Ico (-r) 0)).toReal| ≤ C₀*r^δ := by
    intro r hr
    rw [restartDensityMeasure_mass hpos measurableSet_Ico
      ((hdensity.integrableOn_isCompact isCompact_Icc).mono_set Ico_subset_Icc_self),
      integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (neg_nonpos.mpr (hL.trans_le hr).le)]
    exact hminus r hr
  obtain ⟨d,hd,hdb⟩ := symmetricReciprocalDifference_limit_of_count_discrepancy ξ.mass
    (restartDensityMeasure density) hδ hC₀ hL hp' hm'
  refine ⟨q+d,?_,?_⟩
  · apply (hq.add (hd.comp (tendsto_natCast_atTop_atTop :
      Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop))).congr'
    exact Filter.Eventually.of_forall (fun N => by
      dsimp only [Function.comp_def]
      rw [symmetricReciprocalCutoff_density hdensity hpos]
      unfold densityReciprocalPartial reciprocalPartial symmetricReciprocalCutoff
      ring)
  · simpa only [add_sub_cancel_left] using hdb

/-- The full source ranges and common lower cutoff, with only the original
integer outer-cutoff reference limits assumed. -/
theorem Configuration.reciprocal_tails_integerOuter_of_count_discrepancies
    (ξ : Configuration) {density : ℝ → ℝ}
    (hdensity : LocallyIntegrable density volume) (hpos : ∀ x, 0 ≤ density x)
    {δ C₀ L₀ : ℝ} (hδ : δ ∈ Ioo 0 1) (hC₀ : 0 < C₀) (hL₀ : 0 < L₀)
    (hplus : ∀ r ≥ L₀, |(ξ.mass (Ioc 0 r)).toReal-(∫ x in (0 : ℝ)..r, density x)| ≤ C₀*r^δ)
    (hminus : ∀ r ≥ L₀, |(ξ.mass (Ico (-r) 0)).toReal-(∫ x in (-r)..(0 : ℝ), density x)| ≤ C₀*r^δ)
    (hbar : ∀ L ≥ L₀, ∃ q : ℝ, Tendsto (densityReciprocalPartial density L) atTop (𝓝 q)) :
    ∀ L ≥ L₀, ∃ p q : ℝ, Tendsto (densityReciprocalPartial density L) atTop (𝓝 q) ∧
      Tendsto (reciprocalPartial ξ L) atTop (𝓝 p) ∧
      |p-q| ≤ (2*C₀*(2-δ)/(1-δ))*L^(δ-1) := by
  intro L hL
  obtain ⟨q,hq⟩ := hbar L hL
  obtain ⟨p,hp,hpq⟩ := ξ.reciprocal_tail_limit_integerOuter_of_count_discrepancy hdensity hpos hδ.2
    hC₀.le (hL₀.trans_le hL) (fun r hr => hplus r (hL.trans hr))
    (fun r hr => hminus r (hL.trans hr)) hq
  exact ⟨p,q,hq,hp,hpq⟩

/-- Source (6.12) with the minimal integer outer-cutoff principal-value
hypothesis for the reference density. -/
theorem Configuration.reciprocal_tail_bound_integerOuter_of_count_discrepancy
    (ξ : Configuration) {density : ℝ → ℝ}
    (hdensity : LocallyIntegrable density volume) (hpos : ∀ x, 0 ≤ density x)
    {δ C₀ L C₂ ν : ℝ} (hδ : δ < 1) (hC₀ : 0 ≤ C₀) (hL : 0 < L)
    (hplus : ∀ r ≥ L, |(ξ.mass (Ioc 0 r)).toReal-(∫ x in (0 : ℝ)..r, density x)| ≤ C₀*r^δ)
    (hminus : ∀ r ≥ L, |(ξ.mass (Ico (-r) 0)).toReal-(∫ x in (-r)..(0 : ℝ), density x)| ≤ C₀*r^δ)
    {q : ℝ} (hq : Tendsto (densityReciprocalPartial density L) atTop (𝓝 q))
    (hqbound : |q| ≤ C₂*L^(-ν)) :
    ∃ p : ℝ, Tendsto (reciprocalPartial ξ L) atTop (𝓝 p) ∧
      |p| ≤ C₂*L^(-ν)+(2*C₀*(2-δ)/(1-δ))*L^(δ-1) := by
  obtain ⟨p,hp,hpq⟩ := ξ.reciprocal_tail_limit_integerOuter_of_count_discrepancy hdensity hpos hδ hC₀ hL
    hplus hminus hq
  refine ⟨p,hp,?_⟩
  calc
    |p| = |q+(p-q)| := by congr 1; ring
    _ ≤ |q|+|p-q| := abs_add_le _ _
    _ ≤ _ := add_le_add hqbound hpq

end
end InfiniteDyson
