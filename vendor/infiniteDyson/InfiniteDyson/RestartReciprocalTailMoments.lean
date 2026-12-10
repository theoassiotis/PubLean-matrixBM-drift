module

public import InfiniteDyson.RestartSymmetricData
public import InfiniteDyson.DeterminantalTightness
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Actual reciprocal-square tail moments and probabilities for restart,
Assiotis–Li v1 Lemma 6.15, lines 2012–2023. The only density hypothesis is
(6.2); no principal-value or Markov-property conclusion is assumed. -/

@[expose] public section
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal BigOperators

namespace InfiniteDyson
noncomputable section

/-- The actual expected mass of the one-time random configuration. -/
def expectedOneTimeMass (P : ConfigurationLaw) (t : ℝ) : Measure ℝ :=
  P.bind (fun x => (x t).mass)

theorem expectedOneTimeMass_apply (P : ConfigurationLaw) (t : ℝ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    expectedOneTimeMass P t A = ∫⁻ x, (x t).mass A ∂P :=
  Measure.bind_apply hA (measurable_configuration_mass.comp (measurable_pi_apply t)).aemeasurable

/-- The square-tail statistic is Borel measurable on the existing configuration
space; this uses the actual mass-valued Borel map. -/
theorem measurable_squareTail (b : ℝ) : Measurable (fun ξ : Configuration => squareTail ξ b) := by
  have hm : Measurable (squareTailWeight b) :=
    ((measurable_id.pow_const 2).inv.ennreal_ofReal).indicator
      (measurableSet_lt measurable_const continuous_abs.measurable)
  simpa only [squareTail_eq_lintegral_weight, Function.comp_def] using
    (Measure.measurable_lintegral hm).comp measurable_configuration_mass

theorem lintegral_squareTail_eq_expectedOneTimeMass (P : ConfigurationLaw) (t b : ℝ) :
    (∫⁻ x, squareTail (x t) b ∂P) = ∫⁻ y, squareTailWeight b y ∂expectedOneTimeMass P t := by
  have hm : Measurable (squareTailWeight b) :=
    ((measurable_id.pow_const 2).inv.ennreal_ofReal).indicator
      (measurableSet_lt measurable_const continuous_abs.measurable)
  have hmass : AEMeasurable (fun x : ℝ → Configuration => (x t).mass) P :=
    (measurable_configuration_mass.comp (measurable_pi_apply t)).aemeasurable
  rw [expectedOneTimeMass, Measure.lintegral_bind hmass hm.aemeasurable]
  simp_rw [squareTail_eq_lintegral_weight]

/-- A radial first-mass bound controls the actual reciprocal-square integral
of an arbitrary measure. The checked dyadic estimate supplies all tails. -/
theorem lintegral_squareTailWeight_le_of_radial_mass (μ : Measure ℝ) {q C : ℝ}
    (hq : q < 2) (hC : 0 < C)
    (hcount : ∀ r : ℝ, 1 ≤ r → μ (Icc (-r) r) ≤ ENNReal.ofReal (C * r ^ q))
    {b : ℝ} (hb : 1 ≤ b) :
    (∫⁻ x, squareTailWeight b x ∂μ) ≤ ENNReal.ofReal
      (((C * (2 : ℝ) ^ q) / (1 - (2 : ℝ) ^ (q - 2 : ℝ))) * b ^ (q - 2 : ℝ)) := by
  let A : Set ℝ := {x | 1 ≤ |x|}
  have hA : MeasurableSet A := measurableSet_le measurable_const continuous_abs.measurable
  let ν : Measure ℝ := (μ.restrict A).map abs
  have hν (r : ℝ) (hr : 0 < r) : ν (Ioc 0 r) ≤ ENNReal.ofReal (C * r ^ q) := by
    rw [show ν = (μ.restrict A).map abs from rfl,
      Measure.map_apply continuous_abs.measurable measurableSet_Ioc,
      Measure.restrict_apply (continuous_abs.measurable measurableSet_Ioc)]
    by_cases hr1 : 1 ≤ r
    · have hsub : abs ⁻¹' Ioc (0 : ℝ) r ∩ A ⊆ Icc (-r) r := by
        intro x hx
        exact abs_le.mp hx.1.2
      exact (measure_mono hsub).trans (hcount r hr1)
    · have he : abs ⁻¹' Ioc (0 : ℝ) r ∩ A = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_Ioc, A, mem_ofPred_eq, mem_empty_iff_false,
          iff_false, not_and]
        intro hx
        exact not_le.mpr ((lt_of_not_ge hr1).trans_le' hx.2)
      rw [he, measure_empty]
      exact bot_le
  have htail := lintegral_inverseSquare_tail_le_of_power_count ν hq hC hν
    (zero_lt_one.trans_le hb)
  apply le_trans ?_ htail
  rw [← lintegral_indicator measurableSet_Ici,
    lintegral_map ((measurable_inv.pow_const 2).ennreal_ofReal.indicator measurableSet_Ici)
      continuous_abs.measurable]
  change (∫⁻ x, squareTailWeight b x ∂μ) ≤ ∫⁻ x in A,
    (Ici b).indicator (fun u : ℝ => ENNReal.ofReal (u⁻¹ ^ 2)) |x| ∂μ
  rw [← lintegral_indicator hA]
  apply lintegral_mono
  intro x
  by_cases hx : b < |x|
  · have hx' : x ∈ {a : ℝ | b < |a|} := hx
    have hxA : x ∈ A := hb.trans hx.le
    have hxb : |x| ∈ Ici b := hx.le
    simp only [squareTailWeight, Set.indicator_of_mem hx', Set.indicator_of_mem hxA,
      Set.indicator_of_mem hxb]
    simp [inv_pow, sq_abs]
  · have hx' : x ∉ {a : ℝ | b < |a|} := hx
    rw [squareTailWeight, Set.indicator_of_notMem hx']
    exact bot_le

/-- The original one-point density estimate bounds the expected radial mass
with exponent 1+α, uniformly for each supplied determinantal law. -/
theorem Determinantal.expectedOneTimeMass_radial_bound
    {S : Set ℝ} {P : ConfigurationLaw} {K : CorrelationKernel}
    (h : Determinantal S P K) {t : ℝ} (ht : t ∈ S)
    {α C : ℝ} (hα : 0 ≤ α) (hC : 0 < C)
    (hρ : ∀ x : ℝ, (K t x t x).re ≤ C * (1 + |x| ^ α))
    {r : ℝ} (hr : 1 ≤ r) :
    expectedOneTimeMass P t (Icc (-r) r) ≤ ENNReal.ofReal (4*C*r^(α+1)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rw [expectedOneTimeMass_apply P t measurableSet_Icc,
    h.expected_mass_eq_first_intensity ht measurableSet_Icc (Metric.isBounded_Icc _ _)]
  calc
    _ ≤ ∫⁻ _x in Icc (-r) r, ENNReal.ofReal (C*(1+r^α)) := by
      apply setLIntegral_mono' measurableSet_Icc
      intro x hx
      apply ENNReal.ofReal_le_ofReal
      have hpow := Real.rpow_le_rpow (abs_nonneg x) (abs_le.mpr hx) hα
      exact (hρ x).trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)
    _ = ENNReal.ofReal (2*C*r*(1+r^α)) := by
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    _ ≤ ENNReal.ofReal (4*C*r^(α+1)) := by
      apply ENNReal.ofReal_le_ofReal
      rw [Real.rpow_add_one hr0.ne']
      have hone := Real.one_le_rpow hr hα
      have hh := mul_le_mul_of_nonneg_left (show 1+r^α ≤ 2*r^α by linarith)
        (show 0 ≤ 2*C*r by positivity)
      nlinarith

/-- A common deterministic constant for the expectation and Markov estimates. -/
def restartSquareTailConstant (α C : ℝ) : ℝ :=
  (4*C*(2 : ℝ)^(α+1))/(1-(2 : ℝ)^(α-1))

theorem restartSquareTailConstant_pos {α C : ℝ} (hα : α < 1) (hC : 0 < C) :
    0 < restartSquareTailConstant α C := by
  unfold restartSquareTailConstant
  apply div_pos (by positivity)
  exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hα))

/-- Lemma 6.15's actual reciprocal-square expectation bound, obtained from
(6.2) and the checked first-intensity identity. -/
theorem Determinantal.lintegral_squareTail_le
    {S : Set ℝ} {P : ConfigurationLaw} {K : CorrelationKernel}
    (h : Determinantal S P K) {t : ℝ} (ht : t ∈ S)
    {α C : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hC : 0 < C)
    (hρ : ∀ x : ℝ, (K t x t x).re ≤ C * (1 + |x| ^ α))
    {L : ℝ} (hL : 1 ≤ L) :
    (∫⁻ x, squareTail (x t) L ∂P) ≤
      ENNReal.ofReal (restartSquareTailConstant α C * L^(α-1)) := by
  rw [lintegral_squareTail_eq_expectedOneTimeMass]
  have hh := lintegral_squareTailWeight_le_of_radial_mass (expectedOneTimeMass P t)
    (q := α+1) (C := 4*C) (by linarith) (by positivity)
    (fun r hr => h.expectedOneTimeMass_radial_bound ht hα hC hρ hr) hL
  have he : α+1-2 = α-1 := by ring
  simpa only [he, restartSquareTailConstant, mul_assoc] using hh

/-- Markov's inequality gives the source bad-tail probability. The numerical
inequality itself holds for every real κ; decay occurs for κ<1−α. -/
theorem Determinantal.squareTail_bad_probability_le
    {S : Set ℝ} {P : ConfigurationLaw} {K : CorrelationKernel}
    (h : Determinantal S P K) {t : ℝ} (ht : t ∈ S)
    {α C : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hC : 0 < C)
    (hρ : ∀ x : ℝ, (K t x t x).re ≤ C * (1 + |x| ^ α))
    (κ : ℝ) {L : ℝ} (hL : 1 ≤ L) :
    P {x | ENNReal.ofReal (L^(-κ)) ≤ squareTail (x t) L} ≤
      ENNReal.ofReal (restartSquareTailConstant α C * L^(α+κ-1)) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hp : 0 < L^(-κ) := Real.rpow_pos_of_pos hL0 _
  have hm : Measurable (fun x : ℝ → Configuration => squareTail (x t) L) :=
    (measurable_squareTail L).comp (measurable_pi_apply t)
  calc
    _ ≤ (∫⁻ x, squareTail (x t) L ∂P) / ENNReal.ofReal (L^(-κ)) :=
      meas_ge_le_lintegral_div hm.aemeasurable (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (restartSquareTailConstant α C * L^(α-1)) /
        ENNReal.ofReal (L^(-κ)) :=
      ENNReal.div_le_div_right (h.lintegral_squareTail_le ht hα hα1 hC hρ hL) _
    _ = _ := by
      rw [← ENNReal.ofReal_div_of_pos hp]
      congr 1
      rw [div_eq_mul_inv, ← Real.rpow_neg hL0.le, neg_neg, mul_assoc,
        ← Real.rpow_add hL0]
      congr 2
      ring

/-- Lemma 6.15 in ordinary real probability form, for the actual random
configuration and its original reciprocal-square statistic. -/
theorem Determinantal.squareTail_probability_ge
    {S : Set ℝ} {P : ConfigurationLaw} {K : CorrelationKernel}
    (h : Determinantal S P K) {t : ℝ} (ht : t ∈ S)
    {α C : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hC : 0 < C)
    (hρ : ∀ x : ℝ, (K t x t x).re ≤ C * (1 + |x| ^ α))
    (κ : ℝ) {L : ℝ} (hL : 1 ≤ L) :
    1-restartSquareTailConstant α C * L^(α+κ-1) ≤
      P.real {x | squareTail (x t) L ≤ ENNReal.ofReal (L^(-κ))} := by
  have : IsProbabilityMeasure P := h.1
  let E : Set (ℝ → Configuration) := {x | squareTail (x t) L ≤ ENNReal.ofReal (L^(-κ))}
  have hmE : MeasurableSet E :=
    measurableSet_le ((measurable_squareTail L).comp (measurable_pi_apply t)) measurable_const
  have hb : P Eᶜ ≤ ENNReal.ofReal (restartSquareTailConstant α C * L^(α+κ-1)) := by
    apply le_trans (measure_mono (fun x hx => ?_))
      (h.squareTail_bad_probability_le ht hα hα1 hC hρ κ hL)
    change ¬squareTail (x t) L ≤ ENNReal.ofReal (L^(-κ)) at hx
    exact (lt_of_not_ge hx).le
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (mul_nonneg (restartSquareTailConstant_pos hα1 hC).le
    (Real.rpow_nonneg (zero_le_one.trans hL) _))] at hreal
  change P.real Eᶜ ≤ _ at hreal
  rw [measureReal_compl hmE, probReal_univ] at hreal
  linarith

/-- The square-tail part of Proposition 6.4: on one full event every positive
cutoff has a finite reciprocal-square statistic. -/
theorem Determinantal.ae_squareTail_finite
    {S : Set ℝ} {P : ConfigurationLaw} {K : CorrelationKernel}
    (h : Determinantal S P K) {t : ℝ} (ht : t ∈ S)
    {α C : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hC : 0 < C)
    (hρ : ∀ x : ℝ, (K t x t x).re ≤ C * (1 + |x| ^ α)) :
    ∀ᵐ x ∂P, ∀ b : ℝ, 0 < b → squareTail (x t) b < ⊤ := by
  have hi := h.lintegral_squareTail_le ht hα hα1 hC hρ (L := 1) le_rfl
  have hfin : (∫⁻ x, squareTail (x t) 1 ∂P) ≠ ⊤ :=
    ne_of_lt (hi.trans_lt ENNReal.ofReal_lt_top)
  filter_upwards [ae_lt_top ((measurable_squareTail 1).comp (measurable_pi_apply t)) hfin] with x hx
  exact fun b hb => squareTail_lt_top_of_squareTail_one (x t) hx hb

/-- The same deterministic constant works for every finite approximant and
for the limiting determinantal law whenever they share (6.2). -/
theorem uniform_squareTail_probability_ge
    {ι : Type*} {S : Set ℝ} (P : ι → ConfigurationLaw) (K : ι → CorrelationKernel)
    (h : ∀ i, Determinantal S (P i) (K i)) {t : ℝ} (ht : t ∈ S)
    {α C : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hC : 0 < C)
    (hρ : ∀ i x, (K i t x t x).re ≤ C * (1 + |x| ^ α)) :
    ∃ D : ℝ, 0 < D ∧ ∀ i (κ : ℝ) (L : ℝ), 1 ≤ L →
      1-D*L^(α+κ-1) ≤ (P i).real {x | squareTail (x t) L ≤ ENNReal.ofReal (L^(-κ))} := by
  exact ⟨restartSquareTailConstant α C, restartSquareTailConstant_pos hα1 hC,
    fun i κ L hL => (h i).squareTail_probability_ge ht hα hα1 hC (hρ i) κ hL⟩

/-- In the source range 0<κ<1−α, both the allowed square tail and its uniform
failure probability vanish. This is ready for the restart coupling argument. -/
theorem uniform_squareTail_bad_probabilities_small
    {ι : Type*} {S : Set ℝ} (P : ι → ConfigurationLaw) (K : ι → CorrelationKernel)
    (h : ∀ i, Determinantal S (P i) (K i)) {t : ℝ} (ht : t ∈ S)
    {α C κ : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hC : 0 < C)
    (hρ : ∀ i x, (K i t x t x).re ≤ C * (1 + |x| ^ α))
    (hκ : 0 < κ) (hκα : κ < 1-α) :
    Tendsto (fun L : ℝ => L^(-κ)) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ i,
        (P i) {x | ENNReal.ofReal (L^(-κ)) ≤ squareTail (x t) L} ≤ ENNReal.ofReal ε := by
  refine ⟨tendsto_rpow_neg_atTop hκ, ?_⟩
  intro ε hε
  have he : α+κ-1 = -(1-α-κ) := by ring
  have hlim : Tendsto (fun L : ℝ => restartSquareTailConstant α C * L^(α+κ-1)) atTop (𝓝 0) := by
    rw [he]
    simpa using (tendsto_rpow_neg_atTop (show 0 < 1-α-κ by linarith)).const_mul
      (restartSquareTailConstant α C)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlim.eventually (gt_mem_nhds hε)] with L hL heps
  intro i
  exact ((h i).squareTail_bad_probability_le ht hα hα1 hC (hρ i) κ hL).trans
    (ENNReal.ofReal_le_ofReal heps.le)

end
end InfiniteDyson
