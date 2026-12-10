module

public import InfiniteDyson.FiniteDysonInputs
public import InfiniteDyson.ContinuousOptionalStopping
public import InfiniteDyson.OriginalThresholdStop
public import InfiniteDyson.ScalarWienerLaw
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Topology.ContinuousMap.Compact

/-! Exponential maximal estimates for actual Brownian prefixes. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace InfiniteDyson
noncomputable section

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- The normalized exponential of a centered Gaussian has mean one. -/
theorem integrable_normalizedGaussianExp_of_hasLaw {X : Ω → ℝ} {v : ℝ≥0}
    (h : HasLaw X (gaussianReal 0 v) P) (θ : ℝ) :
    Integrable (fun ω => Real.exp (θ * X ω - θ ^ 2 * (v : ℝ) / 2)) P := by
  have hi := h.integrable_comp (integrable_exp_mul_gaussianReal (μ := 0) (v := v) θ)
  have he (ω) : Real.exp (θ * X ω - θ ^ 2 * (v : ℝ) / 2) =
      Real.exp (θ * X ω) * Real.exp (-θ ^ 2 * (v : ℝ) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  exact hi.mul_const _

omit [IsProbabilityMeasure P] in
theorem integral_normalizedGaussianExp_of_hasLaw {X : Ω → ℝ} {v : ℝ≥0}
    (h : HasLaw X (gaussianReal 0 v) P) (θ : ℝ) :
    (∫ ω, Real.exp (θ * X ω - θ ^ 2 * (v : ℝ) / 2) ∂P) = 1 := by
  have he (ω) : Real.exp (θ * X ω - θ ^ 2 * (v : ℝ) / 2) =
      Real.exp (θ * X ω) * Real.exp (-θ ^ 2 * (v : ℝ) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [integral_mul_const]
  change mgf X P θ * _ = _
  rw [mgf_gaussianReal h, ← Real.exp_add]
  simp only [zero_mul, zero_add]
  have heq : (v : ℝ) * θ ^ 2 / 2 + -θ ^ 2 * (v : ℝ) / 2 = 0 := by ring
  rw [heq, Real.exp_zero]

def brownianExponential (B : Time → Ω → ℝ) (θ : ℝ) (t : Time) (ω : Ω) : ℝ :=
  Real.exp (θ * B t ω - θ ^ 2 * (t : ℝ) / 2)

theorem BrownianFamily.brownianExponential_martingale
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (i : ℤ) (θ : ℝ) : Martingale (brownianExponential (B i) θ) F P := by
  have hba := hB.stronglyAdapted i
  have hmea (t : Time) : StronglyMeasurable[F t] (brownianExponential (B i) θ t) :=
    Real.continuous_exp.comp_stronglyMeasurable
      (((hba t).const_mul θ).sub stronglyMeasurable_const)
  refine ⟨hmea, ?_⟩
  intro s t hst
  let Z := fun ω => Real.exp (θ * (B i t ω - B i s ω) - θ ^ 2 * ((t - s : Time) : ℝ) / 2)
  have hLaw : HasLaw (fun ω => B i t ω - B i s ω) (gaussianReal 0 (t - s)) P := by
    have hh := ((hB.1 i).1.toIsPreBrownianReal.shift s).hasLaw_eval (t - s)
    simpa only [add_tsub_cancel_of_le hst] using hh
  have hZi : Integrable Z P := integrable_normalizedGaussianExp_of_hasLaw hLaw θ
  have hZmean : (∫ ω, Z ω ∂P) = 1 := integral_normalizedGaussianExp_of_hasLaw hLaw θ
  let G := MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance
  have hZm : StronglyMeasurable[G] Z := by
    exact (Real.continuous_exp.measurable.comp
      (((measurable_id.const_mul θ).sub_const _).comp
        (Measurable.of_comap_le (le_refl G)))).stronglyMeasurable
  have hZG : G ≤ m :=
    (((hba t).measurable.mono (F.le t) le_rfl).sub
      ((hba s).measurable.mono (F.le s) le_rfl)).comap_le
  have hind : Indep G (F s) P := @BrownianFamily.increment_indep_past Ω m P F B hB i s t hst
  have hcond : P[Z | F s] =ᵐ[P] fun _ => (1 : ℝ) := by
    simpa only [hZmean] using condExp_indep_eq hZG (F.le s) hZm hind
  have hprod : (fun ω => brownianExponential (B i) θ s ω * Z ω) =
      brownianExponential (B i) θ t := by
    funext ω
    dsimp only [brownianExponential, Z]
    rw [← Real.exp_add, NNReal.coe_sub hst]
    congr 1
    ring
  have hInt : Integrable (fun ω => brownianExponential (B i) θ s ω * Z ω) P := by
    rw [hprod]
    exact @integrable_normalizedGaussianExp_of_hasLaw Ω m P (B i t) t
      ((hB.1 i).1.toIsPreBrownianReal.hasLaw_eval t) θ
  have hpull := condExp_mul_of_stronglyMeasurable_left (hmea s) hInt hZi
  change P[(fun ω => brownianExponential (B i) θ s ω * Z ω) | F s] =ᵐ[P]
    (fun ω => brownianExponential (B i) θ s ω * P[Z | F s] ω) at hpull
  rw [hprod] at hpull
  filter_upwards [hpull, hcond] with ω hp hc
  simpa only [Pi.mul_apply, hc, mul_one] using hp

/-- The exponential martingale gives the one-sided Brownian maximal tail
directly at its genuine original-filtration closed-level stopping time. -/
theorem BrownianFamily.prefix_upper_probability_le
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (i : ℤ) (T : Time) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    P.real {ω | ∃ t ≤ T, r ≤ B i t ω} ≤
      Real.exp (-θ * r + θ ^ 2 * (T : ℝ) / 2) := by
  let M := brownianExponential (B i) θ
  let τ := originalUpperThresholdTime (B i) r
  let σ := fun ω => min (T : WithTop Time) (τ ω)
  have hτ : IsStoppingTime F τ := originalUpperThresholdTime_isStoppingTime (hB.1 i).2 r
  have hσ : IsStoppingTime F σ := (isStoppingTime_const F T).min hτ
  have hσT (ω) : σ ω ≤ (T : WithTop Time) := min_le_left _ _
  have hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω) := by
    filter_upwards [(hB.1 i).1.cont] with ω hc
    exact Real.continuous_exp.comp
      ((continuous_const.mul hc).sub (continuous_const.mul NNReal.continuous_coe |>.div_const 2))
  obtain ⟨hMi, hMean⟩ := continuous_martingale_bounded_stopped_setIntegral F M
    (hB.brownianExponential_martingale i θ) hMc σ hσ T hσT
  have hMmean : (∫ ω, stoppedValue M σ ω ∂P) = 1 := by
    have hh := hMean univ MeasurableSet.univ
    simp only [setIntegral_univ] at hh
    exact hh.trans (integral_normalizedGaussianExp_of_hasLaw
      ((hB.1 i).1.toIsPreBrownianReal.hasLaw_eval (T + 1)) θ)
  let a := Real.exp (θ * r - θ ^ 2 * (T : ℝ) / 2)
  have hE : ∀ᵐ ω ∂P, (∃ t ≤ T, r ≤ B i t ω) → a ≤ stoppedValue M σ ω := by
    filter_upwards [(hB.1 i).1.cont, (hB.1 i).1.toIsPreBrownianReal.eval_zero_ae_eq_zero]
      with ω hc hzero
    intro hhit
    have hτT : τ ω ≤ (T : WithTop Time) := by
      dsimp only [τ]
      rw [originalUpperThresholdTime_eq_of_continuous hc]
      exact (upperThresholdTime_le_iff hc).mpr hhit
    have hτne : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hτT
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hτne
    have hsT : s ≤ T := WithTop.coe_le_coe.mp (hs ▸ hτT)
    have hval : B i s ω = r := by
      apply upperThresholdTime_value_eq hc (by rw [hzero]; exact hr)
      exact (originalUpperThresholdTime_eq_of_continuous hc r).symm.trans hs.symm
    have hσeq : σ ω = (s : WithTop Time) := (min_eq_right hτT).trans hs.symm
    change a ≤ M (σ ω).untopA ω
    rw [hσeq, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    dsimp only [M, brownianExponential, a]
    rw [hval]
    apply Real.exp_le_exp.mpr
    have hcoeff := mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ T from hsT) (sq_nonneg θ)
    linarith
  have hW0 : ∀ᵐ ω ∂P, 0 ≤ stoppedValue M σ ω :=
    Eventually.of_forall fun ω => (Real.exp_pos _).le
  have hmono : P.real {ω | ∃ t ≤ T, r ≤ B i t ω} ≤
      P.real {ω | a ≤ stoppedValue M σ ω} :=
    ENNReal.toReal_mono (by finiteness) (measure_mono_ae hE)
  have hbound : a * P.real {ω | ∃ t ≤ T, r ≤ B i t ω} ≤ 1 :=
    (mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le).trans
      ((mul_meas_ge_le_integral_of_nonneg hW0 hMi a).trans_eq hMmean)
  have hh : P.real {ω | ∃ t ≤ T, r ≤ B i t ω} ≤ 1 / a :=
    (le_div_iff₀ (show 0 < a from Real.exp_pos _)).mpr
      (by simpa only [mul_comm] using hbound)
  convert hh using 1
  dsimp only [a]
  rw [one_div, ← Real.exp_neg]
  congr 1
  ring

/-- The actual absolute maximum on a compact nonnegative-time prefix. -/
def compactPrefixAbs (f : Time → ℝ) (T : Time) : ℝ :=
  sSup ((fun t => |f t|) '' Icc (0 : Time) T)

theorem compactPrefixAbs_eq_norm (f : C(Time, ℝ)) (T : Time) :
    compactPrefixAbs f T = ‖f.restrict (Icc (0 : Time) T)‖ := by
  rw [ContinuousMap.norm_eq_iSup_norm]
  change sSup _ = sSup _
  congr 1
  ext r
  simp [Real.norm_eq_abs]

theorem compactPrefixAbs_attained {f : Time → ℝ} (hf : Continuous f) (T : Time) :
    ∃ t ≤ T, compactPrefixAbs f T = |f t| := by
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (0 : Time) ≤ T from zero_le)) hf.abs.continuousOn
  refine ⟨t, ht.2, ?_⟩
  apply le_antisymm
  · apply csSup_le ((nonempty_Icc.mpr (show (0 : Time) ≤ T from zero_le)).image _)
    rintro r ⟨s, hs, rfl⟩
    exact hmax hs
  · apply le_csSup (isCompact_Icc.bddAbove_image hf.abs.continuousOn)
    exact ⟨t, ht, rfl⟩

theorem le_compactPrefixAbs {f : Time → ℝ} (hf : Continuous f) {T t : Time}
    (ht : t ≤ T) : |f t| ≤ compactPrefixAbs f T :=
  le_csSup (isCompact_Icc.bddAbove_image hf.abs.continuousOn) ⟨t, ⟨zero_le, ht⟩, rfl⟩

theorem compactPrefixAbs_nonneg {f : Time → ℝ} (hf : Continuous f) (T : Time) :
    0 ≤ compactPrefixAbs f T := (abs_nonneg (f 0)).trans (le_compactPrefixAbs hf zero_le)

omit [IsProbabilityMeasure P] in
/-- Measurable time slices and almost-sure continuity make the actual
compact-prefix maximum almost surely measurable. -/
theorem aestronglyMeasurable_compactPrefixAbs
    (B : Time → Ω → ℝ) (hmB : ∀ t, Measurable (B t))
    (hcB : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) (T : Time) :
    AEStronglyMeasurable (fun ω => compactPrefixAbs (fun t => B t ω) T) P := by
  obtain ⟨g, hg, he⟩ := exists_measurable_continuousMap_version B hmB hcB
  have hm : Measurable (fun ω => ‖(g ω).restrict (Icc (0 : Time) T)‖) :=
    (continuous_norm.comp (ContinuousMap.continuous_restrict _)).measurable.comp hg
  apply hm.aestronglyMeasurable.congr
  filter_upwards [he] with ω hω
  rw [← compactPrefixAbs_eq_norm]
  congr 1
  exact funext hω

omit [IsProbabilityMeasure P] in
/-- Actual compact maxima are almost surely measurable for an adapted
Brownian coordinate. A measurable continuous-path version supplies the proof. -/
theorem BrownianFamily.aestronglyMeasurable_compactPrefixAbs
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (i : ℤ) (T : Time) : AEStronglyMeasurable (fun ω => compactPrefixAbs (fun t => B i t ω) T) P := by
  exact InfiniteDyson.aestronglyMeasurable_compactPrefixAbs (B i)
    (fun t => ((hB.1 i).2 t).mono (F.le t) le_rfl) (hB.1 i).1.cont T

omit [IsProbabilityMeasure P] in
theorem BrownianFamily.negated
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B) :
    BrownianFamily P F (fun i t ω => -B i t ω) := by
  refine ⟨fun i => ⟨(hB.1 i).1.neg, fun t => ((hB.1 i).2 t).neg⟩, ?_, ?_⟩
  · exact hB.2.1.comp (fun _ (f : Time → ℝ) => fun t => -f t)
      (fun _ => measurable_pi_iff.mpr fun t => (measurable_pi_apply t).neg)
  · intro s t hst
    apply indep_of_indep_of_le_right (hB.2.2 s t hst)
    apply MeasurableSpace.comap_le_comap_of_eq_comp
      (fun z : ℤ → ℝ => fun i => -z i)
      (Measurable.of_eval fun i => (measurable_pi_apply i).neg)
    funext ω i
    simp only [Function.comp_apply]
    ring

/-- The absolute Brownian prefix has an exponential tail with freely
chosen positive rate; optimizing the rate yields the usual Gaussian tail. -/
theorem BrownianFamily.compactPrefixAbs_probability_le
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (i : ℤ) (T : Time) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    P.real {ω | r ≤ compactPrefixAbs (fun t => B i t ω) T} ≤
      2 * Real.exp (-θ * r + θ ^ 2 * (T : ℝ) / 2) := by
  let E := {ω | ∃ t ≤ T, r ≤ B i t ω}
  let D := {ω | ∃ t ≤ T, r ≤ -B i t ω}
  have hsub : ∀ᵐ ω ∂P,
      r ≤ compactPrefixAbs (fun t => B i t ω) T → ω ∈ E ∪ D := by
    filter_upwards [(hB.1 i).1.cont] with ω hc
    intro hrmax
    obtain ⟨t, ht, he⟩ := compactPrefixAbs_attained hc T
    rw [he] at hrmax
    rcases le_abs.mp hrmax with h | h
    · exact Or.inl ⟨t, ht, h⟩
    · exact Or.inr ⟨t, ht, h⟩
  have hp := hB.prefix_upper_probability_le i T hr θ
  have hn := hB.negated.prefix_upper_probability_le i T hr θ
  have hmu : P.real {ω | r ≤ compactPrefixAbs (fun t => B i t ω) T} ≤ P.real E + P.real D :=
    (ENNReal.toReal_mono (by finiteness) (measure_mono_ae hsub)).trans (measureReal_union_le E D)
  exact hmu.trans (by dsimp only [E, D]; linarith)

/-- Summing exponential tails over fixed-width shells gives actual
exponential integrability, including for almost-surely measurable variables. -/
theorem integrable_exp_mul_of_exponential_tail {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X P) (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω)
    {C a c R : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (hca : c < a) (hR : 0 < R)
    (htail : ∀ r : ℝ, 0 ≤ r → P.real {ω | r ≤ X ω} ≤ C * Real.exp (-a * r)) :
    Integrable (fun ω => Real.exp (c * X ω)) P ∧
      (∫ ω, Real.exp (c * X ω) ∂P) ≤
        C * Real.exp (c * R) / (1 - Real.exp ((c - a) * R)) := by
  let S (n : ℕ) := {ω | (n : ℝ) * R ≤ X ω}
  let w (n : ℕ) := Real.exp (c * (((n : ℝ) + 1) * R))
  let g (n : ℕ) := (S n).indicator (fun _ : Ω => ENNReal.ofReal (w n))
  let q := ENNReal.ofReal (Real.exp ((c - a) * R))
  let K := ENNReal.ofReal (C * Real.exp (c * R))
  have hS (n : ℕ) : NullMeasurableSet (S n) P :=
    nullMeasurableSet_le aemeasurable_const hX.aemeasurable
  have hgn (n : ℕ) : AEMeasurable (g n) P := aemeasurable_const.indicator₀ (hS n)
  have hdom : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (c * X ω)) ≤ ∑' n, g n ω := by
    filter_upwards [hX0] with ω hx0
    let n := ⌊X ω / R⌋₊
    have hlo : (n : ℝ) * R ≤ X ω := (le_div_iff₀ hR).mp (Nat.floor_le (div_nonneg hx0 hR.le))
    have hhi : X ω ≤ ((n : ℝ) + 1) * R :=
      ((div_lt_iff₀ hR).mp (Nat.lt_floor_add_one (X ω / R))).le
    calc
      _ ≤ g n ω := by
        dsimp only [g]
        rw [Set.indicator_of_mem (show ω ∈ S n from hlo)]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hhi hc))
      _ ≤ _ := ENNReal.le_tsum (f := fun k => g k ω) n
  have hterm (n : ℕ) : (∫⁻ ω, g n ω ∂P) ≤ K * q ^ n := by
    dsimp only [g]
    rw [lintegral_indicator_const₀ (hS n),
      show P (S n) = ENNReal.ofReal (P.real (S n)) from
        (ENNReal.ofReal_toReal (measure_ne_top P (S n))).symm,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hb := mul_le_mul_of_nonneg_left (htail ((n : ℝ) * R) (by positivity)) (Real.exp_pos (c * (((n : ℝ) + 1) * R))).le
    have he : w n * (C * Real.exp (-a * ((n : ℝ) * R))) =
        (C * Real.exp (c * R)) * Real.exp ((c - a) * R) ^ n := by
      have heq : c * (((n : ℝ) + 1) * R) + -a * ((n : ℝ) * R) =
          c * R + (n : ℝ) * ((c - a) * R) := by ring
      dsimp only [w]
      calc
        _ = C * (Real.exp (c * (((n : ℝ) + 1) * R)) * Real.exp (-a * ((n : ℝ) * R))) := by ring
        _ = _ := by rw [← Real.exp_add, heq, Real.exp_add, Real.exp_nat_mul]; ring
    have hb' := ENNReal.ofReal_le_ofReal hb
    rw [he, ENNReal.ofReal_mul (mul_nonneg hC (Real.exp_pos _).le),
      ENNReal.ofReal_pow (Real.exp_pos _).le] at hb'
    exact hb'
  have hq : q < 1 := by
    apply ENNReal.ofReal_lt_one.mpr
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr hca) hR)
  have hcap : K * (1 - q)⁻¹ < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hq))
  have hi : (∫⁻ ω, ENNReal.ofReal (Real.exp (c * X ω)) ∂P) ≤ K * (1 - q)⁻¹ := by
    refine (lintegral_mono_ae hdom).trans ?_
    rw [lintegral_tsum hgn]
    exact (ENNReal.tsum_le_tsum hterm).trans_eq (by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric])
  have hm : AEStronglyMeasurable (fun ω => Real.exp (c * X ω)) P :=
    Real.continuous_exp.comp_aestronglyMeasurable (hX.const_mul c)
  have hn : ∀ᵐ ω ∂P, 0 ≤ Real.exp (c * X ω) := Eventually.of_forall fun _ => (Real.exp_pos _).le
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hm hn).mp ((hi.trans_lt hcap).ne), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm]
  have hh := ENNReal.toReal_mono hcap.ne hi
  simpa only [K, q, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_sub_of_le hq.le ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_ofReal (mul_nonneg hC (Real.exp_pos _).le),
    ENNReal.toReal_ofReal (Real.exp_pos _).le, div_eq_mul_inv] using hh

/-- Every real exponential moment of the actual compact Brownian maximum
is finite. The rate in the maximal tail is chosen internally. -/
theorem BrownianFamily.integrable_exp_compactPrefixAbs
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (i : ℤ) (T : Time) (θ : ℝ) :
    Integrable (fun ω => Real.exp (θ * compactPrefixAbs (fun t => B i t ω) T)) P := by
  let X := fun ω => compactPrefixAbs (fun t => B i t ω) T
  have hX := hB.aestronglyMeasurable_compactPrefixAbs i T
  have hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω := (hB.1 i).1.cont.mono fun _ hc => compactPrefixAbs_nonneg hc T
  let a := |θ| + 1
  let C := 2 * Real.exp (a ^ 2 * (T : ℝ) / 2)
  have htail (r : ℝ) (hr : 0 ≤ r) : P.real {ω | r ≤ X ω} ≤ C * Real.exp (-a * r) := by
    have hh := hB.compactPrefixAbs_probability_le i T hr a
    convert hh using 1
    dsimp only [C]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hInt := (integrable_exp_mul_of_exponential_tail hX hX0
    (show 0 ≤ C by positivity) (abs_nonneg θ) (by dsimp [a]; linarith)
    (by norm_num : (0 : ℝ) < 1) htail).1
  apply hInt.mono' (Real.continuous_exp.comp_aestronglyMeasurable (hX.const_mul θ))
  filter_upwards [hX0] with ω hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self θ) hx)

/-- One universal finite constant in the square-root-horizon expectation bound. -/
def brownianPrefixMeanConstant : ℝ := 2 * Real.exp 3 / (1 - Real.exp (-1))

theorem brownianPrefixMeanConstant_nonneg : 0 ≤ brownianPrefixMeanConstant := by
  dsimp [brownianPrefixMeanConstant]
  exact div_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))

/-- The expectation of the actual Brownian compact maximum is bounded by
a universal constant times the square root of the horizon. -/
theorem BrownianFamily.integral_compactPrefixAbs_le
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (i : ℤ) (T : Time) :
    Integrable (fun ω => compactPrefixAbs (fun t => B i t ω) T) P ∧
      (∫ ω, compactPrefixAbs (fun t => B i t ω) T ∂P) ≤
        brownianPrefixMeanConstant * Real.sqrt (T : ℝ) := by
  let X := fun ω => compactPrefixAbs (fun t => B i t ω) T
  have hX := hB.aestronglyMeasurable_compactPrefixAbs i T
  have hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω := (hB.1 i).1.cont.mono fun _ hc => compactPrefixAbs_nonneg hc T
  by_cases hT : T = 0
  · have he : X =ᵐ[P] 0 := by
      filter_upwards [(hB.1 i).1.cont, (hB.1 i).1.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hc hz
      obtain ⟨t, ht, he⟩ := compactPrefixAbs_attained hc T
      have ht0 : t = 0 := le_antisymm (hT ▸ ht) zero_le
      simpa only [X, ht0, hz, abs_zero, Pi.zero_apply] using he
    refine ⟨(integrable_zero Ω ℝ P).congr he.symm, ?_⟩
    rw [integral_congr_ae he]
    simp [hT]
  · let R := Real.sqrt (T : ℝ)
    have hR : 0 < R := Real.sqrt_pos.mpr (by exact_mod_cast (pos_iff_ne_zero.mpr hT))
    have hRne : R ≠ 0 := ne_of_gt hR
    have hRsq : R ^ 2 = (T : ℝ) := Real.sq_sqrt T.coe_nonneg
    let c := 1 / R
    let a := 2 / R
    let C := 2 * Real.exp (a ^ 2 * (T : ℝ) / 2)
    have htail (r : ℝ) (hr : 0 ≤ r) : P.real {ω | r ≤ X ω} ≤ C * Real.exp (-a * r) := by
      have hh := hB.compactPrefixAbs_probability_le i T hr a
      convert hh using 1
      dsimp only [C]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    obtain ⟨hIntExp, hMeanExp⟩ := integrable_exp_mul_of_exponential_tail hX hX0
      (show 0 ≤ C by positivity) (show 0 ≤ c by dsimp [c]; positivity)
      (show c < a by dsimp [c, a]; exact div_lt_div_of_pos_right (by norm_num) hR) hR htail
    have hcR : c * R = 1 := by dsimp [c]; field_simp
    have haR : (c - a) * R = -1 := by dsimp [c, a]; field_simp; ring
    have haT : a ^ 2 * (T : ℝ) / 2 = 2 := by dsimp [a]; rw [← hRsq]; field_simp
    have hCap : C * Real.exp (c * R) / (1 - Real.exp ((c - a) * R)) = brownianPrefixMeanConstant := by
      dsimp only [C, brownianPrefixMeanConstant]
      rw [haT, hcR, haR, mul_assoc, ← Real.exp_add]
      norm_num
    rw [hCap] at hMeanExp
    have hdom : ∀ᵐ ω ∂P, ‖X ω‖ ≤ R * Real.exp (c * X ω) := by
      filter_upwards [hX0] with ω hx
      rw [Real.norm_of_nonneg hx]
      have hy : c * X ω ≤ Real.exp (c * X ω) := by
        linarith [Real.add_one_le_exp (c * X ω)]
      have hh := mul_le_mul_of_nonneg_left hy hR.le
      simpa only [c, one_div, ← mul_assoc, mul_inv_cancel₀ hRne, one_mul] using hh
    have hIntX : Integrable X P := (hIntExp.const_mul R).mono' hX hdom
    refine ⟨hIntX, ?_⟩
    have hh := integral_mono_ae hIntX (hIntExp.const_mul R)
      (hdom.mono fun ω h => (le_abs_self (X ω)).trans h)
    rw [integral_const_mul] at hh
    exact hh.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hMeanExp hR.le)

/-- The Brownian prefix expectation vanishes as the horizon tends to zero. -/
theorem BrownianFamily.integral_compactPrefixAbs_tendsto_zero
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B) (i : ℤ) :
    Tendsto (fun T : Time => ∫ ω, compactPrefixAbs (fun t => B i t ω) T ∂P)
      (𝓝 0) (𝓝 0) := by
  apply squeeze_zero (fun T => integral_nonneg_of_ae
    ((hB.1 i).1.cont.mono fun _ hc => compactPrefixAbs_nonneg hc T))
    (fun T => (hB.integral_compactPrefixAbs_le i T).2)
  have hc : Continuous (fun T : Time => brownianPrefixMeanConstant * Real.sqrt (T : ℝ)) :=
    continuous_const.mul (Real.continuous_sqrt.comp NNReal.continuous_coe)
  simpa only [NNReal.coe_zero, Real.sqrt_zero, mul_zero] using hc.tendsto (0 : Time)

end
end InfiniteDyson
