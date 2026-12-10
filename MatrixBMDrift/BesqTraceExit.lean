module

public import MatrixBMDrift.BesqVandermondeTrace
public import MatrixBMDrift.BesqHittingLaplace
public import MatrixBMDrift.BesqCanonicalPath
public import InterlacingDiffusions.Stochastic.PositiveTimeZeroLimit

/-! Small-time upper-exit estimates from the actual scalar BESQ hitting law. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace MatrixBMDrift

open InterlacingDiffusions.Stochastic.PositiveTimePathLaw

private def continuousMapPath (w : RealPath) : C(Time,ℝ) := ⟨w.val, w.property⟩

private theorem measurable_continuousMapPath : Measurable continuousMapPath :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    (measurable_pi_apply t).comp measurable_subtype_coe

/-- The discounted hitting law bounds the chance of leaving a small
neighborhood in an elapsed interval of length `T`. -/
theorem HasMarkovLaw.besq_elapsedExit_le {P : Measure RealPath} {ν x y rate : ℝ}
    (hν : 0 ≤ ν) (hr : 0 < rate) (hx : 0 ≤ x) (hxy : x ≤ y) (T : Time)
    (h : HasMarkovLaw P (fun t (w : RealPath) => w.val t) (besqMarkovSemigroup ν hν))
    (hstart : ∀ᵐ w ∂P, w.val 0 = x) (hpos : ∀ᵐ w ∂P, ∀ t, 0 ≤ w.val t) :
    ENNReal.ofReal (Real.exp (-rate * (T:ℝ))) *
        P {w | ∃ t ≤ T, y ≤ dist (w.val t) 0} ≤
      ENNReal.ofReal (besselPhi ν rate x / besselPhi ν rate y) := by
  let E : Set RealPath := continuousMapPath ⁻¹' elapsedExit (ContinuousMap.id ℝ) 0 y T
  let v : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-rate * (T:ℝ)))
  let wgt (w : RealPath) : ℝ≥0∞ :=
    if pointHittingTime w y = ∞ then 0 else
      ENNReal.ofReal (Real.exp (-rate * (pointHittingTime w y).toReal))
  have hE : MeasurableSet E := measurable_continuousMapPath (measurableSet_elapsedExit _ _ _ _)
  have hbound : E.indicator (fun _ => v) ≤ᵐ[P] wgt := by
    filter_upwards [hstart, hpos] with w hw hs
    by_cases hmem : w ∈ E
    · rw [indicator_of_mem hmem]
      change ∃ t ≤ T, y ≤ dist (w.val t) 0 at hmem
      obtain ⟨t, htT, ht⟩ := hmem
      change y ≤ dist (w.val t) 0 at ht
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hs t)] at ht
      have ha : ∃ a ∈ Icc (0 : Time) t, w.val a = y :=
        (intermediate_value_Icc (show (0 : Time) ≤ t from zero_le) w.property.continuousOn)
          ⟨hw.trans_le hxy, ht⟩
      obtain ⟨a, ha, hay⟩ := ha
      have htime : pointHittingTime w y ≤ (T:ℝ≥0∞) := by
        refine (sInf_le ?_ : pointHittingTime w y ≤ (a:ℝ≥0∞)).trans ?_
        · exact ⟨a, rfl, hay⟩
        · exact ENNReal.coe_le_coe.mpr (ha.2.trans htT)
      have htfin : pointHittingTime w y ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.coe_ne_top htime
      have htReal : (pointHittingTime w y).toReal ≤ (T:ℝ) := by
        simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top htime
      dsimp [v, wgt]
      rw [ite_eq_right htfin]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left htReal (neg_nonpos.mpr hr.le)))
    · rw [indicator_of_notMem hmem]
      exact zero_le
  have hb : (∫⁻ w, E.indicator (fun _ => v) w ∂P) ≤ ∫⁻ w, wgt w ∂P :=
    lintegral_mono_ae hbound
  rw [lintegral_indicator hE, lintegral_const, Measure.restrict_apply_univ] at hb
  rwa [h.besq_pointHittingTime_laplace hν hr hx hxy hstart hpos] at hb


/-- On the actual central chamber path, a row-norm exit entails a trace
exit, giving an exact discount bound with the trace BESQ index. -/
theorem HasMarkovLaw.besqVandermonde_elapsedExit_le {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (hn : 0 < n) {ν : ℝ} (hν : 0 ≤ ν) {x : Chamber n}
    (S : BesqKilledPathSource (Ω := Ω) n ν x)
    {P : Measure C(Time, Chamber n)}
    (h : HasMarkovLaw P (fun t (w : C(Time, Chamber n)) => w t) (S.doobSemigroup hν))
    (hstart : ∀ᵐ w ∂P, w 0 = x)
    {y rate : ℝ} (hr : 0 < rate) (hxy : (∑ i, x.val i) ≤ y) (T : Time) :
    let idx := (n:ℝ)*(ν+n)-1
    ENNReal.ofReal (Real.exp (-rate * (T:ℝ))) *
        P (elapsedExit (⟨Subtype.val, continuous_subtype_val⟩ : C(Chamber n, Row n)) 0 y T) ≤
      ENNReal.ofReal (besselPhi idx rate (∑ i, x.val i) / besselPhi idx rate y) := by
  dsimp only
  let tr (w : C(Time, Chamber n)) : RealPath := ⟨fun t => ∑ i, (w t).val i,
    continuous_finsetSum _ fun i _ => (continuous_apply i).comp
      (continuous_subtype_val.comp w.continuous)⟩
  have htr : Measurable tr := by
    apply Measurable.subtype_mk
    apply Measurable.of_eval
    intro t
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp measurable_subtype_coe).comp (ContinuousMap.measurable_eval t)
  obtain ⟨hidx, hMarkov⟩ := h.besqVandermonde_trace hn hν S
  have hscalar := hasMarkovLaw_map_realPath tr htr hMarkov
  have tr_nonneg (w : C(Time, Chamber n)) (t : Time) : 0 ≤ (tr w).val t := by
    change 0 ≤ ∑ i, (w t).val i
    exact Finset.sum_nonneg fun i _ => ((w t).property.1 i).le
  let b : Set RealPath := {w | ∃ t ≤ T, y ≤ dist (w.val t) 0}
  have hb : MeasurableSet b :=
    measurable_continuousMapPath (measurableSet_elapsedExit (ContinuousMap.id ℝ) 0 y T)
  have hs : ∀ᵐ w ∂P.map tr, w.val 0 = ∑ i, x.val i := by
    have hMeas : Measurable (fun w : RealPath => w.val 0) :=
      (measurable_pi_apply (0:Time)).comp measurable_subtype_coe
    rw [ae_map_iff htr.aemeasurable
      (show MeasurableSet {w : RealPath | w.val 0 = ∑ i, x.val i} from
        measurableSet_eq_fun hMeas measurable_const)]
    exact hstart.mono fun w hw => by change ∑ i, (w 0).val i = _; rw [hw]
  have hp : ∀ᵐ w ∂P.map tr, ∀ t, 0 ≤ w.val t := by
    have hposMeas : MeasurableSet {w : RealPath | ∀ t, 0 ≤ w.val t} := by
      convert measurable_continuousMapPath
        ((ContinuousMap.isClosed_setOfPred_mapsTo (isClosed_Ici (a := (0:ℝ)))
          (Set.univ : Set Time)).measurableSet) using 1
      ext w
      simp [MapsTo, continuousMapPath]
    rw [ae_map_iff htr.aemeasurable hposMeas]
    exact Eventually.of_forall tr_nonneg
  have he := hscalar.besq_elapsedExit_le hidx hr
    (Finset.sum_nonneg fun i _ => (x.property.1 i).le) hxy T hs hp
  change _ * (P.map tr) b ≤ _ at he
  rw [Measure.map_apply htr hb] at he
  refine (mul_le_mul_of_nonneg_left (measure_mono ?_) (by positivity)).trans he
  intro w hw
  obtain ⟨t, ht, hwt⟩ := hw
  refine ⟨t, ht, hwt.trans ?_⟩
  change dist (w t).val 0 ≤ dist (∑ i, (w t).val i) 0
  rw [dist_zero_right, Real.dist_eq, sub_zero,
    abs_of_nonneg (tr_nonneg w t), pi_norm_le_iff_of_nonneg (tr_nonneg w t)]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg ((w t).property.1 i).le]
  exact Finset.single_le_sum (fun j _ => ((w t).property.1 j).le) (Finset.mem_univ i)


/-- The scalar hitting bound vanishes uniformly as start and horizon approach zero. -/
theorem exists_besq_small_exit_parameters {ν y δ : ℝ}
    (hν : 0 ≤ ν) (hy : 0 < y) (hδ : 0 < δ) :
    ∃ rate r : ℝ, 0 < rate ∧ 0 < r ∧ r ≤ y ∧ ∃ T : Time, 0 < T ∧
        ∀ x : ℝ, 0 ≤ x → x < r →
          besselPhi ν rate x / besselPhi ν rate y ≤ δ * Real.exp (-rate * (T:ℝ)) := by
  let φ₀ := besselPhi ν 0 0
  have hφ₀ : 0 < φ₀ := besselPhi_pos hν le_rfl le_rfl
  let d := (2:ℝ)^(2+ν) * Real.Gamma (ν+2)
  have hd : 0 < d := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.Gamma_pos_of_pos (by linarith))
  let rate := 4 * φ₀ * d / (δ * (2*y))
  have hrate : 0 < rate := by positivity
  have hy_large : 4*φ₀/δ ≤ besselPhi ν rate y := by
    have hterm := (summable_besselSeries hν (2*rate*y)).le_tsum 1 (by
      intro m _
      exact div_nonneg (pow_nonneg (by positivity) _) (mul_nonneg
        (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
        (Real.Gamma_pos_of_pos (by positivity : 0 < (m:ℝ)+ν+1)).le))
    change _ ≤ ∑' m : ℕ, _
    convert hterm using 1
    simp only [Nat.cast_one, pow_one, Nat.factorial_one, mul_one]
    change 4*φ₀/δ = 2*rate*y / ((2:ℝ)^(2+ν) * Real.Gamma (1+ν+1))
    rw [show (1:ℝ)+ν+1=ν+2 by ring]
    change 4*φ₀/δ = 2*rate*y/d
    dsimp [rate]
    field_simp [hδ.ne', hy.ne', hd.ne']
  have h0 : besselPhi ν rate 0 = φ₀ := by
    simp only [φ₀, besselPhi_zero_start]
  obtain ⟨r₀, hr₀, hnear⟩ := (Metric.continuousAt_iff.mp
    (contDiff_besselPhi hν rate).continuous.continuousAt) φ₀ hφ₀
  let a := Real.log 2 / (2*rate)
  have ha : 0 < a := div_pos (Real.log_pos (by norm_num)) (by positivity)
  let T : Time := Real.toNNReal a
  have hT : 0 < T := Real.toNNReal_pos.mpr ha
  have hTd : -Real.log 2 ≤ -rate * (T:ℝ) := by
    rw [Real.coe_toNNReal a ha.le]
    have haEq : rate * a = Real.log 2 / 2 := by
      dsimp [a]
      field_simp [hrate.ne']
    rw [neg_mul, haEq]
    linarith only [Real.log_pos (show (1:ℝ) < 2 by norm_num)]
  have hv : (1:ℝ)/2 ≤ Real.exp (-rate*(T:ℝ)) := by
    rw [← Real.exp_log (show (0:ℝ) < 2 by norm_num), one_div, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr hTd
  refine ⟨rate, min r₀ y, hrate, lt_min hr₀ hy, min_le_right _ _, T, hT, ?_⟩
  intro x hx hxr
  have hnear' := hnear (show dist x 0 < r₀ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx]
    exact hxr.trans_le (min_le_left _ _))
  rw [h0, Real.dist_eq] at hnear'
  have hUpper : besselPhi ν rate x ≤ 2*φ₀ := by
    have := le_abs_self (besselPhi ν rate x - φ₀)
    linarith
  have hyP := besselPhi_pos hν hrate.le hy.le
  apply (div_le_iff₀ hyP).mpr
  have h1 := mul_le_mul_of_nonneg_left hv hδ.le
  have h2 := mul_le_mul_of_nonneg_right h1 hyP.le
  have h3 := mul_le_mul_of_nonneg_left hy_large (show 0 ≤ δ*(1/2) by positivity)
  have hcalc : δ*(1/2)*(4*φ₀/δ) = 2*φ₀ := by field_simp [hδ.ne']; ring
  exact hUpper.trans (hcalc.ge.trans (h3.trans h2))


/-- The central chamber laws have a uniform small-time row exit bound
for strict starts near zero. -/
theorem exists_besqVandermonde_uniform_small_exit {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (hn : 0 < n) {ν y δ : ℝ}
    (hν : 0 ≤ ν) (hy : 0 < y) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∃ T : Time, 0 < T ∧
      ∀ (x : Chamber n) (S : BesqKilledPathSource (Ω := Ω) n ν x)
        (P : Measure C(Time, Chamber n)),
        ‖x.val‖ < r →
        HasMarkovLaw P (fun t (w : C(Time, Chamber n)) => w t) (S.doobSemigroup hν) →
        (∀ᵐ w ∂P, w 0 = x) →
        P (elapsedExit (⟨Subtype.val, continuous_subtype_val⟩ : C(Chamber n,Row n)) 0 y T)
          ≤ ENNReal.ofReal δ := by
  let idx := (n:ℝ)*(ν+n)-1
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hidx : 0 ≤ idx := by dsimp [idx]; nlinarith only [hn₁,hν]
  obtain ⟨rate,R,hrate,hR,hRy,T,hT,hsmall⟩ :=
    exists_besq_small_exit_parameters hidx hy hδ
  refine ⟨R/n, div_pos hR hn₀, T, hT, ?_⟩
  intro x S P hx hMarkov hstart
  have htr : ∑ i, x.val i < R := by
    calc
      ∑ i, x.val i ≤ ∑ _i : Fin n, ‖x.val‖ := by
        apply Finset.sum_le_sum
        intro i _
        exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x.val i)
      _ = (n:ℝ)*‖x.val‖ := by simp
      _ < R := by simpa only [mul_comm (n:ℝ)] using (lt_div_iff₀ hn₀).mp hx
  have h := hMarkov.besqVandermonde_elapsedExit_le hn hν S hstart hrate (htr.le.trans hRy) T
  have he := ENNReal.ofReal_le_ofReal
    (hsmall _ (Finset.sum_nonneg fun i _ => (x.property.1 i).le) htr)
  have hprod := h.trans he
  rw [ENNReal.ofReal_mul hδ.le, mul_comm (ENNReal.ofReal δ)] at hprod
  let v := ENNReal.ofReal (Real.exp (-rate*(T:ℝ)))
  have hv : v ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have heCancel := mul_le_mul_of_nonneg_left hprod (show 0 ≤ v⁻¹ from zero_le)
  change v⁻¹ * (v*_) ≤ v⁻¹ * (v*_) at heCancel
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hv ENNReal.ofReal_ne_top, one_mul] using heCancel

end MatrixBMDrift
