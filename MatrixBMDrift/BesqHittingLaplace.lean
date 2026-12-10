module

public import MatrixBMDrift.WideBesqSemigroup
public import MatrixBMDrift.DiffusionMartingaleCutoffs
public import LaguerreEvolution.Internal.ClosedExitStoppingApproximation

/-! # Discounted Bessel eigenfunction martingales and upper hitting times

The ordinary BESQ path law in these results has the actual checked
`besqMarkovSemigroup`; no eigenfunction martingale is postulated.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace MatrixBMDrift
noncomputable section

/-- The discounted increasing eigenfunction process for ordinary BESQ. -/
def besqEigenfunctionProcess (ν rate : ℝ) (t : Time) (w : RealPath) : ℝ :=
  Real.exp (-rate * (t : ℝ)) * besselPhi ν rate (w.val t)

private theorem setLIntegral_transition {P : Measure RealPath} {Q : MarkovSemigroup ℝ}
    (h : HasMarkovLaw P (fun t (w : RealPath) => w.val t) Q) {s t : Time} (hst : s ≤ t)
    (A : Set RealPath) (hA : MeasurableSet[diffusionPathHistory s] A)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w in A, f (w.val t) ∂P) =
      ∫⁻ w in A, (∫⁻ y, f y ∂Q.kernel (t-s) (w.val s)) ∂P := by
  let _ := Q.isMarkov (t-s)
  rw [← lintegral_map hf (h.2.1 t), h.restrict_map_eq_bind hst A hA,
    Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable,
    lintegral_map hf.lintegral_kernel (h.2.1 s)]

private theorem besqEigenfunction_discount_cancel (rate v : ℝ) (t : Time) :
    ENNReal.ofReal (Real.exp (-rate * (t : ℝ))) *
      ENNReal.ofReal (Real.exp (rate * (t : ℝ)) * v) = ENNReal.ofReal v := by
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← mul_assoc, ← Real.exp_add]
  simp

/-- The actual ordinary BESQ semigroup supplies the discounted eigenfunction
mean at every deterministic time. -/
theorem HasMarkovLaw.lintegral_besqEigenfunctionProcess
    {P : Measure RealPath} {ν rate x : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate) (hx : 0 ≤ x)
    (h : HasMarkovLaw P (fun t (w : RealPath) => w.val t) (besqMarkovSemigroup ν hν))
    (hstart : ∀ᵐ w ∂P, w.val 0 = x) (t : Time) :
    (∫⁻ w, ENNReal.ofReal (besqEigenfunctionProcess ν rate t w) ∂P) =
      ENNReal.ofReal (besselPhi ν rate x) := by
  have hf := (contDiff_besselPhi hν rate).continuous.measurable.ennreal_ofReal
  simp_rw [besqEigenfunctionProcess, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_map hf (h.2.1 t), h.map_eq_kernel hstart t,
    lintegral_besqMarkovSemigroup_besselPhi hν hrate hx t]
  exact besqEigenfunction_discount_cancel rate _ t

/-- Exact natural-history eigenfunction martingale identity. -/
theorem HasMarkovLaw.besqEigenfunctionProcess_setLIntegral
    {P : Measure RealPath} {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate)
    (h : HasMarkovLaw P (fun t (w : RealPath) => w.val t) (besqMarkovSemigroup ν hν))
    (hpos : ∀ᵐ w ∂P, ∀ t, 0 ≤ w.val t)
    {s t : Time} (hst : s ≤ t) (A : Set RealPath)
    (hA : MeasurableSet[diffusionPathHistory s] A) :
    (∫⁻ w in A, ENNReal.ofReal (besqEigenfunctionProcess ν rate t w) ∂P) =
      ∫⁻ w in A, ENNReal.ofReal (besqEigenfunctionProcess ν rate s w) ∂P := by
  have hf := (contDiff_besselPhi hν rate).continuous.measurable.ennreal_ofReal
  simp_rw [besqEigenfunctionProcess, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    setLIntegral_transition h hst A hA hf, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hpos] with w hw
  rw [lintegral_besqMarkovSemigroup_besselPhi hν hrate (hw s) (t-s)]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← mul_assoc, ← Real.exp_add,
    NNReal.coe_sub hst]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [show -rate * (t : ℝ) + rate * ((t : ℝ) - (s : ℝ)) = -rate * (s : ℝ) by ring]

/-- The discounted Bessel eigenfunction is a true continuous martingale for
an actual continuous nonnegative ordinary BESQ law started at x. -/
theorem HasMarkovLaw.besqEigenfunctionProcess_martingale
    {P : Measure RealPath} {ν rate x : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate) (hx : 0 ≤ x)
    (h : HasMarkovLaw P (fun t (w : RealPath) => w.val t) (besqMarkovSemigroup ν hν))
    (hstart : ∀ᵐ w ∂P, w.val 0 = x) (hpos : ∀ᵐ w ∂P, ∀ t, 0 ≤ w.val t) :
    Martingale (besqEigenfunctionProcess ν rate) diffusionPathHistory P := by
  let _ := h.1
  have hm (t : Time) : StronglyMeasurable[diffusionPathHistory t] (besqEigenfunctionProcess ν rate t) := by
    apply Measurable.stronglyMeasurable
    exact measurable_const.mul ((contDiff_besselPhi hν rate).continuous.measurable.comp
      (measurable_naturalPast (fun t (w : RealPath) => w.val t) le_rfl))
  have hnonneg (t : Time) : 0 ≤ᵐ[P] besqEigenfunctionProcess ν rate t :=
    hpos.mono fun w hw => mul_nonneg (Real.exp_nonneg _) (besselPhi_pos hν hrate (hw t)).le
  have hi (t : Time) : Integrable (besqEigenfunctionProcess ν rate t) P := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      ((hm t).mono (diffusionPathHistory.le t)).aestronglyMeasurable (hnonneg t)).1
    rw [h.lintegral_besqEigenfunctionProcess hν hrate hx hstart t]
    exact ENNReal.ofReal_ne_top
  have hreal {s t : Time} (hst : s ≤ t) (A : Set RealPath)
      (hA : MeasurableSet[diffusionPathHistory s] A) :
      (∫ w in A, besqEigenfunctionProcess ν rate t w ∂P) =
        ∫ w in A, besqEigenfunctionProcess ν rate s w ∂P := by
    have heq := h.besqEigenfunctionProcess_setLIntegral hν hrate hpos hst A hA
    rw [← ofReal_integral_eq_lintegral_ofReal (hi t).integrableOn (ae_restrict_of_ae (hnonneg t)),
      ← ofReal_integral_eq_lintegral_ofReal (hi s).integrableOn (ae_restrict_of_ae (hnonneg s))] at heq
    have ht0 := integral_nonneg_of_ae (ae_restrict_of_ae (hnonneg t) (s := A))
    have hs0 := integral_nonneg_of_ae (ae_restrict_of_ae (hnonneg s) (s := A))
    simpa only [ENNReal.toReal_ofReal ht0, ENNReal.toReal_ofReal hs0] using congrArg ENNReal.toReal heq

  refine ⟨hm, ?_⟩
  intro s t hst
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (diffusionPathHistory.le s) (hi t)
  · intro A _ _
    exact (hi s).integrableOn
  · intro A hA _
    exact (hreal hst A hA).symm
  · exact (hm s).aestronglyMeasurable


/-- The literal bounded first closed upper-barrier exit, with the terminal
horizon included when the path never reaches the barrier. -/
def besqBoundedUpperHittingTime (y : ℝ) (T : Time) (w : RealPath) : Time :=
  LaguerreGeneral.Internal.boundedClosedExitTime (fun t (w : RealPath) => y - w.val t) T w

/-- Bounded optional sampling of the produced Bessel eigenfunction
martingale at its actual raw upper-barrier exit. No stopping-time or
random-time integrability hypothesis is assumed. -/
theorem HasMarkovLaw.besqEigenfunctionProcess_boundedUpperHitting_mean
    {P : Measure RealPath} {ν rate x : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate) (hx : 0 ≤ x)
    (h : HasMarkovLaw P (fun t (w : RealPath) => w.val t) (besqMarkovSemigroup ν hν))
    (hstart : ∀ᵐ w ∂P, w.val 0 = x) (hpos : ∀ᵐ w ∂P, ∀ t, 0 ≤ w.val t)
    (y : ℝ) (T : Time) :
    Integrable (fun w => besqEigenfunctionProcess ν rate (besqBoundedUpperHittingTime y T w) w) P ∧
      (∫ w, besqEigenfunctionProcess ν rate (besqBoundedUpperHittingTime y T w) w ∂P) =
        besselPhi ν rate x := by
  let _ := h.1
  have hM := h.besqEigenfunctionProcess_martingale hν hrate hx hstart hpos
  have ha : StronglyAdapted diffusionPathHistory (fun t (w : RealPath) => y - w.val t) := by
    intro t
    exact (measurable_const.sub (measurable_naturalPast (fun t (w : RealPath) => w.val t) le_rfl)).stronglyMeasurable
  have hc : ∀ᵐ w ∂P, Continuous (fun t => y - w.val t) :=
    Eventually.of_forall fun w => continuous_const.sub w.property
  have hMc : ∀ᵐ w ∂P, Continuous (fun t => besqEigenfunctionProcess ν rate t w) := by
    apply Eventually.of_forall
    intro w
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).mul
      ((contDiff_besselPhi hν rate).continuous.comp w.property)
  obtain ⟨hi, _, he⟩ := LaguerreGeneral.Internal.continuous_martingale_closed_exit_mean
    diffusionPathHistory _ ha hc _ hM hMc T
  refine ⟨hi, he.trans ?_⟩
  calc
    _ = ∫ _ : RealPath, besselPhi ν rate x ∂P := by
      apply integral_congr_ae
      exact hstart.mono fun w hw => by simp [besqEigenfunctionProcess, hw]
    _ = _ := by simp




theorem pointHittingTime_exists_first (w : RealPath) (y : ℝ)
    (hhit : ∃ t : Time, w.val t = y) :
    ∃ a : Time, w.val a = y ∧ pointHittingTime w y = (a : ℝ≥0∞) ∧
      ∀ t : Time, w.val t = y → a ≤ t := by
  let S := {t : Time | w.val t = y}
  have hS : IsClosed S := isClosed_eq w.property continuous_const
  have hne : S.Nonempty := hhit
  have hb : BddBelow S := ⟨0, fun _ _ => bot_le⟩
  let a := sInf S
  have ha : a ∈ S := hS.csInf_mem hne hb
  have hfirst : ∀ t : Time, w.val t = y → a ≤ t := fun t ht => csInf_le hb ht
  refine ⟨a, ha, ?_, hfirst⟩
  apply le_antisymm
  · exact sInf_le ⟨a, rfl, ha⟩
  · apply le_sInf
    rintro u ⟨t, rfl, ht⟩
    exact ENNReal.coe_le_coe.mpr (hfirst t ht)

private theorem upperBarrier_exists_hit_le (w : RealPath) (y : ℝ)
    (hstart : w.val 0 ≤ y) (t : Time) (ht : y ≤ w.val t) :
    ∃ a ∈ Icc (0 : Time) t, w.val a = y := by
  exact (intermediate_value_Icc (bot_le : (0 : Time) ≤ t) w.property.continuousOn) ⟨hstart, ht⟩

/-- Before the first attained upper hit a continuous path starting below y
is strictly below y. -/
theorem lt_upperBarrier_before_first (w : RealPath) (y : ℝ) (hstart : w.val 0 ≤ y)
    (a : Time) (hfirst : ∀ t : Time, w.val t = y → a ≤ t)
    {t : Time} (ht : t < a) : w.val t < y := by
  by_contra! hty
  obtain ⟨s, hs, hsy⟩ := upperBarrier_exists_hit_le w y hstart t hty
  exact (not_le_of_gt ht) ((hfirst s hsy).trans hs.2)

/-- The literal bounded closed exit agrees with the first upper hitting
time truncated at the horizon, whenever the hitting set is nonempty. -/
theorem besqBoundedUpperHittingTime_eq_min (w : RealPath) (y : ℝ)
    (hstart : w.val 0 ≤ y) (a : Time) (ha : w.val a = y)
    (hfirst : ∀ t : Time, w.val t = y → a ≤ t) (T : Time) :
    besqBoundedUpperHittingTime y T w = min a T := by
  unfold besqBoundedUpperHittingTime LaguerreGeneral.Internal.boundedClosedExitTime
  apply le_antisymm
  · apply le_min
    · by_cases haT : a ≤ T
      · exact csInf_le ⟨0, fun _ _ => bot_le⟩ (Or.inl ⟨haT, by simp [ha]⟩)
      · calc
          _ ≤ T := csInf_le ⟨0, fun _ _ => bot_le⟩ (Or.inr (mem_singleton T))
          _ ≤ a := le_of_not_ge haT
    · exact csInf_le ⟨0, fun _ _ => bot_le⟩ (Or.inr (mem_singleton T))
  · apply le_csInf ⟨T, Or.inr (mem_singleton T)⟩
    intro t ht
    rcases ht with ⟨htT, hty⟩ | ht
    · obtain ⟨s, hs, hsy⟩ := upperBarrier_exists_hit_le w y hstart t (by linarith)
      exact (min_le_left _ _).trans ((hfirst s hsy).trans hs.2)
    · exact ht ▸ min_le_right _ _

/-- Without an upper hit the bounded exit is exactly its terminal horizon. -/
theorem besqBoundedUpperHittingTime_eq_horizon (w : RealPath) (y : ℝ)
    (hstart : w.val 0 ≤ y) (hno : ¬∃ t : Time, w.val t = y) (T : Time) :
    besqBoundedUpperHittingTime y T w = T := by
  apply le_antisymm
  · exact LaguerreGeneral.Internal.boundedClosedExitTime_le _ _ _
  · apply le_csInf ⟨T, Or.inr (mem_singleton T)⟩
    intro t ht
    rcases ht with ⟨htT, hty⟩ | ht
    · obtain ⟨s, _, hsy⟩ := upperBarrier_exists_hit_le w y hstart t (by linarith)
      exact (hno ⟨s, hsy⟩).elim
    · exact le_of_eq ht.symm


private theorem upperBarrier_stopped_le (w : RealPath) (y : ℝ)
    (hstart : w.val 0 ≤ y) (T : Time) :
    w.val (besqBoundedUpperHittingTime y T w) ≤ y := by
  by_cases hh : ∃ t : Time, w.val t = y
  · obtain ⟨a, ha, _, hfirst⟩ := pointHittingTime_exists_first w y hh
    rw [besqBoundedUpperHittingTime_eq_min w y hstart a ha hfirst T]
    by_cases haT : a ≤ T
    · rw [min_eq_left haT, ha]
    · rw [min_eq_right (le_of_not_ge haT)]
      exact (lt_upperBarrier_before_first w y hstart a hfirst (lt_of_not_ge haT)).le
  · rw [besqBoundedUpperHittingTime_eq_horizon w y hstart hh T]
    by_contra! hyT
    obtain ⟨a, _, ha⟩ := upperBarrier_exists_hit_le w y hstart T hyT.le
    exact hh ⟨a, ha⟩

/-- The stopped eigenfunction is bounded by its barrier value, uniformly
in the horizon. This is the domination used at infinite time. -/
theorem besqEigenfunctionProcess_boundedUpperHitting_bounds
    {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 < rate) (w : RealPath) (y : ℝ)
    (hstart : w.val 0 ≤ y) (hpos : ∀ t, 0 ≤ w.val t) (T : Time) :
    0 ≤ besqEigenfunctionProcess ν rate (besqBoundedUpperHittingTime y T w) w ∧
      besqEigenfunctionProcess ν rate (besqBoundedUpperHittingTime y T w) w ≤ besselPhi ν rate y := by
  let τ := besqBoundedUpperHittingTime y T w
  have hp : 0 < besselPhi ν rate (w.val τ) := besselPhi_pos hν hrate.le (hpos τ)
  have hpy : besselPhi ν rate (w.val τ) ≤ besselPhi ν rate y :=
    (strictMonoOn_besselPhi hν hrate).monotoneOn (hpos τ)
      ((hpos 0).trans hstart) (upperBarrier_stopped_le w y hstart T)
  have hd : Real.exp (-rate * (τ : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate.le) τ.property)
  exact ⟨mul_nonneg (Real.exp_nonneg _) hp.le,
    (mul_le_mul_of_nonneg_right hd hp.le).trans (by simpa only [one_mul] using hpy)⟩



theorem tendsto_besqEigenfunctionProcess_boundedUpperHitting
    {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 < rate) (w : RealPath) (y : ℝ)
    (hstart : w.val 0 ≤ y) (hpos : ∀ t, 0 ≤ w.val t) :
    Tendsto (fun n : ℕ => besqEigenfunctionProcess ν rate (besqBoundedUpperHittingTime y n w) w)
      atTop (𝓝 ((if pointHittingTime w y = ∞ then 0 else
        Real.exp (-rate * (pointHittingTime w y).toReal)) * besselPhi ν rate y)) := by
  by_cases hh : ∃ t : Time, w.val t = y
  · obtain ⟨a, ha, htime, hfirst⟩ := pointHittingTime_exists_first w y hh
    have hlarge : ∀ᶠ n : ℕ in atTop, a ≤ (n : Time) :=
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : Time)) atTop atTop).eventually_ge_atTop a
    have heq : ∀ᶠ n : ℕ in atTop,
        besqEigenfunctionProcess ν rate (besqBoundedUpperHittingTime y n w) w =
          Real.exp (-rate * (a : ℝ)) * besselPhi ν rate y := by
      filter_upwards [hlarge] with n hn
      rw [besqBoundedUpperHittingTime_eq_min w y hstart a ha hfirst n, min_eq_left hn]
      simp only [besqEigenfunctionProcess, ha]
    rw [htime]
    simp only [ENNReal.coe_ne_top, ite_false, ENNReal.coe_toReal]
    exact tendsto_const_nhds.congr' (heq.mono fun n hn => hn.symm)
  · have htime : pointHittingTime w y = ∞ := by
      unfold pointHittingTime
      have he : {u : ℝ≥0∞ | ∃ t : Time, u = (t : ℝ≥0∞) ∧ w.val t = y} = ∅ := by
        ext u
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
        exact fun t _ ht => hh ⟨t, ht⟩
      rw [he, sInf_empty]
    rw [htime]
    simp only [ite_true, zero_mul]
    have hdecay : Tendsto (fun n : ℕ => Real.exp (-rate * (n : ℝ)) * besselPhi ν rate y) atTop (𝓝 0) := by
      have hn : Tendsto (fun n : ℕ => rate * (n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop hrate
      have hd := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hn).mul_const (besselPhi ν rate y)
      simpa only [Function.comp_def, neg_mul, zero_mul] using hd
    apply squeeze_zero (fun n : ℕ => (besqEigenfunctionProcess_boundedUpperHitting_bounds hν hrate w y hstart hpos n).1)
      (fun n => ?_) hdecay
    rw [besqBoundedUpperHittingTime_eq_horizon w y hstart hh n]
    unfold besqEigenfunctionProcess
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    exact (strictMonoOn_besselPhi hν hrate).monotoneOn (hpos n) ((hpos 0).trans hstart)
      (by rw [← besqBoundedUpperHittingTime_eq_horizon w y hstart hh n]; exact upperBarrier_stopped_le w y hstart n)






theorem HasMarkovLaw.besq_pointHittingTime_laplace
    {P : Measure RealPath} {ν rate x y : ℝ} (hν : 0 ≤ ν) (hrate : 0 < rate)
    (hx : 0 ≤ x) (hxy : x ≤ y)
    (h : HasMarkovLaw P (fun t (w : RealPath) => w.val t) (besqMarkovSemigroup ν hν))
    (hstart : ∀ᵐ w ∂P, w.val 0 = x) (hpos : ∀ᵐ w ∂P, ∀ t, 0 ≤ w.val t) :
    (∫⁻ w, (if pointHittingTime w y = ∞ then 0 else
      ENNReal.ofReal (Real.exp (-rate * (pointHittingTime w y).toReal))) ∂P) =
      ENNReal.ofReal (besselPhi ν rate x / besselPhi ν rate y) := by
  let _ := h.1
  let D : RealPath → ℝ := fun w => if pointHittingTime w y = ∞ then 0 else
    Real.exp (-rate * (pointHittingTime w y).toReal)
  let φ := besselPhi ν rate y
  let Z : ℕ → RealPath → ℝ := fun n w =>
    besqEigenfunctionProcess ν rate (besqBoundedUpperHittingTime y n w) w
  have hφ : 0 < φ := besselPhi_pos hν hrate.le (hx.trans hxy)
  have hD0 (w : RealPath) : 0 ≤ D w := by
    dsimp [D]
    split_ifs <;> positivity
  have hD1 (w : RealPath) : D w ≤ 1 := by
    dsimp [D]
    split_ifs
    · exact zero_le_one
    · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hrate.le) ENNReal.toReal_nonneg)
  have hZi (n : ℕ) : Integrable (Z n) P :=
    (h.besqEigenfunctionProcess_boundedUpperHitting_mean hν hrate.le hx hstart hpos y n).1
  have hZn (n : ℕ) : (∫ w, Z n w ∂P) = besselPhi ν rate x :=
    (h.besqEigenfunctionProcess_boundedUpperHitting_mean hν hrate.le hx hstart hpos y n).2
  have hlim : ∀ᵐ w ∂P, Tendsto (fun n => Z n w) atTop (𝓝 (D w * φ)) := by
    filter_upwards [hstart, hpos] with w hw hp
    exact tendsto_besqEigenfunctionProcess_boundedUpperHitting hν hrate w y (hw ▸ hxy) hp
  have hbound (n : ℕ) : ∀ᵐ w ∂P, ‖Z n w‖ ≤ φ := by
    filter_upwards [hstart, hpos] with w hw hp
    have hb := besqEigenfunctionProcess_boundedUpperHitting_bounds hν hrate w y (hw ▸ hxy) hp n
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2
  have hm : AEStronglyMeasurable (fun w => D w * φ) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hZi n).aestronglyMeasurable) hlim
  have hDi : Integrable D P := by
    have hb : Integrable (fun w => D w * φ) P := by
      apply Integrable.of_bound hm
      exact Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hD0 w) hφ.le)]
        exact (mul_le_mul_of_nonneg_right (hD1 w) hφ.le).trans_eq (one_mul φ)
    have hh := hb.div_const φ
    convert hh using 1
    funext w
    exact (mul_div_cancel_right₀ (D w) hφ.ne').symm
  have hint : (∫ w, D w * φ ∂P) = besselPhi ν rate x := by
    have hl := tendsto_integral_of_dominated_convergence (fun _ : RealPath => φ)
      (fun n => (hZi n).aestronglyMeasurable) (integrable_const φ) hbound hlim
    simp_rw [hZn] at hl
    exact (tendsto_nhds_unique tendsto_const_nhds hl).symm
  have hmean : (∫ w, D w ∂P) = besselPhi ν rate x / φ := by
    rw [integral_mul_const] at hint
    exact (eq_div_iff hφ.ne').2 hint
  calc
    _ = ∫⁻ w, ENNReal.ofReal (D w) ∂P := by
      apply lintegral_congr
      intro w
      dsimp [D]
      split_ifs <;> simp
    _ = ENNReal.ofReal (∫ w, D w ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal hDi (Eventually.of_forall hD0)).symm
    _ = _ := congrArg ENNReal.ofReal hmean

end
end MatrixBMDrift
