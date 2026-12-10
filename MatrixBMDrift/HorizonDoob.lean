module

public import MatrixBMDrift.MarkovHistory
public import InterlacingDiffusions.Kernel.HTransform
import MatrixBMDrift.GaussianTilt
import InterlacingDiffusions.Kernel.KilledDoobTransition

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace MatrixBMDrift

private theorem horizon_terminal_restrict_eq {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω)
    (X Y : Time → Ω → E) (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (h : E → ℝ≥0∞) (hh : Measurable h) {s T : Time} (hsT : s ≤ T)
    (hT : P.map (fun ω (u : Iic T) => Y u ω) =
      (P.map (fun ω (u : Iic T) => X u ω)).withDensity (fun w => h (w ⟨T, le_rfl⟩)))
    {A : Set (Iic s → E)} (hA : MeasurableSet A) :
    (P.restrict ((fun ω (u : Iic s) => Y u ω) ⁻¹' A)).map (Y T) =
      ((P.restrict ((fun ω (u : Iic s) => X u ω) ⁻¹' A)).map (X T)).withDensity h := by
  let x (ω : Ω) (u : Iic T) := X u ω
  let y (ω : Ω) (u : Iic T) := Y u ω
  let e (w : Iic T → E) := w ⟨T, le_rfl⟩
  let trunc (w : Iic T → E) (u : Iic s) := w ⟨u.val, u.property.trans hsT⟩
  let U := trunc ⁻¹' A
  have hx : Measurable x := Measurable.of_eval fun u => hX u
  have hy : Measurable y := Measurable.of_eval fun u => hY u
  have he : Measurable e := measurable_pi_apply _
  have hp : Measurable trunc := Measurable.of_eval fun u => measurable_pi_apply _
  have hU : MeasurableSet U := hp hA
  have hYr : (P.restrict (y ⁻¹' U)).map (Y T) = ((P.map y).restrict U).map e := by
    rw [Measure.restrict_map hy hU, Measure.map_map he hy]
    rfl
  have hXr : (P.restrict (x ⁻¹' U)).map (X T) = ((P.map x).restrict U).map e := by
    rw [Measure.restrict_map hx hU, Measure.map_map he hx]
    rfl
  change (P.restrict (y ⁻¹' U)).map (Y T) =
    ((P.restrict (x ⁻¹' U)).map (X T)).withDensity h
  rw [hYr, hXr]
  change P.map y = (P.map x).withDensity (fun w => h (e w)) at hT
  rw [hT, restrict_withDensity hU, map_withDensity_comp _ e he h hh]

/-- A terminal likelihood on every finite horizon transfers a Markov law to
the eigenfunction Doob transform. The proof tests against the full natural
history at the preceding time. -/
theorem hasMarkovLaw_of_horizon_doob {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} {X Y : Time → Ω → E}
    {K Q : MarkovSemigroup E} (hX : HasMarkovLaw P X K)
    (hY : ∀ t, Measurable (Y t)) (h : E → ℝ≥0∞) (hh : Measurable h)
    (hpos : ∀ x, 0 < h x ∧ h x < ∞) (c : Time → ℝ≥0∞)
    (hc : ∀ t, 0 < c t ∧ c t < ∞) (hcAdd : ∀ s t, c (s+t) = c t * c s)
    (hQ : ∀ t, let _ := K.isMarkov t
      Q.kernel t = InterlacingDiffusions.hTransform (K.kernel t) (c t) h)
    (hHorizon : ∀ T, P.map (fun ω (u : Iic T) => Y u ω) =
      (P.map (fun ω (u : Iic T) => X u ω)).withDensity
        (fun w => (c T)⁻¹ * h (w ⟨T, le_rfl⟩))) :
    HasMarkovLaw P Y Q := by
  let (t : Time) : IsMarkovKernel (K.kernel t) := K.isMarkov t
  refine ⟨hX.1, hY, ?_⟩
  intro s t A D hA hD
  rw [naturalPast_eq_comap_restriction Y s] at hA
  obtain ⟨U, hU, rfl⟩ := hA
  let A_X := (fun ω (u : Iic s) => X u ω) ⁻¹' U
  let A_Y := (fun ω (u : Iic s) => Y u ω) ⁻¹' U
  have hA_X : MeasurableSet[naturalPast X s] A_X := by
    rw [naturalPast_eq_comap_restriction X s]
    exact ⟨U, hU, rfl⟩
  have hprev := horizon_terminal_restrict_eq P X Y hX.2.1 hY (fun y => (c s)⁻¹ * h y)
    (measurable_const.mul hh) (le_rfl : s ≤ s) (hHorizon s) hU
  have hnext := horizon_terminal_restrict_eq P X Y hX.2.1 hY
    (fun y => (c (s+t))⁻¹ * h y) (measurable_const.mul hh) (le_self_add : s ≤ s+t)
    (hHorizon (s+t)) hU
  have hdecay : (c (s+t))⁻¹ = (c s)⁻¹ * (c t)⁻¹ := by
    rw [hcAdd, ENNReal.mul_inv (Or.inl (hc t).1.ne') (Or.inl (hc t).2.ne), mul_comm]
  have hbind := hX.restrict_map_eq_bind (le_self_add : s ≤ s+t) A_X hA_X
  rw [add_tsub_cancel_left] at hbind
  have hprop : ((P.restrict A_Y).map (Y (s+t))) =
      ((P.restrict A_Y).map (Y s)).bind (Q.kernel t) := by
    rw [hnext, hprev, hQ, hdecay, hbind]
    exact InterlacingDiffusions.withDensity_bind_eq_bind_hTransform_of_positive
      ((P.restrict A_X).map (X s)) (K.kernel t) hh hpos (c t) (c s)⁻¹
  have hm := congrArg (fun μ : Measure E => μ D) hprop
  rw [Measure.map_apply (hY (s+t)) hD, Measure.restrict_apply (hY (s+t) hD),
    Measure.bind_apply hD (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hD) (hY s)] at hm
  simpa only [inter_comm] using hm

end MatrixBMDrift
