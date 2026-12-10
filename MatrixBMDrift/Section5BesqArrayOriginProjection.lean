module

public import MatrixBMDrift.Section5BesqDriftedExitOriginsLaw
public import MatrixBMDrift.Section5BesqEntrancePathAttach

/-! Positive-time top finite-dimensional laws determine the full top
projection and give continuous zero attachment for an interlacing array. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.PositiveTimePathLaw

namespace MatrixBMDrift

/-- The top-row projection as a continuous coordinate map on the array. -/
def topRowContinuousMap {n : ℕ} (hn : 0 < n) : C(HalfArray n, Row n) where
  toFun := topRow hn
  continuous_toFun := continuous_pi fun i =>
    (continuous_apply (Fin.cast (rowWidth_top hn).symm i)).comp (continuous_apply (topLevel hn))

/-- Agreement with the actual origin top semigroup on each positive-time
tail gives the continuous zero attachment of the entire interlacing array. -/
theorem exists_besq_halfArray_attachZero_of_topFiniteLaws
    {n : ℕ} (hn : 0 < n) {ν₀ : ℝ} {μ : ClosedChamber n}
    {S : Set (Row n)} {K : Kernel S C(Time,Row n)} {Q : MarkovSemigroup (Row n)}
    (origin : BesqOriginalOriginPathLaw ν₀ μ S K Q)
    (P : Measure C(PositiveTime,HalfArray n)) [IsProbabilityMeasure P]
    (hArray : ∀ᵐ p ∂P, ∀ t : PositiveTime, InHalfArray (p t))
    (hTop : ∀ a : PositiveTime, HasMarkovFiniteDimensionalLaws (P.map (restrict a))
      (fun t p => topRow hn (p t)) (wideBesqZeroEntranceMeasure ν₀ μ a.val)
      Q.transitionFamily) :
    ∃ F : C(PositiveTime,HalfArray n) → C(Time,HalfArray n), Measurable F ∧
      IsProbabilityMeasure (P.map F) ∧ (∀ p, F p 0 = 0) ∧
      (∀ᵐ p ∂P, ∀ t : PositiveTime, F p t.val = p t) ∧
      (P.map F).map puncture = P ∧
      (∀ᵐ q ∂P.map F, q 0 = 0 ∧ ∀ t : PositiveTime, InHalfArray (q t.val)) ∧
      (P.map F).map (fun q => (topRowContinuousMap hn).comp q) =
        origin.punctured.map origin.attach := by
  let top (p : C(PositiveTime,HalfArray n)) := (topRowContinuousMap hn).comp p
  have htopM : Measurable top := ((topRowContinuousMap hn).continuous_postcomp
    (X := PositiveTime)).measurable
  have htopLaw : P.map top = origin.punctured := by
    let a := InterlacingDiffusions.Reflection.initialContactTime
    let ha := InterlacingDiffusions.Reflection.initialContactTime_pos
    let : IsProbabilityMeasure (P.map top) :=
      (Measure.isProbabilityMeasure_map_iff htopM.aemeasurable).mpr inferInstance
    apply measure_eq_of_restrict_eq a InterlacingDiffusions.Reflection.initialContactTime_tendsto ha
    intro j
    let b : PositiveTime := ⟨a j, ha j⟩
    let topTail (p : C(Time,HalfArray n)) := (topRowContinuousMap hn).comp p
    have htopTailM : Measurable topTail := ((topRowContinuousMap hn).continuous_postcomp
      (X := Time)).measurable
    have hcomm : restrict b ∘ top = topTail ∘ restrict b := rfl
    change (P.map top).map (restrict b) = origin.punctured.map (restrict b)
    rw [Measure.map_map (measurable_restrict b) htopM, hcomm,
      ← Measure.map_map htopTailM (measurable_restrict b)]
    let : IsProbabilityMeasure (P.map (restrict b)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_restrict b).aemeasurable).mpr inferInstance
    let : IsProbabilityMeasure origin.punctured := origin.probability_punctured
    let : IsProbabilityMeasure (origin.punctured.map (restrict b)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_restrict b).aemeasurable).mpr inferInstance
    let : IsProbabilityMeasure ((P.map (restrict b)).map topTail) :=
      (Measure.isProbabilityMeasure_map_iff htopTailM.aemeasurable).mpr inferInstance
    apply ContinuousPathHorizon.measure_eq_of_finite_evaluations_eq
    intro I
    have hEval : Measurable (fun (p : C(Time,Row n)) (i : I) => p i.val) :=
      Measurable.of_eval fun i => ContinuousMap.measurable_eval i.val
    rw [Measure.map_map hEval htopTailM]
    exact ContinuousPathHorizon.map_finite_evaluations_eq_of_markov_finite_laws
      (P.map (restrict b)) (origin.punctured.map (restrict b))
      (fun t p => topRow hn (p t))
      (fun t => (measurable_topRow hn).comp (ContinuousMap.measurable_eval t))
      (fun t p => p t)
      (fun t => ContinuousMap.measurable_eval t) (wideBesqZeroEntranceMeasure ν₀ μ b.val)
      Q.transitionFamily (hTop b) (origin.punctured_finite_laws b) I
  have hLimOrigin : ∀ᵐ (q : C(PositiveTime,Row n)) ∂origin.punctured,
      Tendsto q zeroGerm (𝓝 (0 : Row n)) := by
    filter_upwards [origin.attach_positive] with q hq
    have hce := ((origin.attach q).continuous.continuousAt (x := 0)).tendsto.comp
      (show Tendsto (Subtype.val : PositiveTime → Time) zeroGerm (𝓝 0) from tendsto_comap)
    rw [origin.attach_zero q] at hce
    exact hce.congr hq
  have hLim : ∀ᵐ p ∂P, Tendsto (top p) zeroGerm (𝓝 (0 : Row n)) := by
    rw [← htopLaw] at hLimOrigin
    exact ae_of_ae_map htopM.aemeasurable hLimOrigin
  have hRight : ∀ᵐ p ∂P, Tendsto (fun t : PositiveTime =>
      topRow hn (p t) ⟨n-1,by omega⟩) zeroGerm (𝓝 0) := by
    filter_upwards [hLim] with p hp
    exact ((continuous_apply (⟨n-1,by omega⟩ : Fin n)).continuousAt.tendsto).comp hp
  obtain ⟨F,hF,hZero,hPos,hPuncture,_,hSupport⟩ :=
    exists_halfArray_attachZero_of_topRight hn P hArray hRight
  refine ⟨F,hF,halfArray_attachZero_probability P hF,hZero,hPos,hPuncture,hSupport,?_⟩
  have hTopFull : Measurable (fun q : C(Time,HalfArray n) => (topRowContinuousMap hn).comp q) :=
    ((topRowContinuousMap hn).continuous_postcomp (X := Time)).measurable
  have hPosOrigin : ∀ᵐ p ∂P, ∀ t : PositiveTime, origin.attach (top p) t.val = top p t := by
    have hh := origin.attach_positive
    rw [← htopLaw] at hh
    exact ae_of_ae_map htopM.aemeasurable hh
  rw [Measure.map_map hTopFull hF, ← htopLaw, Measure.map_map origin.measurable_attach htopM]
  apply Measure.map_congr
  filter_upwards [hPos,hPosOrigin] with p hp hpo
  ext t
  by_cases ht : t = 0
  · subst t
    change topRow hn (F p 0) _ = origin.attach (top p) 0 _
    rw [hZero, origin.attach_zero]
    rfl
  · have hτ : 0 < t := pos_iff_ne_zero.mpr ht
    exact congrFun ((congrArg (topRow hn) (hp ⟨t,hτ⟩)).trans (hpo ⟨t,hτ⟩).symm) _

/-- Consistent continuous paths from the positive Gibbs entrance laws fit
together at zero. Their all-time path law retains each full array tail and
the original continuous top law, with exact Gibbs marginals at positive times. -/
theorem exists_besq_halfArray_origin_of_gibbs_tails
    {n : ℕ} (hn : 0 < n) (δ : ℝ) (μ : ClosedChamber n)
    {S : Set (Row n)} {K : Kernel S C(Time,Row n)} {Q : MarkovSemigroup (Row n)}
    (origin : BesqOriginalOriginPathLaw (δ/2-1) μ S K Q)
    (M : PositiveTime → Measure C(Time,HalfArray n))
    (hProb : ∀ a, IsProbabilityMeasure (M a))
    (hCons : ∀ a b : PositiveTime, a.val ≤ b.val →
      (M a).map (shift (b.val-a.val)) = M b)
    (hArray : ∀ a, ∀ᵐ p ∂M a, ∀ t, InHalfArray (p t))
    (hInit : ∀ a : PositiveTime,
      (M a).map (fun p => p 0) = besqZeroEntranceGibbs hn δ μ a.val)
    (hTop : ∀ a : PositiveTime, HasMarkovFiniteDimensionalLaws (M a)
      (fun t p => topRow hn (p t)) (wideBesqZeroEntranceMeasure (δ/2-1) μ a.val)
      Q.transitionFamily) :
    ∃ P : Measure C(Time,HalfArray n), IsProbabilityMeasure P ∧
      (∀ᵐ p ∂P, p 0 = 0 ∧ ∀ t : PositiveTime, InHalfArray (p t.val)) ∧
      (∀ a : PositiveTime, P.map (restrict a ∘ puncture) = M a) ∧
      (∀ a : PositiveTime, P.map (fun p => p a.val) =
        besqZeroEntranceGibbs hn δ μ a.val) ∧
      P.map (fun q => (topRowContinuousMap hn).comp q) = origin.punctured.map origin.attach := by
  let a := InterlacingDiffusions.Reflection.initialContactTime
  let ha := InterlacingDiffusions.Reflection.initialContactTime_pos
  have hAnti := InterlacingDiffusions.Reflection.initialContactTime_antitone
  have hLim := InterlacingDiffusions.Reflection.initialContactTime_tendsto
  let A (j : ℕ) : PositiveTime := ⟨a j, ha j⟩
  let (j : ℕ) : IsProbabilityMeasure (M (A j)) := hProb (A j)
  obtain ⟨P,hP,hPSeq⟩ := exists_measure_of_consistent_tails a hAnti hLim ha (fun j => M (A j))
    (fun m n h => hCons (A n) (A m) (hAnti h))
  let : IsProbabilityMeasure P := hP
  have hTail (b : PositiveTime) : P.map (restrict b) = M b := by
    obtain ⟨j,hj⟩ := exists_restart_lt a hLim b
    have hShift : restrict (E := HalfArray n) b = shift (b.val-a j) ∘ restrict (A j) := by
      funext p
      apply ContinuousMap.ext
      intro t
      apply congrArg p
      apply Subtype.ext
      change b.val+t = a j+(b.val-a j+t)
      rw [← add_assoc, add_tsub_cancel_of_le hj.le]
    rw [hShift, ← Measure.map_map (measurable_shift _) (measurable_restrict _), hPSeq]
    exact hCons (A j) b hj.le
  have hSupport : ∀ᵐ p ∂P, ∀ t : PositiveTime, InHalfArray (p t) := by
    have hp : ∀ᵐ p ∂P, ∀ j, ∀ t, InHalfArray (restrict (A j) p t) := by
      apply ae_all_iff.mpr
      intro j
      exact ae_of_ae_map (measurable_restrict (A j)).aemeasurable (hTail (A j) ▸ hArray (A j))
    filter_upwards [hp] with p hp t
    obtain ⟨j,hj⟩ := exists_restart_lt a hLim t
    have hval : restrict (A j) p (t.val-a j) = p t :=
      congrArg p (Subtype.ext (add_tsub_cancel_of_le hj.le))
    exact hval ▸ hp j (t.val-a j)
  obtain ⟨F,hF,hFP,_,_,hPuncture,hFSupport,hTopLaw⟩ :=
    exists_besq_halfArray_attachZero_of_topFiniteLaws hn origin P hSupport (fun b => hTail b ▸ hTop b)
  have hFTail (b : PositiveTime) : (P.map F).map (restrict b ∘ puncture) = M b := by
    rw [← Measure.map_map (measurable_restrict _) measurable_puncture, hPuncture, hTail]
  refine ⟨P.map F,hFP,hFSupport,hFTail,?_,hTopLaw⟩
  intro b
  have h := hInit b
  rw [← hFTail b, Measure.map_map (ContinuousMap.measurable_eval 0)
    ((measurable_restrict _).comp measurable_puncture)] at h
  simpa only [Function.comp_def, restrict_apply, add_zero, puncture, ContinuousMap.restrict_apply] using h

end MatrixBMDrift
