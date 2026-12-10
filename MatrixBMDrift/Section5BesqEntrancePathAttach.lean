module

public import MatrixBMDrift.Section5BesqEntranceCollapse
public import InterlacingDiffusions.Stochastic.PositiveTimePositionKernel
public import InterlacingDiffusions.Stochastic.PositiveTimeAttachZero
public import InterlacingDiffusions.Stochastic.PositiveTimeRestartExit
public import InterlacingDiffusions.Reflection.InitialContactRegulatorsLimit

/-! Attach zero to an actual continuous positive-time half-array law.
No existence of a full-array punctured path kernel is inferred from its
one-time Gibbs marginals. Every path law in the hypotheses is literal. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.PositiveTimePathLaw
namespace MatrixBMDrift

/-- The largest top-row entry controls the norm of every genuine particle
coordinate, with the original dependent-width half-array carrier. -/
theorem norm_halfArray_le_topRight {n : ℕ} (hn : 0 < n)
    {x : HalfArray n} (hx : InHalfArray x) :
    ‖x‖ ≤ topRow hn x ⟨n-1,by omega⟩ := by
  apply (norm_halfArray_le_norm_topRow hn hx).trans
  have htop := topRow_mem_positiveChamber hn hx.1
  apply (pi_norm_le_iff_of_nonneg ((htop.1 ⟨n-1,by omega⟩).le)).mpr
  intro i
  rw [Real.norm_eq_abs,abs_of_pos (htop.1 i)]
  exact htop.2.monotone (show i ≤ ⟨n-1,by omega⟩ from by
    change i.val ≤ n-1
    have := i.isLt
    omega)

/-- Almost-sure collapse of the maximal top coordinate forces collapse
of the complete positive-time interlacing array, in its original norm. -/
theorem ae_tendsto_halfArray_zero_of_topRight {n : ℕ} (hn : 0 < n)
    (ν : Measure C(PositiveTime,HalfArray n))
    (hArray : ∀ᵐ p ∂ν, ∀ t : PositiveTime, InHalfArray (p t))
    (hTop : ∀ᵐ p ∂ν, Tendsto (fun t : PositiveTime =>
      topRow hn (p t) ⟨n-1,by omega⟩) zeroGerm (𝓝 0)) :
    ∀ᵐ (p : C(PositiveTime,HalfArray n)) ∂ν, Tendsto p zeroGerm (𝓝 (0 : HalfArray n)) := by
  filter_upwards [hArray,hTop] with p hp htop
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun t => norm_halfArray_le_topRight hn (hp t)) htop

/-- An actual conull limit at zero gives a measurable attachment on the
same positive-time path sample space. The original array is retained at
every positive time simultaneously, and its whole punctured law is recovered. -/
theorem exists_halfArray_attachZero_of_ae_limit {n : ℕ}
    (ν : Measure C(PositiveTime,HalfArray n))
    (hLim : ∀ᵐ (p : C(PositiveTime,HalfArray n)) ∂ν, Tendsto p zeroGerm (𝓝 (0 : HalfArray n))) :
    ∃ F : C(PositiveTime,HalfArray n) → C(Time,HalfArray n), Measurable F ∧
      (∀ p, F p 0 = 0) ∧
      (∀ᵐ p ∂ν, ∀ t : PositiveTime, F p t.val = p t) ∧
      (ν.map F).map PositiveTimePathLaw.puncture = ν ∧
      (∀ t : PositiveTime,
        (ν.map F).map (fun q : C(Time,HalfArray n) => q t.val) =
          ν.map (fun p : C(PositiveTime,HalfArray n) => p t)) := by
  obtain ⟨F,hF,hZero,hPuncture⟩ := exists_measurable_attach_zero ν (fun _ => 0) measurable_const hLim
  have hPos : ∀ᵐ p ∂ν, ∀ t : PositiveTime, F p t.val = p t := by
    filter_upwards [hPuncture] with p hp t
    exact congrArg (fun q : C(PositiveTime,HalfArray n) => q t) hp
  refine ⟨F,hF,hZero,hPos,?_,?_⟩
  · rw [Measure.map_map measurable_puncture hF]
    exact (Measure.map_congr hPuncture).trans Measure.map_id
  · intro t
    rw [Measure.map_map (ContinuousMap.measurable_eval t.val) hF]
    exact Measure.map_congr (hPos.mono fun _ h => h t)

/-- Exact full-array attachment from the maximal top coordinate's limit.
The resulting all-time law starts at the literal zero array and retains
all original strict positive-time arrays and all positive-time laws. -/
theorem exists_halfArray_attachZero_of_topRight {n : ℕ} (hn : 0 < n)
    (ν : Measure C(PositiveTime,HalfArray n))
    (hArray : ∀ᵐ p ∂ν, ∀ t : PositiveTime, InHalfArray (p t))
    (hTop : ∀ᵐ p ∂ν, Tendsto (fun t : PositiveTime =>
      topRow hn (p t) ⟨n-1,by omega⟩) zeroGerm (𝓝 0)) :
    ∃ F : C(PositiveTime,HalfArray n) → C(Time,HalfArray n), Measurable F ∧
      (∀ p, F p 0 = 0) ∧
      (∀ᵐ p ∂ν, ∀ t : PositiveTime, F p t.val = p t) ∧
      (ν.map F).map PositiveTimePathLaw.puncture = ν ∧
      (∀ t : PositiveTime,
        (ν.map F).map (fun q : C(Time,HalfArray n) => q t.val) =
          ν.map (fun p : C(PositiveTime,HalfArray n) => p t)) ∧
      (∀ᵐ q ∂ν.map F, q 0 = 0 ∧ ∀ t : PositiveTime, InHalfArray (q t.val)) := by
  obtain ⟨F,hF,hZero,hPos,hPuncture,hMarginal⟩ := exists_halfArray_attachZero_of_ae_limit ν
    (ae_tendsto_halfArray_zero_of_topRight hn ν hArray hTop)
  refine ⟨F,hF,hZero,hPos,hPuncture,hMarginal,?_⟩
  have hArraysQ : ∀ᵐ q ∂ν.map F, ∀ t : PositiveTime, InHalfArray (q t.val) := by
    have hh : ∀ᵐ p ∂(ν.map F).map PositiveTimePathLaw.puncture,
        ∀ t : PositiveTime, InHalfArray (p t) := by
      rw [hPuncture]
      exact hArray
    exact ae_of_ae_map measurable_puncture.aemeasurable hh
  have hZeroQ : ∀ᵐ q ∂ν.map F, q 0 = 0 := by
    apply (ae_map_iff hF.aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)).mpr
    exact Filter.Eventually.of_forall hZero
  exact hZeroQ.and hArraysQ

/-- Exact recovery of the punctured law preserves every measurable
positive-time path observable, including arbitrary finite grids of full arrays. -/
theorem halfArray_attachZero_positive_observable_law {n : ℕ}
    (ν : Measure C(PositiveTime,HalfArray n))
    (F : C(PositiveTime,HalfArray n) → C(Time,HalfArray n))
    (hPuncture : (ν.map F).map PositiveTimePathLaw.puncture = ν)
    {A : Type*} [MeasurableSpace A]
    (H : C(PositiveTime,HalfArray n) → A) (hH : Measurable H) :
    (ν.map F).map (H ∘ PositiveTimePathLaw.puncture) = ν.map H := by
  rw [← Measure.map_map hH measurable_puncture,hPuncture]

/-- A probability on actual positive-time half-array paths stays a
probability after its measurable attachment. -/
theorem halfArray_attachZero_probability {n : ℕ}
    (ν : Measure C(PositiveTime,HalfArray n)) [IsProbabilityMeasure ν]
    {F : C(PositiveTime,HalfArray n) → C(Time,HalfArray n)} (hF : Measurable F) :
    IsProbabilityMeasure (ν.map F) :=
  (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance

/-- Consumer of genuine restart kernels and the proved weak Gibbs
collapse. Once an actual punctured full-array law and its exact restart
mixtures are supplied, uniform strict-start exit control gives its a.s.
zero limit. This theorem does not construct or assume existence of a
kernel for arbitrary-width arrays behind an existential conclusion. -/
theorem ae_tendsto_halfArray_zero_of_besqGibbs_kernel_exit
    {S : Type*} [MeasurableSpace S] {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (P : Measure C(PositiveTime,HalfArray n))
    (κ : Kernel S C(Time,HalfArray n)) [IsMarkovKernel κ]
    (η : Time → Measure S) (hη : ∀ t > 0, IsProbabilityMeasure (η t))
    (start : S → HalfArray n) (hStart : Measurable start)
    (hMarginal : ∀ t > 0,
      (besqZeroEntranceGibbsProbability hn δ hδ μ hμ t : Measure (HalfArray n)) =
        (η t).map start)
    (hExit : ∀ ε > 0, ∀ d : ℝ≥0∞, 0 < d →
      ∃ r : ℝ, 0 < r ∧ ∃ T : Time, 0 < T ∧
        ∀ q : S, dist (start q) 0 < r →
          κ q (elapsedExit (ContinuousMap.id (HalfArray n)) 0 ε T) ≤ d)
    (hTail : ∀ j, P.map (PositiveTimePathLaw.restrict
        ⟨InterlacingDiffusions.Reflection.initialContactTime j,
          InterlacingDiffusions.Reflection.initialContactTime_pos j⟩) =
        (η (InterlacingDiffusions.Reflection.initialContactTime j)).bind κ) :
    ∀ᵐ (p : C(PositiveTime,HalfArray n)) ∂P, Tendsto p zeroGerm (𝓝 (0 : HalfArray n)) := by
  exact ae_tendsto_zero_of_weak_concentration_and_kernel_exit P κ η hη start hStart
    (ContinuousMap.id (HalfArray n)) 0 (besqZeroEntranceGibbsProbability hn δ hδ μ hμ)
    hMarginal (tendsto_besqZeroEntranceGibbsProbability_zero hn δ hδ μ hμ) hExit
    InterlacingDiffusions.Reflection.initialContactTime
    InterlacingDiffusions.Reflection.initialContactTime_antitone
    InterlacingDiffusions.Reflection.initialContactTime_pos
    InterlacingDiffusions.Reflection.initialContactTime_tendsto hTail

end MatrixBMDrift
