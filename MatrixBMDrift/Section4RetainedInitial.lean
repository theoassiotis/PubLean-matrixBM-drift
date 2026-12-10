module

public import MatrixBMDrift.BaseKilledKarlinMcGregor
public import MatrixBMDrift.BesqSection4UnequalAutonomy
public import InterlacingDiffusions.Kernel.MarkovInitialLabel

/-! The initial upper label may be retained in the lower history when
the conditional law of that label given the full lower path depends only
on the lower initial state. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions

namespace MatrixBMDrift

/-- Extend the ordinary Markov property to the lower past with an initial
label retained. The reverse conditional law is on the actual path. -/
theorem HasMarkovLaw.retain_initial_label
    {Ω E B : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace B]
    [TopologicalSpace E] [MetrizableSpace E] [SecondCountableTopology E] [BorelSpace E]
    {P : Measure Ω} {X : Time → Ω → E} {Q : MarkovSemigroup E}
    (h : HasMarkovLaw P X Q) (label : Ω → B) (hLabel : Measurable label)
    (K : Kernel E B) [IsMarkovKernel K]
    (hReverse : HasCondDistrib label (fun ω t => X t ω)
      (K.comap (fun w : Time → E => w 0) (measurable_pi_apply _)) P) :
    HasMarkovLawIn P X Q (fun s => naturalPast X s ⊔ MeasurableSpace.comap label inferInstance) := by
  let : IsProbabilityMeasure P := h.1
  have hX := h.2.1
  let hSm := fun t => (hX t).stronglyMeasurable
  have hN : ∀ u, (Filtration.natural X hSm) u = naturalPast X u := by
    intro u
    rw [Filtration.natural_eq_comap, naturalPast_eq_comap_restriction]
  have hNat : HasNaturalMarkovProperty P X hSm Q.transitionFamily := by
    intro s t hst f hf C hC
    exact h.condExp_bounded f hf C hC hst
  let eval (t : Time) (w : Time → E) := w t
  let full (ω : Ω) (t : Time) := X t ω
  have hFull : Measurable full := Measurable.of_eval hX
  have hEval (t : Time) : Measurable (eval t) := measurable_pi_apply t
  refine ⟨h.1, hX, ?_⟩
  intro s t A D hA hD
  let V := Iic s → E
  let past (ω : Ω) (u : Iic s) := X u.val ω
  let read (ω : Ω) : V × B := (past ω, label ω)
  have hp : Measurable past := Measurable.of_eval fun u => hX u.val
  have hr : Measurable read := hp.prodMk hLabel
  let T := X (s+t) ⁻¹' D
  have hT : MeasurableSet T := hX (s+t) hD
  let q (ω : Ω) := Q.kernel t (X s ω) D
  have hq : Measurable q := ((Q.kernel t).measurable_coe hD).comp (hX s)
  let : IsMarkovKernel (Q.kernel t) := Q.isMarkov t
  have hqBound (ω : Ω) : q ω ≤ 1 := prob_le_one
  let : IsFiniteMeasure (P.withDensity q) := isFiniteMeasure_withDensity
    (ne_top_of_le_ne_top ENNReal.one_ne_top (by
      simpa only [lintegral_const, measure_univ, one_mul] using
        (lintegral_mono (μ := P) (f := q) (g := fun _ => (1 : ℝ≥0∞)) hqBound)))
  have hMeasures : (P.restrict T).map read = (P.withDensity q).map read := by
    apply Measure.ext_prod
    intro C L hC hL
    let W := past ⁻¹' C
    have hW : MeasurableSet W := hp hC
    have hnW : MeasurableSet[(Filtration.natural X hSm) s] W := by
      rw [hN, naturalPast_eq_comap_restriction]
      exact ⟨C, hC, rfl⟩
    have hStrip : read ⁻¹' (C ×ˢ L) = W ∩ label ⁻¹' L := rfl
    have hS : MeasurableSet (W ∩ label ⁻¹' L) := hW.inter (hLabel hL)
    have hLaws := natural_markov_future_law_on_initial_label_event P Q.transitionFamily
      full hFull eval hEval label K hReverse hSm hNat s (s+t) le_self_add W hnW L hL
    change (P.restrict (W ∩ label ⁻¹' L)).map (X (s+t)) =
      Q.kernel ((s+t)-s) ∘ₘ ((P.restrict (W ∩ label ⁻¹' L)).map (X s)) at hLaws
    rw [add_tsub_cancel_left] at hLaws
    have ht := congrArg (fun m : Measure E => m D) hLaws
    rw [Measure.map_apply (hX (s+t)) hD, Measure.restrict_apply hT,
      Measure.bind_apply hD (Q.kernel t).aemeasurable,
      lintegral_map ((Q.kernel t).measurable_coe hD) (hX s)] at ht
    rw [Measure.map_apply hr (hC.prod hL), Measure.map_apply hr (hC.prod hL), hStrip,
      Measure.restrict_apply hS, withDensity_apply _ hS, inter_comm]
    exact ht
  change MeasurableSet[naturalPast X s ⊔ MeasurableSpace.comap label inferInstance] A at hA
  rw [naturalPast_sup_label_eq_comap] at hA
  obtain ⟨C, hC, rfl⟩ := hA
  change P (read ⁻¹' C ∩ T) = ∫⁻ ω in read ⁻¹' C, q ω ∂P
  have hEq := congrArg (fun m : Measure (V × B) => m C) hMeasures
  rw [Measure.map_apply hr hC, Measure.map_apply hr hC, Measure.restrict_apply (hr hC),
    withDensity_apply _ (hr hC)] at hEq
  exact hEq

/-- Transport a reverse initial-label law across state reindexing and
retain the reindexed label in the actual lower Markov history. -/
theorem HasMarkovLaw.retain_initial_label_reindexed
    {Ω A B E F : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace E] [MeasurableSpace F]
    [TopologicalSpace E] [MetrizableSpace E] [SecondCountableTopology E] [BorelSpace E]
    {P : Measure Ω} {X : Time → Ω → A} {Q : MarkovSemigroup E}
    (e : A ≃ᵐ E) (g : B ≃ᵐ F)
    (h : HasMarkovLaw P (fun t ω => e (X t ω)) Q)
    (label : Ω → B) (hLabel : Measurable label)
    (K : Kernel A B) [IsMarkovKernel K]
    (hReverse : HasCondDistrib label (fun ω t => X t ω)
      (K.comap (fun w : Time → A => w 0) (measurable_pi_apply _)) P) :
    HasMarkovLawIn P (fun t ω => e (X t ω)) Q
      (fun s => naturalPast (fun t ω => e (X t ω)) s ⊔
        MeasurableSpace.comap (g ∘ label) inferInstance) := by
  let : IsProbabilityMeasure P := h.1
  let pathEquiv := MeasurableEquiv.piCongrRight (fun _ : Time => e)
  let : IsMarkovKernel (K.map g) := Kernel.IsMarkovKernel.map K g.measurable
  let K' := (K.map g).comap e.symm e.symm.measurable
  let : IsMarkovKernel K' := Kernel.IsMarkovKernel.comap _ _
  have hLift := (hReverse.comp_left g.measurable).measurableEquiv_comp_right pathEquiv
  have hKer :
      (((K.comap (fun p : Time → A => p 0) (measurable_pi_apply _)).map g).comap
        pathEquiv.symm pathEquiv.symm.measurable) =
      K'.comap (fun p : Time → E => p 0) (measurable_pi_apply _) := by
    ext x S hS
    simp only [K', Kernel.comap_apply, Kernel.map_apply _ g.measurable]
    rfl
  rw [hKer] at hLift
  exact h.retain_initial_label (g ∘ label) (g.measurable.comp hLabel) K' hLift

end MatrixBMDrift
