module

public import MatrixBMDrift.Section4StrongBesqRowsProjection
public import MatrixBMDrift.Section4CausalVersions
import Mathlib.Tactic

/-! Actual raw causal versions of the positions and both named pushes of
one constructed row. The initial position is retained exactly. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace MatrixBMDrift

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration Time mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {I : Set ℝ} {n : ℕ}
  {w : InterlacingWallIndices ι (Fin (n+1))} {ξ : Ω → ι → ℝ}
  {Y : Time → Ω → Fin (n+1) → ℝ}

private def originalRowPrefix_congr_records
    {X LP UP X' LP' UP' : Time → Ω → ι → ℝ} {r : Ω → Time}
    (Q : MultilevelOriginalRowPrefix P B hB ℱ hBa hind σ b w none none X Y LP UP r)
    (hEq : ∀ᵐ ω ∂P, ∀ t, X' t ω=X t ω ∧ LP' t ω=LP t ω ∧ UP' t ω=UP t ω) :
    MultilevelOriginalRowPrefix P B hB ℱ hBa hind σ b w none none X' Y LP' UP' r := by
  refine {
    lower := Q.lower
    upper := Q.upper
    equation := Q.equation
    readout := ?_
    incidence := ?_
    lower_contact := ?_
    upper_contact := ?_ }
  · filter_upwards [Q.readout,hEq] with ω hq he t ht i
    rw [(he t).1,(he t).2.1,(he t).2.2]
    exact hq t ht i
  · filter_upwards [Q.incidence,hEq] with ω hq he t ht
    rw [(he t).1]
    exact hq t ht
  · intro i
    filter_upwards [Q.lower_contact i,hEq] with ω hq he
    exact hq.mono fun t ht => by rw [(he t).1]; exact ht
  · intro i
    filter_upwards [Q.upper_contact i,hEq] with ω hq he
    exact hq.mono fun t ht => by rw [(he t).1]; exact ht

/-- An original strong row with measurable causal prefix readouts has an
indistinguishable original strong row whose positions and pushes are
literally measurable in its own raw causal past. -/
theorem Section4StrongRow.exists_raw_causal_version_with_initial
    (U : Section4StrongRow P B hB ℱ hBa hind σ b I w ξ Y)
    (ζ : Ω → ι → ℝ) (hζ : Measurable[ℱ 0] ζ) (hζEq : ζ =ᵐ[P] U.path 0)
    (hYA : StronglyAdapted ℱ Y)
    (hReads : HasOriginalReflectedRowReadouts P ξ B U.path U.lowerPush U.upperPush Y) :
    ∃ V : Section4StrongRow P B hB ℱ hBa hind σ b I w ξ Y,
      V.path 0=ζ ∧
      (∀ ω i, V.lowerPush 0 ω i=0 ∧ V.upperPush 0 ω i=0) ∧
      (∀ᵐ ω ∂P, ∀ t, V.path t ω=U.path t ω ∧
        V.lowerPush t ω=U.lowerPush t ω ∧ V.upperPush t ω=U.upperPush t ω) ∧
      ∀ t,
        let F := naturalPast Y t ⊔ naturalPast (reflectedRowDriver B) t ⊔
          MeasurableSpace.comap (V.path 0) inferInstance
        Measurable[F] (V.path t) ∧ Measurable[F] (V.lowerPush t) ∧ Measurable[F] (V.upperPush t) := by
  classical
  let W := reflectedRowDriver B
  have hW (t : Time) : Measurable[ℱ t] (W t) := by
    let : MeasurableSpace Ω := ℱ t
    exact Measurable.of_eval fun i => (hBa i t).measurable
  have hY (t : Time) : Measurable[ℱ t] (Y t) := (hYA t).measurable
  let H := reflectedRowHistoryFiltration ℱ ζ W Y hζ hW hY
  have hH : H ≤ ℱ := reflectedRowHistoryFiltration_le ℱ ζ W Y hζ hW hY
  have hHistory (t : Time) : Measurable[H t] (reflectedRowHistory ζ W Y t) :=
    Measurable.of_comap_le le_rfl
  let Data := ι → ℝ × ℝ × ℝ
  let A (t : Time) (ω : Ω) : Data := if t=0 then (fun i => (ζ ω i,0,0))
    else fun i => (U.path t ω i,U.lowerPush t ω i,U.upperPush t ω i)
  have hARead : ∀ᵐ ω ∂P, ∀ t, A t ω=
      fun i => (U.path t ω i,U.lowerPush t ω i,U.upperPush t ω i) := by
    filter_upwards [U.increasing,hζEq] with ω hz hζω t
    by_cases ht : t=0
    · subst t
      funext i
      simp only [A,ite_true,hζω,(hz i).1.2,(hz i).2.2]
    · simp only [A,ite_eq_right ht]
  have hAC : ∀ᵐ ω ∂P, Continuous (fun t => A t ω) := by
    filter_upwards [U.continuous,U.lowerPush_continuous,U.upperPush_continuous,hARead]
      with ω hx hl hu he
    have hc : Continuous (fun t i => (U.path t ω i,U.lowerPush t ω i,U.upperPush t ω i)) :=
      continuous_pi fun i => ((continuous_apply i).comp hx).prodMk
        (((continuous_apply i).comp hl).prodMk ((continuous_apply i).comp hu))
    exact hc.congr fun t => (he t).symm
  have hARep (t : Time) : ∃ f : Ω → Data, Measurable[H t] f ∧ f =ᵐ[P] A t := by
    obtain ⟨f,hf,he⟩ := hReads t
    let g (ω : Ω) := f (reflectedRowHistory ζ W Y t ω) ⟨t,le_rfl⟩
    have hg : Measurable[H t] g :=
      (measurable_pi_apply _).comp (hf.comp (hHistory t))
    refine ⟨g,hg,?_⟩
    filter_upwards [U.initial,hζEq,he,hARead] with ω h0 hζω hfω ha
    have hHist : reflectedRowHistory ζ W Y t ω=reflectedRowHistory ξ W Y t ω := by
      simp only [reflectedRowHistory,hζω,h0]
    exact (congrArg (fun q => f q ⟨t,le_rfl⟩) hHist).trans
      ((hfω ⟨t,le_rfl⟩).symm.trans (ha t).symm)
  have hA0 : Measurable[H 0] (A 0) := by
    let : MeasurableSpace Ω := H 0
    have h0 : Measurable[H 0] ζ := measurable_fst.comp (hHistory 0)
    simpa [A,Data,Function.comp_def] using
      (Measurable.of_eval fun i => ((measurable_pi_apply i).comp h0).prodMk
        (measurable_const.prodMk measurable_const))
  obtain ⟨Z,hZa,hZ0,hZA,hZC⟩ := exists_raw_stronglyAdapted_indistinguishable P H A hAC hARep hA0
  let X' (t : Time) (ω : Ω) (i : ι) := (Z t ω i).1
  let LP' (t : Time) (ω : Ω) (i : ι) := (Z t ω i).2.1
  let UP' (t : Time) (ω : Ω) (i : ι) := (Z t ω i).2.2
  have hXP : Continuous (fun v : Data => fun i => (v i).1) :=
    continuous_pi fun i => continuous_fst.comp (continuous_apply i)
  have hLP : Continuous (fun v : Data => fun i => (v i).2.1) :=
    continuous_pi fun i => (continuous_fst.comp continuous_snd).comp (continuous_apply i)
  have hUP : Continuous (fun v : Data => fun i => (v i).2.2) :=
    continuous_pi fun i => (continuous_snd.comp continuous_snd).comp (continuous_apply i)
  have hEq : ∀ᵐ ω ∂P, ∀ t, X' t ω=U.path t ω ∧
      LP' t ω=U.lowerPush t ω ∧ UP' t ω=U.upperPush t ω := by
    filter_upwards [hZA,hARead] with ω hz ha t
    have he := (hz t).trans (ha t)
    exact ⟨funext fun i => congrArg Prod.fst (congrFun he i),
      funext fun i => congrArg (Prod.fst ∘ Prod.snd) (congrFun he i),
      funext fun i => congrArg (Prod.snd ∘ Prod.snd) (congrFun he i)⟩
  have hInitial : X' 0=ζ := by
    funext ω i
    have h := congrFun (congrFun hZ0 ω) i
    simpa only [X',A,ite_true] using congrArg Prod.fst h
  have hZeros (ω : Ω) (i : ι) : LP' 0 ω i=0 ∧ UP' 0 ω i=0 := by
    have h := congrFun (congrFun hZ0 ω) i
    constructor
    · simpa [LP',A] using congrArg (Prod.fst ∘ Prod.snd) h
    · simpa [UP',A] using congrArg (Prod.snd ∘ Prod.snd) h
  let V : Section4StrongRow P B hB ℱ hBa hind σ b I w ξ Y := {
    path := X'
    lowerPush := LP'
    upperPush := UP'
    adapted := fun t => hXP.comp_stronglyMeasurable ((hZa t).mono (hH t))
    lowerPush_adapted := fun t => hLP.comp_stronglyMeasurable ((hZa t).mono (hH t))
    upperPush_adapted := fun t => hUP.comp_stronglyMeasurable ((hZa t).mono (hH t))
    continuous := hZC.mono fun _ h => hXP.comp h
    lowerPush_continuous := hZC.mono fun _ h => hLP.comp h
    upperPush_continuous := hZC.mono fun _ h => hUP.comp h
    initial := hInitial.symm ▸ (hζEq.trans U.initial)
    domain := by
      filter_upwards [U.domain,hEq] with ω hd he t i
      rw [(he t).1]
      exact hd t i
    increasing := by
      filter_upwards [U.increasing,hEq] with ω hm he i
      refine ⟨⟨?_,(hZeros ω i).1⟩,⟨?_,(hZeros ω i).2⟩⟩
      · intro s t hst
        change LP' s ω i ≤ LP' t ω i
        rw [(he s).2.1,(he t).2.1]
        exact (hm i).1.1 hst
      · intro s t hst
        change UP' s ω i ≤ UP' t ω i
        rw [(he s).2.2,(he t).2.2]
        exact (hm i).2.1 hst
    originalPrefix := by
      intro r
      obtain ⟨Q,hQa,hQRead⟩ := U.originalPrefix r
      let Q' := originalRowPrefix_congr_records Q hEq
      refine ⟨Q',hQa,?_⟩
      change ∀ᵐ ω ∂P, ∀ t i, (Q.equation i).lowerPush ω t=LP' t ω i ∧
        (Q.equation i).upperPush ω t=UP' t ω i
      filter_upwards [hQRead,hEq] with ω hq he t i
      rw [(he t).2.1,(he t).2.2]
      exact hq t i }
  refine ⟨V,hInitial,hZeros,hEq,?_⟩
  intro t
  let F := naturalPast Y t ⊔ naturalPast W t ⊔ MeasurableSpace.comap ζ inferInstance
  have hYF (s : Iic t) : Measurable[F] (Y s.val) :=
    (measurable_naturalPast Y s.property).mono (le_sup_of_le_left le_sup_left) le_rfl
  have hWF (s : Iic t) : Measurable[F] (W s.val) :=
    (measurable_naturalPast W s.property).mono (le_sup_of_le_left le_sup_right) le_rfl
  have h0F : Measurable[F] ζ := Measurable.of_comap_le le_sup_right
  have hHF : H t ≤ F :=
    ((h0F.prodMk ((Measurable.of_eval hWF).prodMk (Measurable.of_eval hYF))) :
      Measurable[F] (reflectedRowHistory ζ W Y t)).comap_le
  change Measurable[naturalPast Y t ⊔ naturalPast W t ⊔
      MeasurableSpace.comap (X' 0) inferInstance] (X' t) ∧
    Measurable[naturalPast Y t ⊔ naturalPast W t ⊔
      MeasurableSpace.comap (X' 0) inferInstance] (LP' t) ∧
    Measurable[naturalPast Y t ⊔ naturalPast W t ⊔
      MeasurableSpace.comap (X' 0) inferInstance] (UP' t)
  rw [hInitial]
  exact ⟨(hXP.comp_stronglyMeasurable ((hZa t).mono hHF)).measurable,
    (hLP.comp_stronglyMeasurable ((hZa t).mono hHF)).measurable,
    (hUP.comp_stronglyMeasurable ((hZa t).mono hHF)).measurable⟩

/-- The original initial position can be preserved exactly. -/
theorem Section4StrongRow.exists_raw_causal_version
    (U : Section4StrongRow P B hB ℱ hBa hind σ b I w ξ Y)
    (hYA : StronglyAdapted ℱ Y)
    (hReads : HasOriginalReflectedRowReadouts P ξ B U.path U.lowerPush U.upperPush Y) :
    ∃ V : Section4StrongRow P B hB ℱ hBa hind σ b I w ξ Y,
      V.path 0=U.path 0 ∧
      (∀ ω i, V.lowerPush 0 ω i=0 ∧ V.upperPush 0 ω i=0) ∧
      (∀ᵐ ω ∂P, ∀ t, V.path t ω=U.path t ω ∧
        V.lowerPush t ω=U.lowerPush t ω ∧ V.upperPush t ω=U.upperPush t ω) ∧
      ∀ t,
        let F := naturalPast Y t ⊔ naturalPast (reflectedRowDriver B) t ⊔
          MeasurableSpace.comap (V.path 0) inferInstance
        Measurable[F] (V.path t) ∧ Measurable[F] (V.lowerPush t) ∧ Measurable[F] (V.upperPush t) :=
  U.exists_raw_causal_version_with_initial (U.path 0) (U.adapted 0).measurable
    EventuallyEq.rfl hYA hReads

/-- The specified initial random row can instead be made exact on every
sample, while the original continuous row and pushes remain indistinguishable. -/
theorem Section4StrongRow.exists_raw_causal_version_at_initial
    (U : Section4StrongRow P B hB ℱ hBa hind σ b I w ξ Y)
    (hξ : Measurable[ℱ 0] ξ) (hYA : StronglyAdapted ℱ Y)
    (hReads : HasOriginalReflectedRowReadouts P ξ B U.path U.lowerPush U.upperPush Y) :
    ∃ V : Section4StrongRow P B hB ℱ hBa hind σ b I w ξ Y,
      V.path 0=ξ ∧
      (∀ ω i, V.lowerPush 0 ω i=0 ∧ V.upperPush 0 ω i=0) ∧
      (∀ᵐ ω ∂P, ∀ t, V.path t ω=U.path t ω ∧
        V.lowerPush t ω=U.lowerPush t ω ∧ V.upperPush t ω=U.upperPush t ω) ∧
      ∀ t,
        let F := naturalPast Y t ⊔ naturalPast (reflectedRowDriver B) t ⊔
          MeasurableSpace.comap (V.path 0) inferInstance
        Measurable[F] (V.path t) ∧ Measurable[F] (V.lowerPush t) ∧ Measurable[F] (V.upperPush t) :=
  U.exists_raw_causal_version_with_initial ξ hξ U.initial.symm hYA hReads

end MatrixBMDrift
