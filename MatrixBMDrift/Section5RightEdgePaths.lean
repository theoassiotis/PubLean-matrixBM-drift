module

public import MatrixBMDrift.Section5RightEdge
public import MatrixBMDrift.BesqVandermondePaths
public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonFiniteLaw
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! The final-coordinate assertion of §5.3 is a consequence of the actual
array geometry and the common top-row initial/Markov laws. No uniqueness
assertion for a separate edge SDE is used. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions

namespace MatrixBMDrift



theorem section5_markovFDD_of_hasMarkovLaw {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {X : Time → Ω → E} {Q : MarkovSemigroup E}
    (h : HasMarkovLaw P X Q) :
    HasMarkovFiniteDimensionalLaws P X (P.map (X 0)) Q.transitionFamily := by
  let : IsProbabilityMeasure P := h.1
  let F : Filtration Time (inferInstance : MeasurableSpace Ω) :=
    ⟨naturalPast X, by
      intro s t hst
      apply iSup_le
      intro u
      exact le_iSup_of_le ⟨u.val,u.property.trans hst⟩ le_rfl,
      naturalPast_le X h.2.1⟩
  apply hasMarkovFiniteDimensionalLaws_of_earlier_event P _ Q.transitionFamily F X
    (fun _ => measurable_naturalPast X le_rfl) rfl
  intro s t hst A hA
  exact h.restrict_map_eq_bind hst A hA

/-- Same initial law and same natural Markov semigroup determine the full
process evaluation law, for arbitrary measurable state spaces. -/
theorem section5_pathLaw_eq_of_common_markov {Ω Ξ E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace E]
    {P : Measure Ω} {R : Measure Ξ} {X : Time → Ω → E} {Y : Time → Ξ → E}
    {Q : MarkovSemigroup E} (hX : HasMarkovLaw P X Q) (hY : HasMarkovLaw R Y Q)
    (hInit : P.map (X 0) = R.map (Y 0)) :
    P.map (fun ω t => X t ω) = R.map (fun ω t => Y t ω) := by
  let : IsProbabilityMeasure P := hX.1
  let : IsProbabilityMeasure R := hY.1
  have hfX := section5_markovFDD_of_hasMarkovLaw hX
  have hfY := section5_markovFDD_of_hasMarkovLaw hY
  rw [hInit] at hfX
  exact path_map_eq_of_common_markov_fdd P R X Y hX.2.1 hY.2.1 _ _ hfX hfY

/-- Actual final edge coordinate and the last coordinate of any comparison
top row have equal full evaluation-path laws under the same initial and
Markov laws. -/
theorem section5RightEdge_final_pathLaw {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {n : ℕ} (hn : 0 < n)
    {P : Measure Ω} {R : Measure Ξ} {X : Time → Ω → HalfArray n}
    {Y : Time → Ξ → Row n} {Q : MarkovSemigroup (Row n)}
    (hX : HasMarkovLaw P (fun t ω => topRow hn (X t ω)) Q)
    (hY : HasMarkovLaw R Y Q)
    (hInit : P.map (fun ω => topRow hn (X 0 ω)) = R.map (Y 0)) :
    P.map (fun ω t => section5RightEdge (X t ω) (topLevel hn)) =
      R.map (fun ω t => Y t ω ⟨n-1,by omega⟩) := by
  let obs (p : Time → Row n) (t : Time) := p t ⟨n-1,by omega⟩
  have hm : Measurable obs := Measurable.of_eval fun t =>
    (measurable_pi_apply _).comp (measurable_pi_apply t)
  have h := congrArg (fun μ : Measure (Time → Row n) => μ.map obs)
    (section5_pathLaw_eq_of_common_markov hX hY hInit)
  rw [Measure.map_map hm (Measurable.of_eval hX.2.1),
    Measure.map_map hm (Measurable.of_eval hY.2.1)] at h
  simpa only [Function.comp_def,obs,section5RightEdge_top hn] using h

/-- Literal maximum version of the final-coordinate assertion. Only the
comparison's actual all-time row ordering is needed to read its maximum. -/
theorem section5RightEdge_final_maximum_pathLaw {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {n : ℕ} (hn : 0 < n)
    {P : Measure Ω} {R : Measure Ξ} {X : Time → Ω → HalfArray n}
    {Y : Time → Ξ → Row n} {Q : MarkovSemigroup (Row n)}
    (hX : HasMarkovLaw P (fun t ω => topRow hn (X t ω)) Q)
    (hY : HasMarkovLaw R Y Q)
    (hInit : P.map (fun ω => topRow hn (X 0 ω)) = R.map (Y 0))
    (hOrder : ∀ᵐ ω ∂R, ∀ t, Monotone (Y t ω)) :
    P.map (fun ω t => section5RightEdge (X t ω) (topLevel hn)) =
      R.map (fun ω t => section5RowMaximum hn (Y t ω)) := by
  apply (section5RightEdge_final_pathLaw hn hX hY hInit).trans
  apply Measure.map_congr
  filter_upwards [hOrder] with ω hω
  funext t
  exact (section5RowMaximum_eq_last hn (hω t)).symm

/-- For an actual reflected array, no ordering or separate edge uniqueness
assumption on the comparison is necessary: the measurable finite maximum
is applied to the common complete top-row path law. -/
theorem section5RightEdge_final_maximum_pathLaw_of_reflected {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {n : ℕ} (hn : 0 < n)
    {P : Measure Ω} {R : Measure Ξ} {X W Kplus Kminus : Time → Ω → HalfArray n}
    {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    {Y : Time → Ξ → Row n} {Q : MarkovSemigroup (Row n)}
    (hRef : IsReflectedHalfArray P X W Kplus Kminus a b)
    (hX : HasMarkovLaw P (fun t ω => topRow hn (X t ω)) Q)
    (hY : HasMarkovLaw R Y Q)
    (hInit : P.map (fun ω => topRow hn (X 0 ω)) = R.map (Y 0)) :
    P.map (fun ω t => section5RightEdge (X t ω) (topLevel hn)) =
      R.map (fun ω t => section5RowMaximum hn (Y t ω)) := by
  let obs (p : Time → Row n) (t : Time) := section5RowMaximum hn (p t)
  have hm : Measurable obs := Measurable.of_eval fun t =>
    (measurable_section5RowMaximum hn).comp (measurable_pi_apply t)
  have h := congrArg (fun μ : Measure (Time → Row n) => μ.map obs)
    (section5_pathLaw_eq_of_common_markov hX hY hInit)
  rw [Measure.map_map hm (Measurable.of_eval hX.2.1),
    Measure.map_map hm (Measurable.of_eval hY.2.1)] at h
  apply Eq.trans (b := P.map (fun ω t => section5RowMaximum hn (topRow hn (X t ω)))) _ h
  apply Measure.map_congr
  rcases hRef with ⟨_,_,_,_,_,_,_,hGeom,_⟩
  filter_upwards [hGeom] with ω hω
  funext t
  exact section5RightEdge_top_eq_maximum hn (hω.1 t)

/-- Equality of full evaluation laws entails equality on the Borel space
of continuous paths, by the checked continuous-path finite-law API. -/
theorem section5_continuousPathLaw_eq_of_evaluationLaw {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsFiniteMeasure P] {R : Measure Ξ}
    {F : Ω → C(Time,ℝ)} {G : Ξ → C(Time,ℝ)}
    (hF : Measurable F) (hG : Measurable G)
    (hLaw : P.map (fun ω t => F ω t) = R.map (fun ω t => G ω t)) :
    P.map F = R.map G := by
  apply Stochastic.ContinuousPathHorizon.measure_eq_of_finite_evaluations_eq
  intro I
  have hm : Measurable (fun (p : Time → ℝ) (i : I) => p i.val) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  have he := congrArg (fun μ : Measure (Time → ℝ) => μ.map
    (fun p (i : I) => p i.val)) hLaw
  have hFp : Measurable (fun ω t => F ω t) := Measurable.of_eval fun t =>
    (ContinuousMap.measurable_eval t).comp hF
  have hGp : Measurable (fun ω t => G ω t) := Measurable.of_eval fun t =>
    (ContinuousMap.measurable_eval t).comp hG
  rw [Measure.map_map hm hFp, Measure.map_map hm hGp] at he
  have hEval : Measurable (fun (f : C(Time,ℝ)) (i : I) => f i.val) :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval i.val
  rw [Measure.map_map hEval hF, Measure.map_map hEval hG]
  exact he

/-- A measurable process with almost surely continuous paths has a Borel
continuous-path version agreeing simultaneously at every time. The
construction uses the checked measurable embedding of dense evaluations. -/
theorem section5_exists_measurable_continuous_version {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Time → Ω → ℝ) (hZ : ∀ t, Measurable (Z t))
    (hC : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω)) :
    ∃ F : Ω → C(Time,ℝ), Measurable F ∧ ∀ᵐ ω ∂P, ∀ t, F ω t = Z t ω := by
  let d := TopologicalSpace.denseSeq Time
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq Time
  let encode (f : C(Time,ℝ)) (j : ℕ) := f (d j)
  have hm : Measurable encode := Measurable.of_eval fun j => ContinuousMap.measurable_eval (d j)
  have hi : Function.Injective encode := by
    intro f g he
    apply ContinuousMap.ext
    exact funext_iff.mp (hd.equalizer f.continuous g.continuous he)
  let emb := hm.measurableEmbedding hi
  let : Nonempty C(Time,ℝ) := ⟨ContinuousMap.const _ 0⟩
  let record (ω : Ω) (j : ℕ) := Z (d j) ω
  have hr : Measurable record := Measurable.of_eval fun j => hZ (d j)
  refine ⟨emb.invFun ∘ record,emb.measurable_invFun.comp hr,?_⟩
  filter_upwards [hC] with ω hc t
  let f : C(Time,ℝ) := ⟨fun t => Z t ω,hc⟩
  exact congrArg (fun g : C(Time,ℝ) => g t) (emb.leftInverse_invFun f)

/-- Full Borel continuous-path version of the §5.3 final-coordinate law.
Both versions agree with the supplied physical processes simultaneously
at every time on full-measure events. The comparison needs only its actual
path continuity and the same top-row initial and Markov laws. -/
theorem section5RightEdge_final_maximum_continuousPathLaw {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {n : ℕ} (hn : 0 < n)
    {P : Measure Ω} {R : Measure Ξ} {X W Kplus Kminus : Time → Ω → HalfArray n}
    {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    {Y : Time → Ξ → Row n} {Q : MarkovSemigroup (Row n)}
    (hRef : IsReflectedHalfArray P X W Kplus Kminus a b)
    (hX : HasMarkovLaw P (fun t ω => topRow hn (X t ω)) Q)
    (hY : HasMarkovLaw R Y Q)
    (hInit : P.map (fun ω => topRow hn (X 0 ω)) = R.map (Y 0))
    (hYC : ∀ᵐ ω ∂R, Continuous (fun t => Y t ω)) :
    ∃ (F : Ω → C(Time,ℝ)) (G : Ξ → C(Time,ℝ)),
      Measurable F ∧ Measurable G ∧
      (∀ᵐ ω ∂P, ∀ t, F ω t = section5RightEdge (X t ω) (topLevel hn)) ∧
      (∀ᵐ ω ∂R, ∀ t, G ω t = section5RowMaximum hn (Y t ω)) ∧
      P.map F = R.map G := by
  let : IsProbabilityMeasure P := hX.1
  have hEdgeM (t : Time) :
      Measurable (fun ω => section5RightEdge (X t ω) (topLevel hn)) := by
    have hm : Measurable (fun ω => topRow hn (X t ω) ⟨n-1,by omega⟩) :=
      (measurable_pi_apply (⟨n-1,by omega⟩ : Fin n)).comp (hX.2.1 t)
    simpa only [section5RightEdge_top hn] using hm
  have hEdgeC : ∀ᵐ ω ∂P,
      Continuous (fun t => section5RightEdge (X t ω) (topLevel hn)) :=
    (section5RightEdge_regulators hRef).mono fun ω hω =>
      (show Continuous (fun z : Row (2*n-1) => z (topLevel hn)) from
        continuous_apply (topLevel hn)).comp hω.1
  obtain ⟨F,hFm,hFe⟩ := section5_exists_measurable_continuous_version P _ hEdgeM hEdgeC
  obtain ⟨G,hGm,hGe⟩ := section5_exists_measurable_continuous_version R _
    (fun t => (measurable_section5RowMaximum hn).comp (hY.2.1 t))
    (hYC.mono fun ω hc => (continuous_section5RowMaximum hn).comp hc)
  refine ⟨F,G,hFm,hGm,hFe,hGe,?_⟩
  apply section5_continuousPathLaw_eq_of_evaluationLaw hFm hGm
  have hFp : (fun ω t => F ω t) =ᵐ[P]
      (fun ω t => section5RightEdge (X t ω) (topLevel hn)) :=
    hFe.mono fun ω hω => funext hω
  have hGp : (fun ω t => G ω t) =ᵐ[R]
      (fun ω t => section5RowMaximum hn (Y t ω)) :=
    hGe.mono fun ω hω => funext hω
  exact (Measure.map_congr hFp).trans
    ((section5RightEdge_final_maximum_pathLaw_of_reflected hn hRef hX hY hInit).trans
      (Measure.map_congr hGp).symm)

end MatrixBMDrift
