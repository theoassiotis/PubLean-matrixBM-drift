module

public import MatrixBMDrift.CanonicalReflectedCompatibility
public import Mathlib.Probability.HasCondDistrib

/-! The complete canonical record preserves the law of the supplied
Brownian inputs and their independence from the autonomous lower path
and initial upper row. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic ContinuousPathHorizon

namespace MatrixBMDrift

/-- A measurable pushforward transports any actual conditional kernel for
two of its measurable readouts. -/
theorem hasCondDistrib_of_map_readout
    {Ω E A B : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure Ω} (V : Ω → E) (hV : Measurable V)
    (lower : E → A) (upper : E → B) (hl : Measurable lower) (hu : Measurable upper)
    (Λ : Kernel B A)
    (h : HasCondDistrib (lower ∘ V) (upper ∘ V) Λ P) :
    HasCondDistrib lower upper Λ (P.map V) := by
  refine ⟨(hu.prodMk hl).aemeasurable, ?_⟩
  rw [Measure.map_map (hu.prodMk hl) hV, Measure.map_map hu hV]
  exact h.map_eq

private theorem indepFun_of_map
    {Ω E A B : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → E} (hV : Measurable V)
    {F : E → A} {G : E → B} (hF : Measurable F) (hG : Measurable G)
    (h : IndepFun (F ∘ V) (G ∘ V) P) :
    IndepFun F G (P.map V) := by
  have : IsProbabilityMeasure (P.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  apply (indepFun_iff_map_prod_eq_prod_map_map hF.aemeasurable hG.aemeasurable).2
  rw [Measure.map_map (hF.prodMk hG) hV, Measure.map_map hF hV, Measure.map_map hG hV]
  exact h.map_prod_eq_prod_map_map (hF.comp hV).aemeasurable (hG.comp hV).aemeasurable

private theorem iIndepFun_of_map
    {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Fintype ι]
    {A : ι → Type*} [∀ i, MeasurableSpace (A i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → E} (hV : Measurable V)
    {F : ∀ i, E → A i} (hF : ∀ i, Measurable (F i)) (h : iIndepFun (fun i => F i ∘ V) P) :
    iIndepFun F (P.map V) := by
  have : IsProbabilityMeasure (P.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hF i).aemeasurable)).2
  rw [Measure.map_map (Measurable.of_eval hF) hV]
  change P.map (fun ω i => (F i ∘ V) ω) = _
  rw [h.map_fun_eq_pi_map (fun i => ((hF i).comp hV).aemeasurable)]
  congr 1
  funext i
  exact (Measure.map_map (hF i) hV).symm

/-- The product law of the supplied Brownian paths and the fresh-input
independence hold on their actual canonical continuous records. -/
theorem canonical_reflected_inputs_independent
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] {m n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Time → Ω → Row n} {Y W L U : Time → Ω → Row m}
    {V : Ω → C(Time, ReflectedPathValues (Fin m) (Fin n))} (hV : Measurable V)
    (hRead : ∀ᵐ ω ∂P, ∀ t, V ω t = ((Y t ω, X t ω), L t ω, U t ω, W t ω))
    (label : Row m → A) (hLabel : Measurable label)
    (hInd : iIndepFun (fun i ω t => W t ω i) P)
    (hFresh : IndepFun (fun ω => ((fun t => X t ω), Y 0 ω)) (fun ω t => W t ω) P) :
    IndepFun (fun f i => (canonicalReflectedDriver i).comp f)
      (fun f => (label (f 0).1.1, canonicalReflectedLowerRow.comp f)) (P.map V) ∧
    iIndepFun (fun i f => (canonicalReflectedDriver i).comp f) (P.map V) := by
  let E := C(Time, ReflectedPathValues (Fin m) (Fin n))
  let F (i : Fin m) (f : E) := (canonicalReflectedDriver i).comp f
  let G (f : E) := canonicalReflectedLowerRow.comp f
  let H (f : E) := label (f 0).1.1
  have hF (i : Fin m) : Measurable (F i) := by
    exact (canonicalReflectedDriver i).continuous_postcomp.measurable
  have hG : Measurable G := canonicalReflectedLowerRow.continuous_postcomp.measurable
  have hH : Measurable H := hLabel.comp (measurable_fst.comp
    (measurable_fst.comp (ContinuousMap.measurable_eval 0)))
  have hIndSource : iIndepFun (fun i => F i ∘ V) P := by
    apply (iIndepFun_continuousMap_iff_evaluations P _).2
    apply iIndepFun.congr _ hInd
    intro i
    filter_upwards [hRead] with ω hω
    funext t
    change _ = canonicalReflectedDriver i (V ω t)
    rw [hω t]
    rfl
  refine ⟨indepFun_of_map hV (Measurable.of_eval hF) (hH.prodMk hG) ?_,
    iIndepFun_of_map hV hF hIndSource⟩
  let reorder (w : Time → Row m) (i : Fin m) (t : Time) := w t i
  let prior (z : (Time → Row n) × Row m) := (label z.2, z.1)
  have hReorder : Measurable reorder := Measurable.of_eval fun i =>
    Measurable.of_eval fun t => (measurable_pi_apply i).comp (measurable_pi_apply t)
  have hPrior : Measurable prior := (hLabel.comp measurable_snd).prodMk measurable_fst
  have hFRead :
      (fun ω i t => W t ω i) =ᵐ[P] fun ω i t => F i (V ω) t := by
    filter_upwards [hRead] with ω hω
    funext i t
    change _ = canonicalReflectedDriver i (V ω t)
    rw [hω t]
    rfl
  have hGRead : (fun ω => (label (Y 0 ω), fun t => X t ω)) =ᵐ[P]
      fun ω => (H (V ω), fun t => G (V ω) t) := by
    filter_upwards [hRead] with ω hω
    have h0 : label (Y 0 ω) = H (V ω) := by
      change _ = label (V ω 0).1.1
      rw [hω 0]
    refine Prod.ext h0 (funext fun t => ?_)
    change _ = canonicalReflectedLowerRow (V ω t)
    rw [hω t]
    rfl
  have hEval : IndepFun (fun ω i t => F i (V ω) t)
      (fun ω => (H (V ω), fun t => G (V ω) t)) P :=
    (hFresh.symm.comp hReorder hPrior).congr hFRead hGRead
  have hDriverComap : MeasurableSpace.comap (fun ω i => F i (V ω)) inferInstance =
      MeasurableSpace.comap (fun ω i t => F i (V ω) t) inferInstance := by
    rw [MeasurableSpace.comap_process_pi, MeasurableSpace.comap_process_pi]
    congr 1
    funext i
    exact comap_continuousMap_eq_comap_evaluations (F i ∘ V)
  have hPriorComap : MeasurableSpace.comap (fun ω => (H (V ω), G (V ω))) inferInstance =
      MeasurableSpace.comap (fun ω => (H (V ω), fun t => G (V ω) t)) inferInstance := by
    change MeasurableSpace.comap (fun ω => (H (V ω), G (V ω)))
        (MeasurableSpace.prod inferInstance inferInstance) =
      MeasurableSpace.comap (fun ω => (H (V ω), fun t => G (V ω) t))
        (MeasurableSpace.prod inferInstance inferInstance)
    rw [MeasurableSpace.comap_prodMk, MeasurableSpace.comap_prodMk]
    exact congrArg (_ ⊔ ·) (comap_continuousMap_eq_comap_evaluations (G ∘ V))
  change Indep
    (MeasurableSpace.comap (fun ω i => F i (V ω)) inferInstance)
    (MeasurableSpace.comap (fun ω => (H (V ω), G (V ω))) inferInstance) P
  rw [hDriverComap, hPriorComap]
  exact hEval

end MatrixBMDrift
