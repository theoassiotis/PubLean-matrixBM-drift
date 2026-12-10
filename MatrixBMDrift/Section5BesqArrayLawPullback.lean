module

public import MatrixBMDrift.Interacting
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! Transport a supplied reflected half-array through an actual
measure-preserving readout of its underlying probability space. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology
open MeasurableSpace

namespace MatrixBMDrift

theorem measurePreserving_pullback_tendstoInMeasure
    {Ω Ξ ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [EDist E]
    {P : Measure Ω} {Q : Measure Ξ} {T : Ξ → Ω} (hT : MeasurePreserving T Q P)
    {F : ι → Ω → E} {G : Ω → E} {l : Filter ι} (h : TendstoInMeasure P F l G) :
    TendstoInMeasure Q (fun k => F k ∘ T) l (G ∘ T) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
    (fun _ => zero_le) ?_
  intro k
  exact hT.measure_preimage_le {ω | ε ≤ edist (F k ω) (G ω)}

theorem measurePreserving_pullback_iIndepFun
    {Ω Ξ ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [Fintype ι]
    [MeasurableSpace E] {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] {T : Ξ → Ω}
    (hT : MeasurePreserving T Q P) {F : ι → Ω → E} (hF : ∀ i, Measurable (F i))
    (h : iIndepFun F P) : iIndepFun (fun i => F i ∘ T) Q := by
  have hProb : IsProbabilityMeasure (Q.map T) := by rw [hT.map_eq]; infer_instance
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mp hProb
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => ((hF i).comp hT.measurable).aemeasurable)).mpr
  change Q.map ((fun ω i => F i ω) ∘ T) = _
  rw [← Measure.map_map (Measurable.of_eval hF) hT.measurable, hT.map_eq,
    h.map_fun_eq_pi_map (fun i => (hF i).aemeasurable)]
  congr 1
  funext i
  rw [← Measure.map_map (hF i) hT.measurable, hT.map_eq]

theorem measurePreserving_pullback_indepFun
    {Ω Ξ E F : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace E] [MeasurableSpace F] {P : Measure Ω} {Q : Measure Ξ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {T : Ξ → Ω}
    (hT : MeasurePreserving T Q P) {u : Ω → E} {v : Ω → F}
    (hu : Measurable u) (hv : Measurable v) (h : IndepFun u v P) :
    IndepFun (u ∘ T) (v ∘ T) Q := by
  apply (indepFun_iff_map_prod_eq_prod_map_map ((hu.comp hT.measurable).aemeasurable)
    ((hv.comp hT.measurable).aemeasurable)).mpr
  change Q.map ((fun ω => (u ω,v ω)) ∘ T) = _
  rw [← Measure.map_map (hu.prodMk hv) hT.measurable, hT.map_eq,
    ← Measure.map_map hu hT.measurable, ← Measure.map_map hv hT.measurable,
    hT.map_eq]
  exact h.map_prod_eq_prod_map_map hu.aemeasurable hv.aemeasurable

/-- Raw causality, joint driver laws, path geometry and Itô uniform-sum
limits are all preserved by the same readout. -/
theorem IsReflectedHalfArray.pullback_measurePreserving
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n : ℕ} {P : Measure Ω} {Q : Measure Ξ} {T : Ξ → Ω}
    (hT : MeasurePreserving T Q P) {X W LP UP : Time → Ω → HalfArray n}
    {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (h : IsReflectedHalfArray P X W LP UP a b) :
    IsReflectedHalfArray Q (fun t => X t ∘ T) (fun t => W t ∘ T)
      (fun t => LP t ∘ T) (fun t => UP t ∘ T) a b := by
  rcases h with ⟨hP,hW,hZ,hB,hInd,hFresh,hC,hPath,hEq⟩
  let : IsProbabilityMeasure P := hP
  have hProb : IsProbabilityMeasure (Q.map T) := by rw [hT.map_eq]; infer_instance
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mp hProb
  refine ⟨inferInstance,fun t => (hW t).comp hT.measurable,hZ.comp hT.measurable,
    ?_,?_,?_,?_,hT.quasiMeasurePreserving.ae hPath,?_⟩
  · intro j
    exact ⟨⟨fun I => ((hB j).hasLaw I).comp hT.hasLaw⟩,
      hT.quasiMeasurePreserving.ae (hB j).cont⟩
  · exact measurePreserving_pullback_iIndepFun hT (fun j =>
      Measurable.of_eval fun t => ((measurable_pi_apply j.2).comp (measurable_pi_apply j.1)).comp
        (hW t)) hInd
  · exact measurePreserving_pullback_indepFun hT hZ (Measurable.of_eval hW) hFresh
  · intro t
    let m : MeasurableSpace Ω := naturalPast W t ⊔ MeasurableSpace.comap (X 0) inferInstance
    have hM : MeasurableSpace.comap T m = naturalPast (fun t => W t ∘ T) t ⊔
        MeasurableSpace.comap (X 0 ∘ T) inferInstance := by
      simp only [m, naturalPast, MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup,
        MeasurableSpace.comap_comp]
    rw [← hM]
    have hm : @Measurable Ξ Ω (m.comap T) m T := fun s hs => ⟨s, hs, rfl⟩
    exact ⟨(hC t).1.comp hm,(hC t).2.1.comp hm,(hC t).2.2.comp hm⟩
  · intro j t
    have he := measurePreserving_pullback_tendstoInMeasure hT (hEq j t)
    exact he

end MatrixBMDrift
