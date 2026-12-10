module

public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! Couple two actual sample spaces over the same Borel input and then
use a measurable conull subtype to obtain pointwise agreement. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace MatrixBMDrift

/-- Equal distributions of a measurable readout allow the two actual
sample spaces to be coupled with that readout equal almost surely. -/
theorem exists_measure_coupling_of_common_readout
    {Ω Ξ A : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace A]
    [StandardBorelSpace Ξ] [Nonempty Ξ] [MeasurableEq A]
    (P : Measure Ω) (Q : Measure Ξ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : Ω → A) (g : Ξ → A) (hf : Measurable f) (hg : Measurable g)
    (h : P.map f = Q.map g) :
    ∃ C : Measure (Ω × Ξ), MeasurePreserving Prod.fst C P ∧
      MeasurePreserving Prod.snd C Q ∧ ∀ᵐ z ∂C, f z.1 = g z.2 := by
  let K : Kernel A Ξ := condDistrib id g Q
  let J : Kernel Ω Ξ := K.comap f hf
  let C := P ⊗ₘ J
  have hFirst : MeasurePreserving Prod.fst C P :=
    ⟨measurable_fst, Measure.fst_compProd P J⟩
  have hSecond : MeasurePreserving Prod.snd C Q := by
    refine ⟨measurable_snd, ?_⟩
    change C.snd = Q
    rw [show C = P ⊗ₘ J from rfl, Measure.snd_compProd]
    change (P.bind (fun ω => K (f ω))) = Q
    rw [← Measure.bind_map hf.aemeasurable K.measurable.aemeasurable, h,
      show (Q.map g).bind K = Q.map id from
        condDistrib_comp_map hg.aemeasurable measurable_id.aemeasurable, Measure.map_id]
  have hFiber : ∀ᵐ a ∂Q.map g, ∀ᵐ ξ ∂K a, a = g ξ := by
    apply Measure.ae_ae_of_ae_compProd (p := fun z : A × Ξ => z.1 = g z.2)
    change ∀ᵐ z ∂(Q.map g) ⊗ₘ condDistrib id g Q, z.1 = g z.2
    rw [compProd_map_condDistrib hg.aemeasurable measurable_id.aemeasurable]
    exact (ae_map_iff (hg.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun measurable_fst (hg.comp measurable_snd))).mpr (ae_of_all _ fun _ => rfl)
  rw [← h] at hFiber
  have hJ : ∀ᵐ ω ∂P, ∀ᵐ ξ ∂J ω, f ω = g ξ := ae_of_ae_map hf.aemeasurable hFiber
  exact ⟨C,hFirst,hSecond,Measure.ae_compProd_of_ae_ae
    (measurableSet_eq_fun (hf.comp measurable_fst) (hg.comp measurable_snd)) hJ⟩

/-- A measurable conull subset of a coupling still projects to both
original measures, and all of its points meet the stipulated condition. -/
theorem exists_common_coupling_subtype
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} (C : Measure (Ω × Ξ))
    (hFirst : MeasurePreserving Prod.fst C P) (hSecond : MeasurePreserving Prod.snd C Q)
    {condition : Ω × Ξ → Prop} (h : ∀ᵐ z ∂C, condition z) :
    ∃ (S : Set (Ω × Ξ)) (R : Measure S),
      MeasurePreserving (fun z : S => z.val.1) R P ∧
      MeasurePreserving (fun z : S => z.val.2) R Q ∧ ∀ z : S, condition z.val := by
  obtain ⟨S,hSC,hS,hIn⟩ := h.exists_measurable_mem
  let R := C.comap (Subtype.val : S → Ω × Ξ)
  have he : MeasurePreserving Subtype.val R C := by
    refine ⟨measurable_subtype_coe, ?_⟩
    rw [show R = C.comap (Subtype.val : S → Ω × Ξ) from rfl,
      map_comap_subtype_coe hS, Measure.restrict_eq_self_of_ae_mem hSC]
  exact ⟨S,R,hFirst.comp he,hSecond.comp he,fun z => hIn z z.property⟩

end MatrixBMDrift
