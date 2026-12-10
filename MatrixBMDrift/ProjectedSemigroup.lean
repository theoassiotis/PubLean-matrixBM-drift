module

public import MatrixBMDrift.MarkovHistory
public import Mathlib.Probability.Kernel.Composition.MapComap

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MatrixBMDrift

/-- Functional projection of a semigroup when the projected transition is
constant on each fibre. A measurable right inverse realizes the projected
kernel on the whole target state space. -/
noncomputable def MarkovSemigroup.project {E F : Type*} [MeasurableSpace E]
    [MeasurableSpace F] (Q : MarkovSemigroup E) (f : E → F) (hf : Measurable f)
    (g : F → E) (hg : Measurable g) (hfg : Function.RightInverse g f)
    (hP : ∀ (t : Time) (x : E), ((Q.kernel t (g (f x))).map f) = (Q.kernel t x).map f) :
    MarkovSemigroup F where
  kernel t := ((Q.kernel t).map f).comap g hg
  isMarkov t := by
    let _ := Q.isMarkov t
    let _ := Kernel.IsMarkovKernel.map (Q.kernel t) hf
    infer_instance
  zero := by
    ext y A hA
    rw [Kernel.comap_apply, Kernel.map_apply _ hf, Q.zero, Kernel.id_apply,
      Measure.map_dirac' hf, hfg y, Kernel.id_apply]
  add s t := by
    ext y A hA
    rw [Kernel.comp_apply' _ _ _ hA, Kernel.comap_apply, Kernel.map_apply _ hf,
      Kernel.comap_apply, Kernel.map_apply _ hf,
      lintegral_map (Kernel.measurable_coe _ hA) hf,
      Measure.map_apply hf hA, Q.add, Kernel.comp_apply' _ _ _ (hf hA)]
    apply lintegral_congr
    intro x
    rw [Kernel.comap_apply, Kernel.map_apply _ hf, hP t x, Measure.map_apply hf hA]

theorem MarkovSemigroup.project_kernel_apply {E F : Type*} [MeasurableSpace E]
    [MeasurableSpace F] (Q : MarkovSemigroup E) (f : E → F) (hf : Measurable f)
    (g : F → E) (hg : Measurable g) (hfg : Function.RightInverse g f)
    (hP : ∀ (t : Time) (x : E), ((Q.kernel t (g (f x))).map f) = (Q.kernel t x).map f)
    (t : Time) (x : E) :
    (Q.project f hf g hg hfg hP).kernel t (f x) = (Q.kernel t x).map f := by
  change ((Q.kernel t).map f).comap g hg (f x) = _
  rw [Kernel.comap_apply, Kernel.map_apply _ hf, hP]

theorem HasMarkovLaw.project {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace F] {P : Measure Ω} {X : Time → Ω → E} {Q : MarkovSemigroup E}
    (h : HasMarkovLaw P X Q) (f : E → F) (hf : Measurable f)
    (g : F → E) (hg : Measurable g) (hfg : Function.RightInverse g f)
    (hP : ∀ (t : Time) (x : E), ((Q.kernel t (g (f x))).map f) = (Q.kernel t x).map f) :
    HasMarkovLaw P (fun t ω => f (X t ω)) (Q.project f hf g hg hfg hP) := by
  refine ⟨h.1, fun t => hf.comp (h.2.1 t), ?_⟩
  intro s t A D hA hD
  have hsub : naturalPast (fun t ω => f (X t ω)) s ≤ naturalPast X s := by
    apply iSup_le
    intro u
    exact (MeasurableSpace.comap_le_comap_of_eq_comp f hf rfl).trans <|
      le_iSup (fun v : Set.Iic s => MeasurableSpace.comap (X v) inferInstance) u
  change P (A ∩ (f ∘ X (s+t)) ⁻¹' D) = _
  rw [Set.preimage_comp]
  simpa only [MarkovSemigroup.project_kernel_apply Q f hf g hg hfg hP,
    Measure.map_apply hf hD] using h.2.2 s t A (f ⁻¹' D) (hsub _ hA) (hf hD)

end MatrixBMDrift
