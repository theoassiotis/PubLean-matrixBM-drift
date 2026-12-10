module

public import MatrixBMDrift.ReflectedBrownianPast
public import MatrixBMDrift.MarkovHistory

/-! The supplied finite array's natural driver filtration, with its
original initial array retained, has the coordinate Brownian contracts
needed by the reflected row equations. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open scoped NNReal ProbabilityTheory

namespace MatrixBMDrift

/-- This is the literal filtration in the adaptedness premise of the
supplied half-array equation. -/
def halfArrayDriverFiltration
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ}
    (W : Time → Ω → HalfArray n) (Z : Ω → HalfArray n)
    (hW : ∀ t, Measurable (W t)) (hZ : Measurable Z) : Filtration Time mΩ where
  seq t := naturalPast W t ⊔ MeasurableSpace.comap Z inferInstance
  mono' := by
    intro s t hst
    refine sup_le_sup_right ?_ _
    exact iSup_le fun u => le_iSup_of_le (⟨u.val, u.property.trans hst⟩ : Iic t) le_rfl
  le' t := sup_le (naturalPast_le W hW t) hZ.comap_le

theorem halfArrayDriverFiltration_driver_adapted
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (W : Time → Ω → HalfArray n) (Z : Ω → HalfArray n)
    (hW : ∀ t, Measurable (W t)) (hZ : Measurable Z) (j : Particle n) :
    StronglyAdapted (halfArrayDriverFiltration W Z hW hZ) (fun t ω => W t ω j.1 j.2) := by
  intro t
  have h : Measurable[naturalPast W t] (W t) := measurable_naturalPast W (le_refl t)
  have h' : Measurable[(halfArrayDriverFiltration W Z hW hZ) t] (W t) :=
    h.mono (show naturalPast W t ≤ _ from le_sup_left) le_rfl
  exact ((measurable_pi_apply j.2).comp ((measurable_pi_apply j.1).comp h')).stronglyMeasurable

/-- Flattening the finite row indices changes only the observation map.
The supplied Brownian coordinate remains Brownian in the entire
specified past, including the independent random initial array. -/
theorem halfArrayDriverFiltration_increment_indep
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (W : Time → Ω → HalfArray n) (Z : Ω → HalfArray n)
    (hW : ∀ t, Measurable (W t)) (hZ : Measurable Z)
    (hB : ∀ j : Particle n, IsBrownianReal (fun t ω => W t ω j.1 j.2) P)
    (hInd : iIndepFun (fun j : Particle n => fun ω t => W t ω j.1 j.2) P)
    (hFresh : IndepFun Z (fun ω t => W t ω) P)
    (j : Particle n) {s t : Time} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => W t ω j.1 j.2 - W s ω j.1 j.2) inferInstance)
      (halfArrayDriverFiltration W Z hW hZ s) P := by
  let flat (t : Time) (ω : Ω) (i : Particle n) := W t ω i.1 i.2
  have hFlat (t : Time) : Measurable (flat t) :=
    Measurable.of_eval fun j => (measurable_pi_apply j.2).comp ((measurable_pi_apply j.1).comp (hW t))
  let reorder (f : Time → HalfArray n) (j : Particle n) (t : Time) := f t j.1 j.2
  have hReorder : Measurable reorder := Measurable.of_eval fun j =>
    Measurable.of_eval fun t => (measurable_pi_apply j.2).comp
      ((measurable_pi_apply j.1).comp (measurable_pi_apply t))
  have hind := brownianRow_increment_indep_enlarged_past flat hFlat hB hInd Z hZ
    (hFresh.comp measurable_id hReorder) j hst
  apply indep_of_indep_of_le_right hind
  change naturalPast W s ⊔ MeasurableSpace.comap Z inferInstance ≤
    naturalPast flat s ⊔ MeasurableSpace.comap Z inferInstance
  refine sup_le_sup_right ?_ _
  apply iSup_le
  intro u
  let unflat (z : Particle n → ℝ) (k : Level n) (i : Fin (rowWidth k)) := z ⟨k, i⟩
  have hUnflat : Measurable unflat := Measurable.of_eval fun k =>
    Measurable.of_eval fun i => measurable_pi_apply (⟨k, i⟩ : Particle n)
  exact (MeasurableSpace.comap_le_comap_of_eq_comp unflat hUnflat
    (show W u.val = unflat ∘ flat u.val from rfl)).trans
    (le_iSup (fun r : Iic s => MeasurableSpace.comap (flat r.val) inferInstance) u)

end MatrixBMDrift
