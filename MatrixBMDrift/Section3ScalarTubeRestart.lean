module

public import MatrixBMDrift.Section3ScalarTubeGeometry
public import MatrixBMDrift.Section3LifetimeIdentification

/-! The checked common Markov law gives restart of the actual scalar paths. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace MatrixBMDrift

/-- Path restart for one scalar coordinate, obtained from the checked
finite-dimensional restart of the singleton independent ensemble. -/
theorem DiffusionFamily.extendedPathKernel_hasScalarRestart (D : DiffusionFamily)
    (hD : D.IsAdmissible) (rate : ℝ) (hr : 0 ≤ rate) (a : D.interval) (x : ℝ) :
    HasScalarDeterministicPathRestart (D.extendedPathKernel rate (hD.2 rate hr) a x)
      (D.extendedPathKernel rate (hD.2 rate hr) a) := by
  let K := D.extendedPathKernel rate (hD.2 rate hr) a
  let K₁ := independentPathKernel D hD (fun _ : Fin 1 => rate) (fun _ => hr) a
  let x₁ : Row 1 := fun _ => x
  let π (w : EnsemblePath 1) := w 0
  have hπ : Measurable π := measurable_pi_apply 0
  have hπmap (v : Row 1) : (K₁ v).map π = K (v 0) := by
    change (Measure.pi (fun i : Fin 1 => K (v i))).map π = K (v 0)
    let (i : Fin 1) : IsProbabilityMeasure (K (v i)) := inferInstance
    exact (measurePreserving_eval (fun i : Fin 1 => K (v i)) 0).map_eq
  have hπhist (s : Time) :
      Measurable[naturalPast (observe (n := 1)) s, naturalPast scalarObserve s] π := by
    apply Measurable.of_comap_le
    rw [naturalPast, MeasurableSpace.comap_iSup]
    apply iSup_le
    intro t
    rw [MeasurableSpace.comap_comp]
    exact ((measurable_pi_apply 0).comp (measurable_observe_naturalPast t.prop)).comap_le
  intro s A hA
  have hA₀ : MeasurableSet A := naturalPast_le scalarObserve measurable_scalarObserve s A hA
  ext S hS
  rw [Measure.map_apply (measurable_shiftScalarPath s) hS,
    Measure.restrict_apply (measurable_shiftScalarPath s hS), Measure.bind_apply hS K.aemeasurable,
    lintegral_map (K.measurable_coe hS) (measurable_scalarObserve s), inter_comm]
  have hEnsemble := (independentPathKernel_hasRestart D hD (fun _ : Fin 1 => rate)
    (fun _ => hr) a x₁).event s (hπhist s hA) (hπ hS)
  change K₁ x₁ (π ⁻¹' A ∩ shiftEnsemble s ⁻¹' (π ⁻¹' S)) =
    ∫⁻ w in π ⁻¹' A, K₁ (observe s w) (π ⁻¹' S) ∂K₁ x₁ at hEnsemble
  have he (v : Row 1) : K₁ v (π ⁻¹' S) = K (v 0) S := by
    rw [← hπmap v, Measure.map_apply hπ hS]
  simp_rw [he] at hEnsemble
  have hleft : K₁ x₁ (π ⁻¹' A ∩ shiftEnsemble s ⁻¹' (π ⁻¹' S)) =
      K x (A ∩ shiftScalarPath s ⁻¹' S) := by
    have hs : π ⁻¹' A ∩ shiftEnsemble s ⁻¹' (π ⁻¹' S) =
        π ⁻¹' (A ∩ shiftScalarPath s ⁻¹' S) := rfl
    rw [hs, ← Measure.map_apply hπ (hA₀.inter (measurable_shiftScalarPath s hS)), hπmap]
  have hright : (∫⁻ w in π ⁻¹' A, K ((observe s w) 0) S ∂K₁ x₁) =
      ∫⁻ w in A, K (scalarObserve s w) S ∂K x := by
    have hm : Measurable (fun w : RealPath => K (scalarObserve s w) S) :=
      (K.measurable_coe hS).comp (measurable_scalarObserve s)
    rw [← hπmap x₁, Measure.restrict_map hπ hA₀, lintegral_map hm hπ]
    rfl
  exact hleft.symm.trans (hEnsemble.trans hright)



theorem DiffusionFamily.IsAdmissible.scalarCompactTubePositiveAt {D : DiffusionFamily}
    (hD : D.IsAdmissible) {x : ℝ} (hx : x ∈ D.interval) (T : Time) :
    D.ScalarCompactTubePositiveAt x T := by
  let a : D.interval := ⟨x,hx⟩
  let K := D.extendedPathKernel 0 (hD.2 0 le_rfl) a
  have hIdent {y : ℝ} (hy : y ∈ D.interval) : K y = D.paths 0 y :=
    D.extendedPathKernel_apply_of_mem 0 (hD.2 0 le_rfl) a hy
  have hStatic : ScalarStaticCompactSupport K D.interval := by
    intro l u hI y hy t ht O hO hON
    rw [hIdent (hI (Ioo_subset_Icc_self hy))]
    exact hD.base_compactSurvival_event_pos hI hy ht hO hON
  have hRestart (y : ℝ) (_ : y ∈ D.interval) : HasScalarDeterministicPathRestart (K y) K :=
    D.extendedPathKernel_hasScalarRestart hD 0 le_rfl a y
  intro γ hγ₀ hγI ε hε
  rw [← hIdent hx]
  rw [← hγ₀]
  exact scalarCompactTube_pos_of_staticSupport D.isOpen_interval hStatic hRestart γ T hγI hε

end MatrixBMDrift
