module

public import MatrixBMDrift.IndependentDiffusionMarkov
public import MatrixBMDrift.DiffusionDoobTilt
public import InterlacingDiffusions.Kernel.KilledKarlinMcGregorMarkovLaw
public import InterlacingDiffusions.Kernel.MarkovFunctionsNatural

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BigOperators ENNReal NNReal Topology CompactlySupported

namespace MatrixBMDrift

/-- Set-tested deterministic Markov transitions give the bounded-test
conditional expectation in the full natural filtration. -/
theorem HasMarkovLaw.condExp_bounded {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [TopologicalSpace E]
    [MetrizableSpace E] [SecondCountableTopology E] [BorelSpace E]
    {P : Measure Ω} {X : Time → Ω → E} {Q : MarkovSemigroup E}
    (h : HasMarkovLaw P X Q) (f : E → ℝ) (hf : Measurable f)
    (C : ℝ≥0) (hbound : ∀ a, ‖f a‖ ≤ (C : ℝ))
    {s t : Time} (hst : s ≤ t) :
    P[fun ω => f (X t ω) |
      Filtration.natural X (fun u => (h.2.1 u).stronglyMeasurable) s] =ᵐ[P]
      fun ω => ∫ y, f y ∂Q.kernel (t-s) (X s ω) := by
  let _ := h.1
  let _ := Q.isMarkov (t-s)
  let F := Filtration.natural X (fun u => (h.2.1 u).stronglyMeasurable)
  let g := fun ω => ∫ y, f y ∂Q.kernel (t-s) (X s ω)
  have hgK : StronglyMeasurable (fun a => ∫ y, f y ∂Q.kernel (t-s) a) :=
    hf.stronglyMeasurable.integral_kernel
  have hg : Integrable g P := InterlacingDiffusions.markov_bounded_integrable P g
    (hgK.measurable.comp (h.2.1 s)) C
    (fun ω => InterlacingDiffusions.markov_kernel_integral_bound _ f C hbound _)
  have hfi := InterlacingDiffusions.markov_bounded_integrable P
    (fun ω => f (X t ω)) (hf.comp (h.2.1 t)) C (fun _ => hbound _)
  have hgm : AEStronglyMeasurable[F s] g P :=
    (hgK.comp_measurable (Filtration.stronglyAdapted_natural
      (fun u => (h.2.1 u).stronglyMeasurable) s).measurable).aestronglyMeasurable
  apply (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) hfi
    (fun _ _ _ => hg.integrableOn) ?_ hgm).symm
  intro A hA _
  have hnat : naturalPast X s = F s := by
    rw [naturalPast_eq_comap_restriction, Filtration.natural_eq_comap]
  have htrans := h.restrict_map_eq_bind hst A (hnat.symm ▸ hA)
  calc
    _ = ∫ a, ∫ y, f y ∂Q.kernel (t-s) a ∂(P.restrict A).map (X s) :=
      (integral_map_of_stronglyMeasurable (h.2.1 s) hgK).symm
    _ = ∫ y, f y ∂((P.restrict A).map (X s)).bind (Q.kernel (t-s)) :=
      (InterlacingDiffusions.markov_integral_measure_comp _ _ f hf C hbound).symm
    _ = _ := by
      rw [← htrans]
      exact integral_map_of_stronglyMeasurable (h.2.1 t) hf.stronglyMeasurable

/-- A measurable nonnegative version of each scalar density on the actual
restricted scalar reference measure. -/
noncomputable def baseDensityRepresentative (D : DiffusionFamily)
    (h0 : D.IsAdmissibleAt 0) (t : Time) (ht : 0 < t) (a y : ℝ) : ℝ := by
  classical
  exact if ha : a ∈ D.interval then
    max (((h0.base_hasDensityOn ha ht).1.mk (D.p t a)) y) 0 else 0

theorem measurable_baseDensityRepresentative (D : DiffusionFamily)
    (h0 : D.IsAdmissibleAt 0) (t : Time) (ht : 0 < t) (a : ℝ) :
    Measurable (baseDensityRepresentative D h0 t ht a) := by
  classical
  change Measurable (fun y => baseDensityRepresentative D h0 t ht a y)
  by_cases ha : a ∈ D.interval
  · simp only [baseDensityRepresentative, dite_eq_left ha]
    exact (h0.base_hasDensityOn ha ht).1.measurable_mk.max measurable_const
  · simp only [baseDensityRepresentative, dite_eq_right ha]
    exact measurable_const

theorem baseDensityRepresentative_nonneg (D : DiffusionFamily)
    (h0 : D.IsAdmissibleAt 0) (t : Time) (ht : 0 < t) (a y : ℝ) :
    0 ≤ baseDensityRepresentative D h0 t ht a y := by
  classical
  by_cases ha : a ∈ D.interval
  · simp only [baseDensityRepresentative, dite_eq_left ha]
    exact le_max_right _ _
  · simp only [baseDensityRepresentative, dite_eq_right ha, le_refl]

theorem baseDensityRepresentative_ae (D : DiffusionFamily)
    (h0 : D.IsAdmissibleAt 0) (t : Time) (ht : 0 < t) {a : ℝ} (ha : a ∈ D.interval) :
    baseDensityRepresentative D h0 t ht a =ᵐ[volume.restrict D.interval] D.p t a := by
  classical
  have hd := h0.base_hasDensityOn ha ht
  filter_upwards [hd.1.ae_eq_mk, hd.2.1] with y he hp
  simp only [baseDensityRepresentative, dite_eq_left ha, ← he, max_eq_left hp]

theorem baseKernel_eq_densityRepresentative (D : DiffusionFamily)
    (h0 : D.IsAdmissibleAt 0) (t : Time) (ht : 0 < t) {a : ℝ} (ha : a ∈ D.interval) :
    (D.transitions 0).kernel t a = (volume.restrict D.interval).withDensity
      (fun y => ENNReal.ofReal (baseDensityRepresentative D h0 t ht a y)) := by
  exact (h0.base_hasDensityOn ha ht).2.2.trans (withDensity_congr_ae
    ((baseDensityRepresentative_ae D h0 t ht ha).symm.fun_comp ENNReal.ofReal))

theorem baseDensityRepresentative_det_ae (D : DiffusionFamily)
    (h0 : D.IsAdmissibleAt 0) {n : ℕ} (x : Row n) (hx : ∀ i, x i ∈ D.interval)
    (t : Time) (ht : 0 < t) :
    (fun y => InterlacingDiffusions.determinantKernel
      (baseDensityRepresentative D h0 t ht) x y) =ᵐ[volume.restrict (orderedIn D.interval n)]
      (fun y => (Matrix.of fun i j : Fin n => D.p t (x i) (y j)).det) := by
  let μ := volume.restrict D.interval
  have hi (i j : Fin n) : ∀ᵐ y ∂Measure.pi (fun _ : Fin n => μ),
      baseDensityRepresentative D h0 t ht (x i) (y j) = D.p t (x i) (y j) :=
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => μ) (i := j)).eventually
      (baseDensityRepresentative_ae D h0 t ht (hx i))
  have hf : (fun y => InterlacingDiffusions.determinantKernel
      (baseDensityRepresentative D h0 t ht) x y) =ᵐ[Measure.pi (fun _ : Fin n => μ)]
      (fun y => (Matrix.of fun i j : Fin n => D.p t (x i) (y j)).det) := by
    filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hi i))] with y hy
    unfold InterlacingDiffusions.determinantKernel
    congr 1
    ext i j
    exact hy i j
  have hh := ae_restrict_of_ae (s := InterlacingDiffusions.strictChamber n) hf
  rw [show (Measure.pi (fun _ : Fin n => μ)).restrict
      (InterlacingDiffusions.strictChamber n) = volume.restrict (orderedIn D.interval n) from
        restrict_pi_orderedIn D.interval n] at hh
  exact hh

/-- The sole joint Feller input of the pinned deterministic-time killed-law
identification theorem, for the actual untransformed scalar transition rows. -/
def DiffusionFamily.BaseIndependentJointFeller (D : DiffusionFamily) (n : ℕ) : Prop :=
  ∀ f : C_c(InterlacingDiffusions.strictChamber n, ℝ), Continuous
    (fun rz : Time × Row n => InterlacingDiffusions.independentTransitionAction
      (fun t a => (D.transitions 0).kernel t a) rz.1
      (InterlacingDiffusions.chamberAlternatingExtension
        (InterlacingDiffusions.chamberCompactExtension f)) rz.2)

def baseEnsembleHistory (n : ℕ) :
    Filtration Time (inferInstance : MeasurableSpace (EnsemblePath n)) :=
  Filtration.natural observe (fun t => (measurable_observe t).stronglyMeasurable)

theorem independent_base_collision_compl_ae_chamberSurvival
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ} (x : Row n)
    (hx : x ∈ orderedIn D.interval n) (T : Time) :
    (InterlacingDiffusions.collisionEvent (observe (n := n)) T)ᶜ =ᵐ[
      independentLaw (fun _ => D.paths 0) x] chamberSurvival D.interval T := by
  have hstart := independentLaw_ae_start (rate := fun _ : Fin n => 0) hD
    (fun _ => le_rfl) hx.1
  have hmem := independentLaw_ae_mem_interval (rate := fun _ : Fin n => 0) hD
    (fun _ => le_rfl) hx.1
  filter_upwards [hstart, hmem] with w hw0 hwI
  apply propext
  constructor
  · intro hno u hu
    have hinj : ∀ s : Time, s ≤ T → Function.Injective (observe s w) := by
      intro s hs
      by_contra hbad
      exact hno ⟨s, hs, hbad⟩
    refine ⟨fun i => hwI i u, ?_⟩
    exact InterlacingDiffusions.strictMono_of_no_collision (fun s => observe s w)
      (continuous_observe w) (hw0.symm ▸ hx.2) u (fun s hs => hinj s (hs.trans hu))
  · intro hs hcollision
    obtain ⟨u, hu, hbad⟩ := hcollision
    exact hbad (hs u hu).2.injective

theorem measurable_baseDensityRepresentative_det (D : DiffusionFamily)
    (h0 : D.IsAdmissibleAt 0) {n : ℕ} (x : Row n) (t : Time) (ht : 0 < t) :
    Measurable (fun y : Row n => InterlacingDiffusions.determinantKernel
      (baseDensityRepresentative D h0 t ht) x y) := by
  classical
  simp only [InterlacingDiffusions.determinantKernel, Matrix.det_apply', Matrix.of_apply]
  apply Finset.measurable_sum
  intro σ _
  apply measurable_const.mul
  exact Finset.measurable_prod _ (fun i _ =>
    (measurable_baseDensityRepresentative D h0 t ht (x (σ i))).comp (measurable_pi_apply i))

/-- The conditional expectation required by the pinned collision-stopping
argument follows from the actual independent diffusion Markov law. -/
theorem base_alternating_condExp
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ} (x : Row n)
    (hx : ∀ i, x i ∈ D.interval) (T : Time)
    (f : C_c(InterlacingDiffusions.strictChamber n, ℝ)) (s : Time) (hs : s ≤ T) :
    (independentLaw (fun _ => D.paths 0) x)[fun w =>
      InterlacingDiffusions.chamberAlternatingExtension
        (InterlacingDiffusions.chamberCompactExtension f) (observe T w) | baseEnsembleHistory n s] =ᵐ[
          independentLaw (fun _ => D.paths 0) x]
      fun w => InterlacingDiffusions.independentTransitionAction
        (fun t a => (D.transitions 0).kernel t a) (T-s)
        (InterlacingDiffusions.chamberAlternatingExtension
          (InterlacingDiffusions.chamberCompactExtension f)) (observe s w) := by
  have hm := hasMarkovLaw_independentLaw (rate := fun _ : Fin n => 0) hD
    (fun _ => le_rfl) hx
  let F := InterlacingDiffusions.chamberAlternatingExtension
    (InterlacingDiffusions.chamberCompactExtension f)
  have hFc : Continuous F :=
    InterlacingDiffusions.continuous_chamberAlternatingExtension_of_support _
      (InterlacingDiffusions.continuous_chamberCompactExtension f)
      (InterlacingDiffusions.support_chamberCompactExtension f)
  have hFcompact : HasCompactSupport F :=
    InterlacingDiffusions.hasCompactSupport_chamberAlternatingExtension_of_support _
      (InterlacingDiffusions.hasCompactSupport_chamberCompactExtension f)
      (InterlacingDiffusions.support_chamberCompactExtension f)
  obtain ⟨B, hB⟩ := hFcompact.exists_bound_of_continuous hFc
  have hBpos : 0 ≤ B := (norm_nonneg (F (fun _ => 0))).trans (hB _)
  have he := hm.condExp_bounded F hFc.measurable ⟨B, hBpos⟩ hB hs
  simpa only [baseEnsembleHistory, F, independentSemigroup_kernel,
    InterlacingDiffusions.independentTransitionAction] using he

/-- Receiving adapter for the exact pinned killed Karlin--McGregor theorem.
Its joint Feller compact-test input is retained explicitly. -/
theorem DiffusionFamily.IsAdmissible.base_killed_hasDensityOn
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ}
    (hjoint : D.BaseIndependentJointFeller n) (x : Row n)
    (hx : x ∈ orderedIn D.interval n) {T : Time} (hT : 0 < T) :
    HasDensityOn (((independentLaw (fun _ => D.paths 0) x).restrict
      (chamberSurvival D.interval T)).map (observe T)) volume (orderedIn D.interval n)
      (fun y => (Matrix.of fun i j : Fin n => D.p T (x i) (y j)).det) := by
  let P := independentLaw (fun _ => D.paths 0) x
  let q := fun t a => (D.transitions 0).kernel t a
  let μ := volume.restrict D.interval
  let p := baseDensityRepresentative D (hD.2 0 le_rfl) T hT
  let (t : Time) : IsMarkovKernel ((D.transitions 0).kernel t) := (D.transitions 0).isMarkov t
  let (t : Time) (a : ℝ) : IsProbabilityMeasure (q t a) := by dsimp [q]; infer_instance
  let (i : Fin n) : IsProbabilityMeasure (D.paths 0 (x i)) :=
    (hD.2 0 le_rfl).isProbabilityMeasure (hx.1 i)
  let _ : IsProbabilityMeasure P := by dsimp [P, independentLaw]; infer_instance
  have hm := hasMarkovLaw_independentLaw (rate := fun _ : Fin n => 0) hD
    (fun _ => le_rfl) hx.1
  have hinit : ∀ᵐ w ∂P, observe 0 w = x :=
    independentLaw_ae_start (rate := fun _ : Fin n => 0) hD (fun _ => le_rfl) hx.1
  have hind : iIndepFun (fun i w => observe T w i) P :=
    iIndepFun_pi (μ := fun i => D.paths 0 (x i)) (X := fun _ w => w.val T)
      (fun _ => (measurable_scalarObservation T).aemeasurable)
  have hmarg (i : Fin n) : P.map (fun w => observe T w i) = q T (x i) := by
    calc
      _ = (P.map (fun w => w i)).map (scalarObservation T) :=
        (Measure.map_map (measurable_scalarObservation T) (measurable_pi_apply i)).symm
      _ = (D.paths 0 (x i)).map (scalarObservation T) :=
        congrArg (fun ν : Measure RealPath => ν.map (scalarObservation T))
          (measurePreserving_eval (fun i => D.paths 0 (x i)) i).map_eq
      _ = _ := ((hD.2 0 le_rfl).2.2.2 (x i) (hx.1 i)).2.1.map_eq_kernel
        (((hD.2 0 le_rfl).2.2.2 (x i) (hx.1 i)).1.mono fun _ hw => hw.1) T
  have hident := InterlacingDiffusions.killed_terminal_law_identification_of_markov
    P (baseEnsembleHistory n) observe
    (Filtration.stronglyAdapted_natural (fun t => (measurable_observe t).stronglyMeasurable))
    continuous_observe q T (fun a => by simp [q, (D.transitions 0).zero, Kernel.id_apply])
    x hx.2 hinit hind hmarg μ p
    (fun i => measurable_baseDensityRepresentative D _ T hT (x i))
    (fun i a => baseDensityRepresentative_nonneg D _ T hT (x i) a)
    (fun i => baseKernel_eq_densityRepresentative D _ T hT (hx.1 i)) hjoint
    (fun f s hs => base_alternating_condExp hD x hx.1 T f s hs)
  have hmeasure : (Measure.pi (fun _ : Fin n => μ)).restrict
      (InterlacingDiffusions.strictChamber n) = volume.restrict (orderedIn D.interval n) :=
    restrict_pi_orderedIn D.interval n
  rw [hmeasure] at hident
  have hdet := baseDensityRepresentative_det_ae D (hD.2 0 le_rfl) x hx.1 T hT
  have hrepmeas := (measurable_baseDensityRepresentative_det D (hD.2 0 le_rfl) x T hT).aemeasurable
    (μ := volume.restrict (orderedIn D.interval n))
  refine ⟨hrepmeas.congr hdet, ?_, ?_⟩
  · filter_upwards [hident.1, hdet] with y hy heq
    rwa [← heq]
  · have hevent := independent_base_collision_compl_ae_chamberSurvival hD x hx T
    have he := hident.2
    unfold InterlacingDiffusions.collisionKilledTerminalLaw at he
    rw [Measure.restrict_congr_set hevent] at he
    exact he.trans (withDensity_congr_ae (hdet.fun_comp ENNReal.ofReal))

end MatrixBMDrift
