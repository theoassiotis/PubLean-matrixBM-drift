module

public import MatrixBMDrift.Section3CompactFellerStopping
public import MatrixBMDrift.Section3Conditioning

/-! Actual collision-killed determinant laws from interior positive-time
compact-test continuity. The final consumer states the source lifetime-law
identification explicitly. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators CompactlySupported
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace MatrixBMDrift

theorem section3_killed_terminal_integral_eq_determinant_of_positiveTime {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous (fun s => X s ω))
    (Q : MarkovSemigroup ℝ) {I : Set ℝ}
    (hI : ∀ᵐ ω ∂P, ∀ t i, X t ω i ∈ I)
    (hscalar : ScalarPositiveTimeJointFellerOn (fun t x => Q.kernel t x) I)
    (T : ℝ≥0) (hT : 0 < T) (x : Fin n → ℝ)
    (hx : StrictMono x) (hinit : ∀ᵐ ω ∂P, X 0 ω = x)
    (hind : ProbabilityTheory.iIndepFun (fun i ω => X T ω i) P)
    (hmarg : ∀ i, P.map (fun ω => X T ω i) = Q.kernel T (x i))
    (μ : Measure ℝ) [SigmaFinite μ] (p : ℝ → ℝ → ℝ)
    (hp : ∀ i, Measurable (p (x i))) (hpos : ∀ i a, 0 ≤ p (x i) a)
    (hdensity : ∀ i, Q.kernel T (x i) = μ.withDensity (fun a => ENNReal.ofReal (p (x i) a)))
    (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) (hfcompact : HasCompactSupport f)
    (hfsupport : Function.support f ⊆ strictChamber n)
    (hmarkov : ∀ s, s ≤ T →
      P[fun ω => chamberAlternatingExtension f (X T ω) | ℱ s] =ᵐ[P]
        fun ω => independentTransitionAction (fun t x => Q.kernel t x) (T - s) (chamberAlternatingExtension f) (X s ω)) :
    (∫ ω in (collisionEvent X T)ᶜ, f (X T ω) ∂P) =
      ∫ y in strictChamber n, determinantKernel p x y * f y
        ∂Measure.pi (fun _ : Fin n => μ) := by
  have hXT : Measurable (X T) := ((hXa T).mono (ℱ.le T)).measurable
  have hY (i : Fin n) : AEMeasurable (fun ω => X T ω i) P :=
    ((measurable_pi_apply i).comp hXT).aemeasurable
  have hd (i : Fin n) : P.map (fun ω => X T ω i) =
      μ.withDensity (fun a => ENNReal.ofReal (p (x i) a)) :=
    (hmarg i).trans (hdensity i)
  have hpi (i : Fin n) : Integrable (p (x i)) μ := by
    have : IsProbabilityMeasure (μ.withDensity (fun a => ENNReal.ofReal (p (x i) a))) := by
      rw [← hd i]
      infer_instance
    exact integrable_scalarDensity_of_finite μ _ (hp i) (hpos i)
  obtain ⟨B, hbound⟩ := hfcompact.exists_bound_of_continuous hf
  have hB : 0 ≤ B := (norm_nonneg (f (fun _ => 0))).trans (hbound _)
  calc
    _ = ∫ ω, chamberAlternatingExtension f (X T ω) ∂P :=
      section3_killed_terminal_integral_eq_alternating_of_positiveTime P ℱ X hXa hc Q hI hscalar T hT
        x hx hinit f hf hfcompact hfsupport hmarkov
    _ = ∫ y, (∏ i, p (x i) (y i)) * chamberAlternatingExtension f y
        ∂Measure.pi (fun _ : Fin n => μ) :=
      independent_terminal_integral_productDensity P (X T) μ (fun i => p (x i))
        hp hpos hY hind hd _ (measurable_chamberAlternatingExtension hf.measurable)
    _ = _ := integral_scalarProduct_mul_chamberAlternatingExtension μ p x f
      (fun σ => integrable_scalarProduct_chamberTest μ (fun i => p (x (σ i)))
        (fun i => hpi (σ i)) f hf.measurable B hB hbound)

theorem section3_killed_chamber_law_identification_of_positiveTime {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous (fun s => X s ω))
    (Q : MarkovSemigroup ℝ) {I : Set ℝ}
    (hI : ∀ᵐ ω ∂P, ∀ t i, X t ω i ∈ I)
    (hscalar : ScalarPositiveTimeJointFellerOn (fun t x => Q.kernel t x) I)
    (T : ℝ≥0) (hT : 0 < T) (x : Fin n → ℝ)
    (hx : StrictMono x) (hinit : ∀ᵐ ω ∂P, X 0 ω = x)
    (hind : ProbabilityTheory.iIndepFun (fun i ω => X T ω i) P)
    (hmarg : ∀ i, P.map (fun ω => X T ω i) = Q.kernel T (x i))
    (μ : Measure ℝ) [SigmaFinite μ] (p : ℝ → ℝ → ℝ)
    (hp : ∀ i, Measurable (p (x i))) (hpos : ∀ i a, 0 ≤ p (x i) a)
    (hdensity : ∀ i, Q.kernel T (x i) = μ.withDensity (fun a => ENNReal.ofReal (p (x i) a)))
    (hmarkov : ∀ (f : C_c(strictChamber n, ℝ)) s, s ≤ T →
      P[fun ω => chamberAlternatingExtension (chamberCompactExtension f) (X T ω) | ℱ s] =ᵐ[P]
        fun ω => independentTransitionAction (fun t x => Q.kernel t x) (T - s)
          (chamberAlternatingExtension (chamberCompactExtension f)) (X s ω)) :
    (∀ᵐ (y : strictChamber n) ∂(chamberReferenceMeasure (n := n) μ), 0 ≤ determinantKernel p x y) ∧
    collisionKilledChamberLaw P X T =
      (chamberReferenceMeasure (n := n) μ).withDensity
        (fun y => ENNReal.ofReal (determinantKernel p x y)) := by
  have : LocallyCompactSpace (strictChamber n) := (isOpen_strictChamber n).locallyCompactSpace
  let ν := collisionKilledChamberLaw P X T
  let M := chamberReferenceMeasure (n := n) μ
  have hXT : Measurable (X T) := ((hXa T).mono (ℱ.le T)).measurable
  have hpi (i : Fin n) : Integrable (p (x i)) μ := by
    have hdi : P.map (fun ω => X T ω i) =
        μ.withDensity (fun a => ENNReal.ofReal (p (x i) a)) :=
      (hmarg i).trans (hdensity i)
    have : IsProbabilityMeasure (μ.withDensity (fun a => ENNReal.ofReal (p (x i) a))) := by
      rw [← hdi]
      infer_instance
    exact integrable_scalarDensity_of_finite μ _ (hp i) (hpos i)
  have hk : Integrable (fun y : strictChamber n => determinantKernel p x y) M :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_strictChamber n)).mp
      (integrable_determinantKernel_of_scalar μ p x hpi).integrableOn
  have : IsFiniteMeasure ν := by
    dsimp [ν, collisionKilledChamberLaw, collisionKilledTerminalLaw]
    infer_instance
  apply measure_identification_of_signed_compact_tests ν M _ hk
  intro f
  change (∫ y : strictChamber n, f y
    ∂(collisionKilledTerminalLaw P X T).comap Subtype.val) = _
  rw [integral_chamberCompactExtension]
  change (∫ y, chamberCompactExtension f y
    ∂(P.restrict (collisionEvent X T)ᶜ).map (X T)) = _
  rw [integral_map hXT.aemeasurable (continuous_chamberCompactExtension f).measurable.aestronglyMeasurable]
  rw [section3_killed_terminal_integral_eq_determinant_of_positiveTime P ℱ X hXa hc Q hI hscalar T hT x hx hinit
    hind hmarg μ p hp hpos hdensity (chamberCompactExtension f)
    (continuous_chamberCompactExtension f) (hasCompactSupport_chamberCompactExtension f)
    (support_chamberCompactExtension f) (hmarkov f)]
  exact (integral_chamberCompactExtension_mul f _ (determinantKernel p x)).symm

/-- Equality of the whole actual collision-killed terminal law with the ordered
determinant density, derived from deterministic-time Markov and genuine joint
Feller compact tests. The live-subtype proof loses no mass because support on
the strict chamber was proved from actual continuous paths. -/
theorem section3_killed_terminal_law_identification_of_positiveTime {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous (fun s => X s ω))
    (Q : MarkovSemigroup ℝ) {I : Set ℝ}
    (hI : ∀ᵐ ω ∂P, ∀ t i, X t ω i ∈ I)
    (hscalar : ScalarPositiveTimeJointFellerOn (fun t x => Q.kernel t x) I)
    (T : ℝ≥0) (hT : 0 < T) (x : Fin n → ℝ)
    (hx : StrictMono x) (hinit : ∀ᵐ ω ∂P, X 0 ω = x)
    (hind : ProbabilityTheory.iIndepFun (fun i ω => X T ω i) P)
    (hmarg : ∀ i, P.map (fun ω => X T ω i) = Q.kernel T (x i))
    (μ : Measure ℝ) [SigmaFinite μ] (p : ℝ → ℝ → ℝ)
    (hp : ∀ i, Measurable (p (x i))) (hpos : ∀ i a, 0 ≤ p (x i) a)
    (hdensity : ∀ i, Q.kernel T (x i) = μ.withDensity (fun a => ENNReal.ofReal (p (x i) a)))
    (hmarkov : ∀ (f : C_c(strictChamber n, ℝ)) s, s ≤ T →
      P[fun ω => chamberAlternatingExtension (chamberCompactExtension f) (X T ω) | ℱ s] =ᵐ[P]
        fun ω => independentTransitionAction (fun t x => Q.kernel t x) (T - s)
          (chamberAlternatingExtension (chamberCompactExtension f)) (X s ω)) :
    (∀ᵐ y ∂(Measure.pi (fun _ : Fin n => μ)).restrict (strictChamber n),
      0 ≤ determinantKernel p x y) ∧
    collisionKilledTerminalLaw P X T =
      ((Measure.pi (fun _ : Fin n => μ)).restrict (strictChamber n)).withDensity
        (fun y => ENNReal.ofReal (determinantKernel p x y)) := by
  have h := section3_killed_chamber_law_identification_of_positiveTime P ℱ X hXa hc Q hI hscalar T hT x hx hinit
    hind hmarg μ p hp hpos hdensity hmarkov
  have hXT : Measurable (X T) := ((hXa T).mono (ℱ.le T)).measurable
  have hC : MeasurableSet (collisionEvent X T) :=
    ℱ.le T _ (measurableSet_collisionEvent ℱ X hXa hc T)
  refine ⟨(ae_restrict_iff_subtype (measurableSet_strictChamber n)).mpr h.1, ?_⟩
  have he := congrArg (fun ν : Measure (strictChamber n) => ν.map Subtype.val) h.2
  rw [map_collisionKilledChamberLaw P X T x hx hinit (Filter.Eventually.of_forall hc) hC hXT,
    map_chamberReference_withDensity] at he
  exact he


/-- The actual independent base killed law only requires scalar joint weak
continuity at positive times and interior starting points. -/
theorem DiffusionFamily.IsAdmissible.base_killed_hasDensityOn_of_scalarPositiveTime
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ}
    (hscalar : ScalarPositiveTimeJointFellerOn (fun t x => (D.transitions 0).kernel t x) D.interval) (x : Row n)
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
  have hStay : ∀ᵐ w ∂P, ∀ t i, observe t w i ∈ D.interval :=
    (independentLaw_ae_mem_interval (rate := fun _ : Fin n => 0) hD (fun _ => le_rfl) hx.1).mono
      (fun w hw t i => hw i t)
  have hident := section3_killed_terminal_law_identification_of_positiveTime
    P (baseEnsembleHistory n) observe
    (Filtration.stronglyAdapted_natural (fun t => (measurable_observe t).stronglyMeasurable))
    continuous_observe (D.transitions 0) hStay hscalar T hT
    x hx.2 hinit hind hmarg μ p
    (fun i => measurable_baseDensityRepresentative D _ T hT (x i))
    (fun i a => baseDensityRepresentative_nonneg D _ T hT (x i) a)
    (fun i => baseKernel_eq_densityRepresentative D _ T hT (hx.1 i))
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


/-- Section 3 conditioning with the exact positive-time interior scalar
Feller input and the separately stated scalar compact-tube support input. -/
theorem section3_conditioning_of_scalarPositiveTime_and_scalar_tubes {n : ℕ}
    (D : DiffusionFamily) (rate : Row n) (hD : D.IsAdmissible)
    (hAO : D.AsymptoticallyOrdered) (hstrict : StrictMono rate)
    (hr : ∀ i, 0 ≤ rate i) (hscalar : ScalarPositiveTimeJointFellerOn (fun t x => (D.transitions 0).kernel t x) D.interval)
    (hscalarTubes : ∀ x ∈ orderedIn D.interval n, ∃ t : Time, 0 < t ∧
      ∀ i, D.ScalarCompactTubePositiveAt (x i) t) :
    ∃ Q : MarkovSemigroup (Row n),
      (∀ x ∈ orderedIn D.interval n,
        let P := independentLaw (fun i => D.paths (rate i)) x
        let A := noCollision (n := n) D.interval
        0 < determinantH D.eigenfunction rate x ∧
        P A = ENNReal.ofReal
          (determinantH D.eigenfunction rate x / ∏ i, D.eigenfunction (rate i) (x i)) ∧
        HasMarkovLaw (ProbabilityTheory.cond P A) observe Q) ∧
      ∀ x ∈ orderedIn D.interval n, ∀ t : Time, 0 < t →
        HasDensityOn (Q.kernel t x) volume (orderedIn D.interval n)
          (generalConditionedDensity D.eigenfunction D.p rate t x) := by
  obtain ⟨z, hz⟩ := hD.1.1
  let a : D.interval := ⟨z, hz⟩
  let K := independentPathKernel D hD rate hr a
  let R := independentSemigroup (fun i => D.absorbedSemigroup (rate i) (hD.2 (rate i) (hr i)))
  have hK x (hx : x ∈ orderedIn D.interval n) :
      K x = independentLaw (fun i => D.paths (rate i)) x :=
    independentPathKernel_apply_of_interior D hD rate hr a hx.1
  have hkilled x (hx : x ∈ orderedIn D.interval n) t (ht : 0 < t) :
      HasDensityOn (((K x).restrict (chamberSurvival D.interval t)).map (observe t))
        volume (orderedIn D.interval n) (tiltedKilledDensity D rate t x) := by
    rw [hK x hx]
    exact tiltedKilledDensity_of_base_killed_density hD hr hx
      (hD.base_killed_hasDensityOn_of_scalarPositiveTime hscalar x hx ht)
  apply section3_conditioning_of_killed_density_core D rate hD hAO hstrict hr K R
    (independentPathKernel_hasMarkovLaw D hD rate hr a)
    (independentPathKernel_ae_start D hD rate hr a) hK hkilled
  intro hreal x hx
  obtain ⟨t, ht, htube⟩ := hscalarTubes x hx
  exact determinantH_pos_of_noCollision_and_baseOpenSupport hD hstrict hr hreal hx ht
    (hD.base_killed_hasDensityOn_of_scalarPositiveTime hscalar x hx ht)
    (baseKilled_hasOpenChamberSupport_of_scalar_tubes hD x hx ht htube)


section ActualLifetime

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Time → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration Time mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  (D : DiffusionFamily) {c : ℝ} {E : ScalarInteriorExhaustion D.interval c}
  (F : LifetimeScalarKernelFamily D.a D.b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn D.a D.b D.interval)

/-- Exact compact-test Karlin--McGregor consumer of the final pinned actual
scalar lifetime Feller theorem. The identification premise concerns only the
supplied scalar zero-rate kernel on interior starts. -/
theorem DiffusionFamily.base_killed_hasDensityOn_of_actualLifetime
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hIdent : D.BaseLifetimeKernelIdentification F R) (hD : D.IsAdmissible)
    {n : ℕ} (x : Row n) (hx : x ∈ orderedIn D.interval n) {T : Time} (hT : 0 < T) :
    HasDensityOn (((independentLaw (fun _ => D.paths 0) x).restrict
      (chamberSurvival D.interval T)).map (observe T)) volume (orderedIn D.interval n)
      (fun y => (Matrix.of fun i j : Fin n => D.p T (x i) (y j)).det) :=
  hD.base_killed_hasDensityOn_of_scalarPositiveTime
    (D.scalarPositiveTimeJointFellerOn_of_actualLifetime F R hNull hIdent) x hx hT

/-- The complete Section 3 conditioning conclusion from the actual scalar
lifetime identification and the separately recorded scalar tube support.
No global joint-Feller extension is assumed. -/
theorem section3_conditioning_of_actualLifetime_and_scalar_tubes {n : ℕ}
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hIdent : D.BaseLifetimeKernelIdentification F R)
    (rate : Row n) (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (hstrict : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hscalarTubes : ∀ x ∈ orderedIn D.interval n, ∃ t : Time, 0 < t ∧
      ∀ i, D.ScalarCompactTubePositiveAt (x i) t) :
    ∃ Q : MarkovSemigroup (Row n),
      (∀ x ∈ orderedIn D.interval n,
        let P := independentLaw (fun i => D.paths (rate i)) x
        let A := noCollision (n := n) D.interval
        0 < determinantH D.eigenfunction rate x ∧
        P A = ENNReal.ofReal
          (determinantH D.eigenfunction rate x / ∏ i, D.eigenfunction (rate i) (x i)) ∧
        HasMarkovLaw (ProbabilityTheory.cond P A) observe Q) ∧
      ∀ x ∈ orderedIn D.interval n, ∀ t : Time, 0 < t →
        HasDensityOn (Q.kernel t x) volume (orderedIn D.interval n)
          (generalConditionedDensity D.eigenfunction D.p rate t x) :=
  section3_conditioning_of_scalarPositiveTime_and_scalar_tubes D rate hD hAO hstrict hr
    (D.scalarPositiveTimeJointFellerOn_of_actualLifetime F R hNull hIdent) hscalarTubes

end ActualLifetime

end MatrixBMDrift
