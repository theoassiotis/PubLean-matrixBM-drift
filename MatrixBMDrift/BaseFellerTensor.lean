module

public import MatrixBMDrift.BaseKilledKarlinMcGregor
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi





@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction CompactlySupported

namespace MatrixBMDrift

/-- Scalar weak continuity tensors to all bounded continuous finite-row tests,
not only to products of one-coordinate tests. -/
theorem continuous_integral_finite_product {X : Type*} [TopologicalSpace X] {n : ℕ}
    (μ : Fin n → X → Measure ℝ) [∀ i x, IsProbabilityMeasure (μ i x)]
    (hμ : ∀ i, ∀ f : ℝ →ᵇ ℝ, Continuous (fun x => ∫ y, f y ∂μ i x))
    (F : Row n →ᵇ ℝ) :
    Continuous (fun x => ∫ y, F y ∂Measure.pi (fun i => μ i x)) := by
  let p (i : Fin n) (x : X) : ProbabilityMeasure ℝ := ⟨μ i x, inferInstance⟩
  have hp (i : Fin n) : Continuous (p i) :=
    ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr (hμ i)
  have hprod : Continuous (fun x => ProbabilityMeasure.pi (fun i => p i x)) :=
    ProbabilityMeasure.continuous_pi.comp (continuous_pi hp)
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).comp hprod

/-- Continuous sample paths already give continuity in time, including zero,
at each fixed initial state. This does not assert joint continuity in the start. -/
theorem continuous_transition_action_time_of_continuous_paths {Ω E : Type*}
    [MeasurableSpace Ω] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : Measure Ω) {X : Time → Ω → E} {Q : MarkovSemigroup E}
    (hP : HasMarkovLaw P X Q) {x : E} (hstart : ∀ᵐ ω ∂P, X 0 ω = x)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (F : E →ᵇ ℝ) :
    Continuous (fun t => ∫ y, F y ∂Q.kernel t x) := by
  let : IsProbabilityMeasure P := hP.1
  have heq (t : Time) : (∫ y, F y ∂Q.kernel t x) = ∫ ω, F (X t ω) ∂P := by
    rw [← hP.map_eq_kernel hstart t]
    exact integral_map_of_stronglyMeasurable (hP.2.1 t) F.continuous.measurable.stronglyMeasurable
  simp_rw [heq]
  apply continuous_of_dominated (bound := fun _ => ‖F‖)
  · intro t
    exact (F.continuous.measurable.comp (hP.2.1 t)).aestronglyMeasurable
  · intro t
    exact Filter.Eventually.of_forall fun ω => F.norm_coe_le_norm (X t ω)
  · exact integrable_const _
  · exact hcont.mono fun _ hc => F.continuous.comp hc

theorem DiffusionFamily.IsAdmissibleAt.continuous_kernel_action_time {D : DiffusionFamily}
    {rate : ℝ} (hD : D.IsAdmissibleAt rate) {x : ℝ} (hx : x ∈ D.interval)
    (F : ℝ →ᵇ ℝ) : Continuous (fun t => ∫ y, F y ∂(D.transitions rate).kernel t x) := by
  exact continuous_transition_action_time_of_continuous_paths (D.paths rate x)
    (hD.2.2.2 x hx).2.1 ((hD.2.2.2 x hx).1.mono fun _ hw => hw.1)
    (Filter.Eventually.of_forall fun w => w.property) F

theorem DiffusionFamily.continuous_baseIndependentAction_time (D : DiffusionFamily)
    (hD : D.IsAdmissible) {n : ℕ} {x : Row n} (hx : ∀ i, x i ∈ D.interval)
    (F : Row n →ᵇ ℝ) : Continuous (fun t => InterlacingDiffusions.independentTransitionAction
      (fun t a => (D.transitions 0).kernel t a) t F x) := by
  have hP := hasMarkovLaw_independentLaw (rate := fun _ : Fin n => 0) hD (fun _ => le_rfl) hx
  have h := continuous_transition_action_time_of_continuous_paths
    (independentLaw (fun _ => D.paths 0) x) hP (independentLaw_ae_start hD (fun _ => le_rfl) hx)
    (Filter.Eventually.of_forall continuous_observe) F
  simpa only [independentSemigroup_kernel, InterlacingDiffusions.independentTransitionAction] using h

/-- Scalar joint Feller continuity restricted to the actual interior starts. -/
def ScalarJointFellerOn (q : Time → ℝ → Measure ℝ) (I : Set ℝ) : Prop :=
  ∀ f : ℝ →ᵇ ℝ, Continuous (fun p : Time × I => ∫ y, f y ∂q p.1 p.2.val)

theorem continuous_independentTransitionAction_interior {n : ℕ}
    (q : Time → ℝ → Measure ℝ) {I : Set ℝ}
    (hprob : ∀ t x, x ∈ I → IsProbabilityMeasure (q t x))
    (hscalar : ScalarJointFellerOn q I) (F : Row n →ᵇ ℝ) :
    Continuous (fun p : Time × (Fin n → I) =>
      InterlacingDiffusions.independentTransitionAction q p.1 F (fun i => (p.2 i).val)) := by
  let μ (i : Fin n) (p : Time × (Fin n → I)) := q p.1 (p.2 i).val
  let (i : Fin n) (p : Time × (Fin n → I)) : IsProbabilityMeasure (μ i p) :=
    hprob p.1 (p.2 i).val (p.2 i).property
  apply continuous_integral_finite_product μ
  intro i f
  exact (hscalar f).comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))

/-- The positive-time scalar continuity supplied by the pinned actual lifetime
kernel theorem, without an unproved joint limit at time zero. -/
def ScalarPositiveTimeJointFellerOn (q : Time → ℝ → Measure ℝ) (I : Set ℝ) : Prop :=
  ∀ f : ℝ →ᵇ ℝ, Continuous
    (fun p : {t : Time // 0 < t} × I => ∫ y, f y ∂q p.1.val p.2.val)

theorem continuous_independentTransitionAction_interior_posTime {n : ℕ}
    (q : Time → ℝ → Measure ℝ) {I : Set ℝ}
    (hprob : ∀ t x, x ∈ I → IsProbabilityMeasure (q t x))
    (hscalar : ScalarPositiveTimeJointFellerOn q I) (F : Row n →ᵇ ℝ) :
    Continuous (fun p : {t : Time // 0 < t} × (Fin n → I) =>
      InterlacingDiffusions.independentTransitionAction q p.1.val F (fun i => (p.2 i).val)) := by
  let μ (i : Fin n) (p : {t : Time // 0 < t} × (Fin n → I)) := q p.1.val (p.2 i).val
  let (i : Fin n) (p : {t : Time // 0 < t} × (Fin n → I)) : IsProbabilityMeasure (μ i p) :=
    hprob p.1.val (p.2 i).val (p.2 i).property
  apply continuous_integral_finite_product μ
  intro i f
  exact (hscalar f).comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))

/-- Joint continuity only at interior starts and positive residual times is
enough for continuity of the backward test along an interior continuous path
when its observation horizon is strictly earlier than its terminal horizon. -/
theorem continuous_truncated_backward_of_scalarPositiveTime {n : ℕ}
    (q : Time → ℝ → Measure ℝ) {I : Set ℝ}
    (hprob : ∀ t x, x ∈ I → IsProbabilityMeasure (q t x))
    (hscalar : ScalarPositiveTimeJointFellerOn q I) (F : Row n →ᵇ ℝ)
    (X : Time → Row n) (hX : Continuous X) (hXI : ∀ t i, X t i ∈ I)
    (T S : Time) (hST : S < T) :
    Continuous (fun s : Time => InterlacingDiffusions.independentTransitionAction q
      (T - min s S) F (X (min s S))) := by
  let τ (s : Time) : {t : Time // 0 < t} :=
    ⟨T - min s S, tsub_pos_iff_lt.mpr ((min_le_right s S).trans_lt hST)⟩
  let Y (s : Time) (i : Fin n) : I := ⟨X (min s S) i, hXI (min s S) i⟩
  have hτ : Continuous τ := by
    apply Continuous.subtype_mk
    fun_prop
  have hY : Continuous Y := by
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    exact (continuous_apply i).comp (hX.comp (continuous_id.min continuous_const))
  exact (continuous_independentTransitionAction_interior_posTime q hprob hscalar F).comp
    (hτ.prodMk hY)

/-- The actual alternating extension of a compact chamber test, packaged as a
bounded continuous row test for the weak-product continuity theorem. -/
noncomputable def alternatingChamberBoundedTest {n : ℕ}
    (f : C_c(InterlacingDiffusions.strictChamber n, ℝ)) : Row n →ᵇ ℝ :=
  let g := InterlacingDiffusions.chamberCompactExtension f
  let A : C_c(Row n, ℝ) :=
    ⟨⟨InterlacingDiffusions.chamberAlternatingExtension g,
      InterlacingDiffusions.continuous_chamberAlternatingExtension_of_support g
        (InterlacingDiffusions.continuous_chamberCompactExtension f)
        (InterlacingDiffusions.support_chamberCompactExtension f)⟩,
      InterlacingDiffusions.hasCompactSupport_chamberAlternatingExtension_of_support g
        (InterlacingDiffusions.hasCompactSupport_chamberCompactExtension f)
        (InterlacingDiffusions.support_chamberCompactExtension f)⟩
  A.toBoundedContinuousFunction

@[simp] theorem alternatingChamberBoundedTest_apply {n : ℕ}
    (f : C_c(InterlacingDiffusions.strictChamber n, ℝ)) (x : Row n) :
    alternatingChamberBoundedTest f x = InterlacingDiffusions.chamberAlternatingExtension
      (InterlacingDiffusions.chamberCompactExtension f) x := rfl

def DiffusionFamily.BaseIndependentJointFellerOnInterior (D : DiffusionFamily) (n : ℕ) : Prop :=
  ∀ f : C_c(InterlacingDiffusions.strictChamber n, ℝ), Continuous
    (fun p : Time × (Fin n → D.interval) => InterlacingDiffusions.independentTransitionAction
      (fun t a => (D.transitions 0).kernel t a) p.1
      (InterlacingDiffusions.chamberAlternatingExtension
        (InterlacingDiffusions.chamberCompactExtension f)) (fun i => (p.2 i).val))

theorem DiffusionFamily.baseIndependentJointFellerOnInterior_of_scalar
    (D : DiffusionFamily) (n : ℕ)
    (hscalar : ScalarJointFellerOn (fun t a => (D.transitions 0).kernel t a) D.interval) :
    D.BaseIndependentJointFellerOnInterior n := by
  intro f
  have hprob (t : Time) (x : ℝ) (_ : x ∈ D.interval) :
      IsProbabilityMeasure ((D.transitions 0).kernel t x) := by
    let := (D.transitions 0).isMarkov t
    infer_instance
  exact continuous_independentTransitionAction_interior _ hprob hscalar
    (alternatingChamberBoundedTest f)

theorem DiffusionFamily.continuous_baseAlternatingAction_interior_posTime
    (D : DiffusionFamily) {n : ℕ}
    (hscalar : ScalarPositiveTimeJointFellerOn (fun t a => (D.transitions 0).kernel t a) D.interval)
    (f : C_c(InterlacingDiffusions.strictChamber n, ℝ)) :
    Continuous (fun p : {t : Time // 0 < t} × (Fin n → D.interval) =>
      InterlacingDiffusions.independentTransitionAction
        (fun t a => (D.transitions 0).kernel t a) p.1.val
        (InterlacingDiffusions.chamberAlternatingExtension
          (InterlacingDiffusions.chamberCompactExtension f)) (fun i => (p.2 i).val)) := by
  have hprob (t : Time) (x : ℝ) (_ : x ∈ D.interval) :
      IsProbabilityMeasure ((D.transitions 0).kernel t x) := by
    let := (D.transitions 0).isMarkov t
    infer_instance
  exact continuous_independentTransitionAction_interior_posTime _ hprob hscalar
    (alternatingChamberBoundedTest f)

/-- The original global joint-Feller premise follows from global scalar weak
joint continuity. This theorem deliberately does not infer the scalar premise
at exterior starts from admissibility, which constrains only interior starts. -/
theorem DiffusionFamily.baseIndependentJointFeller_of_scalar
    (D : DiffusionFamily) (n : ℕ)
    (hscalar : ∀ f : ℝ →ᵇ ℝ, Continuous
      (fun p : Time × ℝ => ∫ y, f y ∂(D.transitions 0).kernel p.1 p.2)) :
    D.BaseIndependentJointFeller n := by
  intro f
  let μ (i : Fin n) (p : Time × Row n) := (D.transitions 0).kernel p.1 (p.2 i)
  let (i : Fin n) (p : Time × Row n) : IsProbabilityMeasure (μ i p) := by
    let := (D.transitions 0).isMarkov p.1
    infer_instance
  apply continuous_integral_finite_product μ (F := alternatingChamberBoundedTest f)
  intro i g
  exact (hscalar g).comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))

end MatrixBMDrift
