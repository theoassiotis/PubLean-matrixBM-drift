module

public import MatrixBMDrift.Section4GeneralStrongSteps
public import MatrixBMDrift.Section4GeneralStrongSchedule
public import MatrixBMDrift.Section4StrongBesqStepStates

/-! General original-space typed rows and their native causal recursion states. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Multilevel InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace MatrixBMDrift

/-- Output of the local original-space construction before changing its
finite row coordinate type back to the native array carrier. -/
structure Section4GeneralStrongTypedStep
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {m r : ℕ}
    (P : Measure Ω) (F : Filtration Time mΩ)
    (Y : Time → Ω → Row r) (ζ : Ω → Row m) (W : Time → Ω → Row m)
    (a β : ℝ → ℝ) (w : InterlacingWallIndices (Fin m) (Fin r))
    (d : Time → Row m → Row m → ℝ) where
  path : Time → Ω → Row m
  lowerPush : Time → Ω → Row m
  upperPush : Time → Ω → Row m
  initial : path 0 = ζ
  raw_path : StronglyAdapted F path
  raw_lowerPush : StronglyAdapted F lowerPush
  raw_upperPush : StronglyAdapted F upperPush
  continuous : ∀ᵐ ω ∂P, Continuous (fun t => path t ω)
  lowerPush_continuous : ∀ᵐ ω ∂P, Continuous (fun t => lowerPush t ω)
  upperPush_continuous : ∀ᵐ ω ∂P, Continuous (fun t => upperPush t ω)
  positive : ∀ᵐ ω ∂P, ∀ t, path t ω ∈ positiveChamber m
  law : ∃ Q : MarkovSemigroup (Row m), HasMarkovLaw P path Q ∧ HasInteriorDensity Q d
  reflected : IsReflectedAbove P Y path W lowerPush upperPush a β w.lower w.upper
  full_factor : ∃ g : (Time → Row r) × (Row m × (Time → Row m)) → Time → Row m,
    Measurable g ∧ (fun ω => g ((fun t => Y t ω),ζ ω,fun t => W t ω)) =ᵐ[P]
      fun ω t => path t ω

theorem Section4StrongRow.general_typed_step
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {m r : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration Time mΩ} (F : Filtration Time mΩ)
    {B : Fin m → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {Y : Time → Ω → Row (r+1)} {ζ : Ω → Row m} {a β : ℝ → ℝ}
    {w : InterlacingWallIndices (Fin m) (Fin (r+1))}
    (U : Section4StrongRow P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) β (Ioi 0) w ζ Y)
    (hInit : U.path 0 = ζ) (hY : StronglyAdapted ℱ Y)
    (hYraw : StronglyAdapted F Y)
    (hWraw : StronglyAdapted F (reflectedRowDriver B))
    (hZraw : Measurable[F 0] ζ)
    (hInd : iIndepFun (fun i ω t => B i t ω) P)
    (hFresh : IndepFun (fun ω => ((fun t => Y t ω),ζ ω)) (fun ω t i => B i t ω) P)
    (hRaw : ∀ t,
      let G := naturalPast Y t ⊔ naturalPast (reflectedRowDriver B) t ⊔
        MeasurableSpace.comap (U.path 0) inferInstance
      Measurable[G] (U.path t) ∧ Measurable[G] (U.lowerPush t) ∧ Measurable[G] (U.upperPush t))
    (hReads : HasOriginalReflectedRowReadouts P ζ B U.path U.lowerPush U.upperPush Y)
    {M : Measure (Row m)} {link : Row m → Measure (Row (r+1))}
    {d : Time → Row m → Row m → ℝ}
    (hProjection : HasTwoLevelProjection P Y U.path M link d) :
    Nonempty (Section4GeneralStrongTypedStep P F Y ζ (reflectedRowDriver B) a β w d) := by
  obtain ⟨Q,hD,hQ,_,hPos,_⟩ := hProjection
  have hRawLE (t : Time) : naturalPast Y t ⊔ naturalPast (reflectedRowDriver B) t ⊔
      MeasurableSpace.comap (U.path 0) inferInstance ≤ F t := by
    rw [hInit]
    exact sup_le (sup_le
      (naturalPast_le_filtration F Y (fun s => (hYraw s).measurable) t)
      (naturalPast_le_filtration F _ (fun s => (hWraw s).measurable) t))
      ((hZraw.mono (F.mono bot_le) le_rfl).comap_le)
  have hWeak : ∀ᵐ ω ∂P, ∀ t, weakPositiveRow (U.path t ω) :=
    hPos.mono fun _ hp t => ⟨(hp t).1,(hp t).2.monotone⟩
  exact ⟨⟨U.path,U.lowerPush,U.upperPush,hInit,
    fun t => ((hRaw t).1.mono (hRawLE t) le_rfl).stronglyMeasurable,
    fun t => ((hRaw t).2.1.mono (hRawLE t) le_rfl).stronglyMeasurable,
    fun t => ((hRaw t).2.2.mono (hRawLE t) le_rfl).stronglyMeasurable,
    U.continuous,U.lowerPush_continuous,U.upperPush_continuous,hPos,⟨Q,hQ,hD⟩,
    U.isReflectedAbove hY hInd (by rw [hInit]; exact hFresh) hRaw hWeak,
    HasOriginalReflectedRowReadouts.full_path_factor hReads⟩⟩

/-- Change only finite row coordinates and compose the new local factor
with the retained original causal prefix. -/
@[simps! path lowerPush upperPush]
def Section4GeneralStrongTypedStep.to_causalRowState
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration Time mΩ}
    {ξ : ∀ j, Ω → HalfArrayRow j}
    {noise : ∀ j, Ω → Time → HalfArrayRow j}
    {Law : ∀ j, (Time → Ω → HalfArrayRow j) → Prop}
    {j r m : ℕ} (hl : (j+2)/2=r) (hu : (j+1+2)/2=m)
    (S : Section4CausalRowState P ℱ ξ noise Law j)
    {a β : ℝ → ℝ} {w : InterlacingWallIndices (Fin m) (Fin r)}
    {d : Time → Row m → Row m → ℝ}
    (T : Section4GeneralStrongTypedStep P ℱ
      (fun t ω => halfArrayRowEquiv hl (S.path t ω))
      (fun ω => halfArrayRowEquiv hu (ξ (j+1) ω))
      (fun t ω => halfArrayRowEquiv hu (noise (j+1) ω t)) a β w d)
    (hLaw : Law (j+1) (fun t ω => (halfArrayRowEquiv hu).symm (T.path t ω))) :
    Section4CausalRowState P ℱ ξ noise Law (j+1) := by
  let e := halfArrayRowEquiv hu
  let path := fun t ω => e.symm (T.path t ω)
  let lp := fun t ω => e.symm (T.lowerPush t ω)
  let up := fun t ω => e.symm (T.upperPush t ω)
  have hInit : path 0 = ξ (j+1) := by
    funext ω
    change e.symm (T.path 0 ω) = _
    rw [T.initial]
    exact e.symm_apply_apply _
  have hCont : ∀ᵐ ω ∂P, Continuous (fun t => path t ω) :=
    T.continuous.mono fun _ hc => (continuous_halfArrayRowEquiv_symm hu).comp hc
  have hPos : ∀ᵐ ω ∂P, ∀ t, path t ω ∈ positiveChamber ((j+1+2)/2) := by
    filter_upwards [T.positive] with ω hp t
    apply (halfArrayRowEquiv_positiveChamber hu (path t ω)).mp
    simpa only [path,e,MeasurableEquiv.apply_symm_apply] using hp t
  let g := Classical.choose T.full_factor
  have hg := (Classical.choose_spec T.full_factor).1
  have hgEq := (Classical.choose_spec T.full_factor).2
  let prepare (p : (Time → HalfArrayRow j) ×
      (HalfArrayRow (j+1) × (Time → HalfArrayRow (j+1)))) :
      (Time → Row r) × (Row m × (Time → Row m)) :=
    ((fun t => halfArrayRowEquiv hl (p.1 t)),
      e p.2.1,fun t => e (p.2.2 t))
  have hPrepare : Measurable prepare :=
    (Measurable.of_eval fun t => (halfArrayRowEquiv hl).measurable.comp
      ((measurable_pi_apply t).comp measurable_fst)).prodMk
      ((e.measurable.comp measurable_snd.fst).prodMk
        (Measurable.of_eval fun t => e.measurable.comp
          ((measurable_pi_apply t).comp measurable_snd.snd)))
  let read (p : (Time → HalfArrayRow j) ×
      (HalfArrayRow (j+1) × (Time → HalfArrayRow (j+1)))) (t : Time) :=
    e.symm (g (prepare p) t)
  have hRead : Measurable read := Measurable.of_eval fun t =>
    e.symm.measurable.comp ((measurable_pi_apply t).comp (hg.comp hPrepare))
  have hReadEq : (fun ω => read ((fun t => S.path t ω),ξ (j+1) ω,noise (j+1) ω)) =ᵐ[P]
      fun ω t => path t ω := by
    filter_upwards [hgEq] with ω he
    exact congrArg (fun p t => e.symm (p t)) he
  refine ⟨path,lp,up,hInit,?_,?_,?_,?_,?_,?_,hLaw,
    S.next_factor path read hRead hReadEq⟩
  · intro t
    exact (e.symm.measurable.comp (T.raw_path t).measurable).stronglyMeasurable
  · intro t
    exact (e.symm.measurable.comp (T.raw_lowerPush t).measurable).stronglyMeasurable
  · intro t
    exact (e.symm.measurable.comp (T.raw_upperPush t).measurable).stronglyMeasurable
  · filter_upwards [hCont,hPos] with ω hc hp
    exact ⟨hc,hp⟩
  · exact T.lowerPush_continuous.mono fun _ hc => (continuous_halfArrayRowEquiv_symm hu).comp hc
  · exact T.upperPush_continuous.mono fun _ hc => (continuous_halfArrayRowEquiv_symm hu).comp hc

section LocalCertificates
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration Time mΩ}
    {ξ : ∀ j, Ω → HalfArrayRow j}
    {noise : ∀ j, Ω → Time → HalfArrayRow j}
    {Law : ∀ j, (Time → Ω → HalfArrayRow j) → Prop}

/-- The equal-row reflected certificate, in the concrete row coordinates. -/
def Section4GeneralStrongEqualCertificate (D : DiffusionFamily) (parameter : ℕ → ℝ) (m : ℕ)
    (S : Section4CausalRowState P ℱ ξ noise Law (2*m))
    (T : Section4CausalRowState P ℱ ξ noise Law (2*m+1)) : Prop :=
  IsReflectedAbove P
    (fun t ω => halfArrayRowEquiv (halfArrayRow_width_even m) (S.path t ω))
    (fun t ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (T.path t ω))
    (fun t ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (noise (2*m+1) ω t))
    (fun t ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (T.lowerPush t ω))
    (fun t ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (T.upperPush t ω))
    D.a (fun z => deriv D.a z-wideDrift D.a D.b (D.eigenfunction (parameter (m+1))) z)
    (InterlacingWallIndices.equal (m+1)).lower (InterlacingWallIndices.equal (m+1)).upper

/-- The unequal-row reflected certificate, in the concrete row coordinates. -/
def Section4GeneralStrongUnequalCertificate (D : DiffusionFamily) (parameter : ℕ → ℝ) (m : ℕ)
    (S : Section4CausalRowState P ℱ ξ noise Law (2*m+1))
    (T : Section4CausalRowState P ℱ ξ noise Law (2*m+1+1)) : Prop :=
  IsReflectedAbove P
    (fun t ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (S.path t ω))
    (fun t ω => halfArrayRowEquiv (halfArrayRow_width_even (m+1)) (T.path t ω))
    (fun t ω => halfArrayRowEquiv (halfArrayRow_width_even (m+1)) (noise (2*m+1+1) ω t))
    (fun t ω => halfArrayRowEquiv (halfArrayRow_width_even (m+1)) (T.lowerPush t ω))
    (fun t ω => halfArrayRowEquiv (halfArrayRow_width_even (m+1)) (T.upperPush t ω))
    D.a
    (wideDrift D.a D.b (D.eigenfunction (parameter (m+1))))
    (InterlacingWallIndices.unequal (m+1)).lower (InterlacingWallIndices.unequal (m+1)).upper

/-- The actual parity-dependent reflected equation retained at a native
adjacent stage. The implication presentation exposes parity elimination
without dependent elimination through multiplication of row indices. -/
def Section4GeneralStrongLocal (D : DiffusionFamily) (parameter : ℕ → ℝ) (j : ℕ)
    (S : Section4CausalRowState P ℱ ξ noise Law j)
    (T : Section4CausalRowState P ℱ ξ noise Law (j+1)) : Prop :=
  (∀ m (h : j=2*m), Section4GeneralStrongEqualCertificate D parameter m
    (h ▸ S) ((congrArg (fun k => k+1) h) ▸ T)) ∧
  (∀ m (h : j=2*m+1), Section4GeneralStrongUnequalCertificate D parameter m
    (h ▸ S) ((congrArg (fun k => k+1) h) ▸ T))

theorem Section4GeneralStrongLocal.equal {D : DiffusionFamily} {parameter : ℕ → ℝ} (m : ℕ)
    (S : Section4CausalRowState P ℱ ξ noise Law (2*m))
    (T : Section4CausalRowState P ℱ ξ noise Law (2*m+1))
    (h : Section4GeneralStrongEqualCertificate D parameter m S T) :
    Section4GeneralStrongLocal D parameter (2*m) S T := by
  constructor
  · intro m' hm
    have he : m'=m := by omega
    subst m'
    simpa only [eq_rec_constant] using h
  · intro m' hm
    omega

theorem Section4GeneralStrongLocal.unequal {D : DiffusionFamily} {parameter : ℕ → ℝ} (m : ℕ)
    (S : Section4CausalRowState P ℱ ξ noise Law (2*m+1))
    (T : Section4CausalRowState P ℱ ξ noise Law (2*m+1+1))
    (h : Section4GeneralStrongUnequalCertificate D parameter m S T) :
    Section4GeneralStrongLocal D parameter (2*m+1) S T := by
  constructor
  · intro m' hm
    omega
  · intro m' hm
    have he : m'=m := by omega
    subst m'
    simpa only [eq_rec_constant] using h

theorem Section4GeneralStrongLocal.equal_reflected {D : DiffusionFamily} {parameter : ℕ → ℝ} {m : ℕ}
    {S : Section4CausalRowState P ℱ ξ noise Law (2*m)}
    {T : Section4CausalRowState P ℱ ξ noise Law (2*m+1)}
    (h : Section4GeneralStrongLocal D parameter (2*m) S T) :
    Section4GeneralStrongEqualCertificate D parameter m S T := h.1 m rfl

theorem Section4GeneralStrongLocal.unequal_reflected {D : DiffusionFamily} {parameter : ℕ → ℝ} {m : ℕ}
    {S : Section4CausalRowState P ℱ ξ noise Law (2*m+1)}
    {T : Section4CausalRowState P ℱ ξ noise Law (2*m+1+1)}
    (h : Section4GeneralStrongLocal D parameter (2*m+1) S T) :
    Section4GeneralStrongUnequalCertificate D parameter m S T := h.2 m rfl

end LocalCertificates

/-- Finish the native equal-width recursive step from its typed output. -/
theorem Section4GeneralStrongTypedStep.equal_causal_state
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration Time mΩ}
    {ξ : ∀ j, Ω → HalfArrayRow j}
    {noise : ∀ j, Ω → Time → HalfArrayRow j}
    {dualP : ℝ → Time → ℝ → ℝ → ℝ} {parameter : ℕ → ℝ} {D : DiffusionFamily} {m : ℕ}
    (S : Section4CausalRowState P ℱ ξ noise
      (fun j X => Section4GeneralStrongRowLaw dualP parameter D j P X) (2*m))
    (T : Section4GeneralStrongTypedStep P ℱ
      (fun t ω => halfArrayRowEquiv (halfArrayRow_width_even m) (S.path t ω))
      (fun ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (ξ (2*m+1) ω))
      (fun t ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (noise (2*m+1) ω t))
      D.a (fun z => deriv D.a z-wideDrift D.a D.b (D.eigenfunction (parameter (m+1))) z) (InterlacingWallIndices.equal (m+1))
      (dualConditionedDensity D (dualP (parameter (m+1)))
        (gibbsRatePrefix parameter (m+1)) (parameter (m+1)))) :
    ∃ U : Section4CausalRowState P ℱ ξ noise
        (fun j X => Section4GeneralStrongRowLaw dualP parameter D j P X) (2*m+1),
      Section4GeneralStrongLocal D parameter (2*m) S U := by
  obtain ⟨Q,hQ,hD⟩ := T.law
  have hLaw : Section4GeneralStrongRowLaw dualP parameter D (2*m+1) P
      (fun t ω => (halfArrayRowEquiv (halfArrayRow_width_odd m)).symm (T.path t ω)) := by
    apply Section4GeneralStrongRowLaw.of_odd Q
    · simpa only [MeasurableEquiv.apply_symm_apply] using hQ
    · exact hD
  let U := T.to_causalRowState (halfArrayRow_width_even m) (halfArrayRow_width_odd m) S hLaw
  refine ⟨U,Section4GeneralStrongLocal.equal m S U ?_⟩
  convert T.reflected using 1; rfl

/-- Finish the native unequal-width recursive step from its typed output. -/
theorem Section4GeneralStrongTypedStep.unequal_causal_state
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration Time mΩ}
    {ξ : ∀ j, Ω → HalfArrayRow j}
    {noise : ∀ j, Ω → Time → HalfArrayRow j}
    {dualP : ℝ → Time → ℝ → ℝ → ℝ} {parameter : ℕ → ℝ} {D : DiffusionFamily} {m : ℕ}
    (S : Section4CausalRowState P ℱ ξ noise
      (fun j X => Section4GeneralStrongRowLaw dualP parameter D j P X) (2*m+1))
    (T : Section4GeneralStrongTypedStep P ℱ
      (fun t ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (S.path t ω))
      (fun ω => halfArrayRowEquiv (halfArrayRow_width_even (m+1)) (ξ (2*m+1+1) ω))
      (fun t ω => halfArrayRowEquiv (halfArrayRow_width_even (m+1)) (noise (2*m+1+1) ω t))
      D.a (wideDrift D.a D.b (D.eigenfunction (parameter (m+1))))
      (InterlacingWallIndices.unequal (m+1))
      (generalConditionedDensity D.eigenfunction D.p (gibbsRatePrefix parameter (m+2)))) :
    ∃ U : Section4CausalRowState P ℱ ξ noise
        (fun j X => Section4GeneralStrongRowLaw dualP parameter D j P X) (2*m+1+1),
      Section4GeneralStrongLocal D parameter (2*m+1) S U := by
  obtain ⟨Q,hQ,hD⟩ := T.law
  have hLaw : Section4GeneralStrongRowLaw dualP parameter D (2*m+1+1) P
      (fun t ω => (halfArrayRowEquiv (halfArrayRow_width_even (m+1))).symm (T.path t ω)) := by
    apply Section4GeneralStrongRowLaw.of_even (m := m+1) Q
    · simpa only [MeasurableEquiv.apply_symm_apply] using hQ
    · exact hD
  let U := T.to_causalRowState (halfArrayRow_width_odd m) (halfArrayRow_width_even (m+1)) S hLaw
  refine ⟨U,Section4GeneralStrongLocal.unequal m S U ?_⟩
  convert T.reflected using 1; rfl

end MatrixBMDrift
