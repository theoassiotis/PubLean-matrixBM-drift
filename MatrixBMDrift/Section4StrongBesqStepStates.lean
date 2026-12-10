module

public import MatrixBMDrift.Section4StrongBesqArrayRecursion
public import MatrixBMDrift.Section4StrongBesqParityBasis
public import MatrixBMDrift.Section4StrongBesqDensitySchedule

/-! Native causal states obtained from the actual original-space typed
BESQ row constructors. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Multilevel InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace MatrixBMDrift

 theorem continuous_halfArrayRowEquiv {j r : ℕ} (h : (j+2)/2=r) :
    Continuous (halfArrayRowEquiv h) := by
  subst r
  exact continuous_id

 theorem continuous_halfArrayRowEquiv_symm {j r : ℕ} (h : (j+2)/2=r) :
    Continuous (halfArrayRowEquiv h).symm := by
  subst r
  exact continuous_id

 theorem halfArrayRowEquiv_positiveChamber {j r : ℕ} (h : (j+2)/2=r)
    (x : HalfArrayRow j) :
    halfArrayRowEquiv h x ∈ positiveChamber r ↔ x ∈ positiveChamber ((j+2)/2) := by
  subst r
  rfl

/-- Change only finite row coordinates and compose the new local factor
with the retained original causal prefix. -/
@[simps! path lowerPush upperPush]
def Section4StrongBesqTypedStep.to_causalRowState
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration Time mΩ}
    {ξ : ∀ j, Ω → HalfArrayRow j}
    {noise : ∀ j, Ω → Time → HalfArrayRow j}
    {Law : ∀ j, (Time → Ω → HalfArrayRow j) → Prop}
    {j r m : ℕ} (hl : (j+2)/2=r) (hu : (j+1+2)/2=m)
    (S : Section4CausalRowState P ℱ ξ noise Law j)
    {β : ℝ → ℝ} {w : InterlacingWallIndices (Fin m) (Fin r)}
    {d : Time → Row m → Row m → ℝ}
    (T : Section4StrongBesqTypedStep P ℱ
      (fun t ω => halfArrayRowEquiv hl (S.path t ω))
      (fun ω => halfArrayRowEquiv hu (ξ (j+1) ω))
      (fun t ω => halfArrayRowEquiv hu (noise (j+1) ω t)) β w d)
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
def Section4StrongBesqEqualCertificate (ν : ℝ) (parameter : ℕ → ℝ) (m : ℕ)
    (S : Section4CausalRowState P ℱ ξ noise Law (2*m))
    (T : Section4CausalRowState P ℱ ξ noise Law (2*m+1)) : Prop :=
  IsReflectedAbove P
    (fun t ω => halfArrayRowEquiv (halfArrayRow_width_even m) (S.path t ω))
    (fun t ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (T.path t ω))
    (fun t ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (noise (2*m+1) ω t))
    (fun t ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (T.lowerPush t ω))
    (fun t ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (T.upperPush t ω))
    (fun z => 2*z) (wideBesqDualDrift ν (parameter (m+1)))
    (InterlacingWallIndices.equal (m+1)).lower (InterlacingWallIndices.equal (m+1)).upper

/-- The unequal-row reflected certificate, in the concrete row coordinates. -/
def Section4StrongBesqUnequalCertificate (ν : ℝ) (parameter : ℕ → ℝ) (m : ℕ)
    (S : Section4CausalRowState P ℱ ξ noise Law (2*m+1))
    (T : Section4CausalRowState P ℱ ξ noise Law (2*m+1+1)) : Prop :=
  IsReflectedAbove P
    (fun t ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (S.path t ω))
    (fun t ω => halfArrayRowEquiv (halfArrayRow_width_even (m+1)) (T.path t ω))
    (fun t ω => halfArrayRowEquiv (halfArrayRow_width_even (m+1)) (noise (2*m+1+1) ω t))
    (fun t ω => halfArrayRowEquiv (halfArrayRow_width_even (m+1)) (T.lowerPush t ω))
    (fun t ω => halfArrayRowEquiv (halfArrayRow_width_even (m+1)) (T.upperPush t ω))
    (fun z => 2*z)
    (wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν (parameter (m+1))))
    (InterlacingWallIndices.unequal (m+1)).lower (InterlacingWallIndices.unequal (m+1)).upper

/-- The actual parity-dependent reflected equation retained at a native
adjacent stage. The implication presentation exposes parity elimination
without dependent elimination through multiplication of row indices. -/
def Section4StrongBesqLocal (ν : ℝ) (parameter : ℕ → ℝ) (j : ℕ)
    (S : Section4CausalRowState P ℱ ξ noise Law j)
    (T : Section4CausalRowState P ℱ ξ noise Law (j+1)) : Prop :=
  (∀ m (h : j=2*m), Section4StrongBesqEqualCertificate ν parameter m
    (h ▸ S) ((congrArg (fun k => k+1) h) ▸ T)) ∧
  (∀ m (h : j=2*m+1), Section4StrongBesqUnequalCertificate ν parameter m
    (h ▸ S) ((congrArg (fun k => k+1) h) ▸ T))

theorem Section4StrongBesqLocal.equal {ν : ℝ} {parameter : ℕ → ℝ} (m : ℕ)
    (S : Section4CausalRowState P ℱ ξ noise Law (2*m))
    (T : Section4CausalRowState P ℱ ξ noise Law (2*m+1))
    (h : Section4StrongBesqEqualCertificate ν parameter m S T) :
    Section4StrongBesqLocal ν parameter (2*m) S T := by
  constructor
  · intro m' hm
    have he : m'=m := by omega
    subst m'
    simpa only [eq_rec_constant] using h
  · intro m' hm
    omega

theorem Section4StrongBesqLocal.unequal {ν : ℝ} {parameter : ℕ → ℝ} (m : ℕ)
    (S : Section4CausalRowState P ℱ ξ noise Law (2*m+1))
    (T : Section4CausalRowState P ℱ ξ noise Law (2*m+1+1))
    (h : Section4StrongBesqUnequalCertificate ν parameter m S T) :
    Section4StrongBesqLocal ν parameter (2*m+1) S T := by
  constructor
  · intro m' hm
    omega
  · intro m' hm
    have he : m'=m := by omega
    subst m'
    simpa only [eq_rec_constant] using h

theorem Section4StrongBesqLocal.equal_reflected {ν : ℝ} {parameter : ℕ → ℝ} {m : ℕ}
    {S : Section4CausalRowState P ℱ ξ noise Law (2*m)}
    {T : Section4CausalRowState P ℱ ξ noise Law (2*m+1)}
    (h : Section4StrongBesqLocal ν parameter (2*m) S T) :
    Section4StrongBesqEqualCertificate ν parameter m S T := h.1 m rfl

theorem Section4StrongBesqLocal.unequal_reflected {ν : ℝ} {parameter : ℕ → ℝ} {m : ℕ}
    {S : Section4CausalRowState P ℱ ξ noise Law (2*m+1)}
    {T : Section4CausalRowState P ℱ ξ noise Law (2*m+1+1)}
    (h : Section4StrongBesqLocal ν parameter (2*m+1) S T) :
    Section4StrongBesqUnequalCertificate ν parameter m S T := h.2 m rfl

end LocalCertificates

/-- Finish the native equal-width recursive step from its typed output. -/
theorem Section4StrongBesqTypedStep.equal_causal_state
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration Time mΩ}
    {ξ : ∀ j, Ω → HalfArrayRow j}
    {noise : ∀ j, Ω → Time → HalfArrayRow j}
    {ν : ℝ} (hν : 0 ≤ ν) {parameter : ℕ → ℝ} {D : DiffusionFamily} {m : ℕ}
    (hθ : 0 ≤ parameter (m+1))
    (S : Section4CausalRowState P ℱ ξ noise
      (fun j X => Section4StrongBesqRowLaw ν parameter D j P X) (2*m))
    (T : Section4StrongBesqTypedStep P ℱ
      (fun t ω => halfArrayRowEquiv (halfArrayRow_width_even m) (S.path t ω))
      (fun ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (ξ (2*m+1) ω))
      (fun t ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (noise (2*m+1) ω t))
      (wideBesqDualDrift ν (parameter (m+1))) (InterlacingWallIndices.equal (m+1))
      (dualConditionedDensity D (wideBesqKilledDualDensity hν hθ)
        (gibbsRatePrefix parameter (m+1)) (parameter (m+1)))) :
    ∃ U : Section4CausalRowState P ℱ ξ noise
        (fun j X => Section4StrongBesqRowLaw ν parameter D j P X) (2*m+1),
      Section4StrongBesqLocal ν parameter (2*m) S U := by
  obtain ⟨Q,hQ,hD⟩ := T.law
  have hLaw : Section4StrongBesqRowLaw ν parameter D (2*m+1) P
      (fun t ω => (halfArrayRowEquiv (halfArrayRow_width_odd m)).symm (T.path t ω)) := by
    apply Section4StrongBesqRowLaw.of_odd hν hθ Q
    · simpa only [MeasurableEquiv.apply_symm_apply] using hQ
    · exact hD
  let U := T.to_causalRowState (halfArrayRow_width_even m) (halfArrayRow_width_odd m) S hLaw
  refine ⟨U,Section4StrongBesqLocal.equal m S U ?_⟩
  convert T.reflected using 1; rfl

/-- Finish the native unequal-width recursive step from its typed output. -/
theorem Section4StrongBesqTypedStep.unequal_causal_state
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration Time mΩ}
    {ξ : ∀ j, Ω → HalfArrayRow j}
    {noise : ∀ j, Ω → Time → HalfArrayRow j}
    {ν : ℝ} {parameter : ℕ → ℝ} {D : DiffusionFamily} {m : ℕ}
    (S : Section4CausalRowState P ℱ ξ noise
      (fun j X => Section4StrongBesqRowLaw ν parameter D j P X) (2*m+1))
    (T : Section4StrongBesqTypedStep P ℱ
      (fun t ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (S.path t ω))
      (fun ω => halfArrayRowEquiv (halfArrayRow_width_even (m+1)) (ξ (2*m+1+1) ω))
      (fun t ω => halfArrayRowEquiv (halfArrayRow_width_even (m+1)) (noise (2*m+1+1) ω t))
      (wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν (parameter (m+1))))
      (InterlacingWallIndices.unequal (m+1))
      (generalConditionedDensity D.eigenfunction D.p (gibbsRatePrefix parameter (m+2)))) :
    ∃ U : Section4CausalRowState P ℱ ξ noise
        (fun j X => Section4StrongBesqRowLaw ν parameter D j P X) (2*m+1+1),
      Section4StrongBesqLocal ν parameter (2*m+1) S U := by
  obtain ⟨Q,hQ,hD⟩ := T.law
  have hLaw : Section4StrongBesqRowLaw ν parameter D (2*m+1+1) P
      (fun t ω => (halfArrayRowEquiv (halfArrayRow_width_even (m+1))).symm (T.path t ω)) := by
    apply Section4StrongBesqRowLaw.of_even (m := m+1) Q
    · simpa only [MeasurableEquiv.apply_symm_apply] using hQ
    · exact hD
  let U := T.to_causalRowState (halfArrayRow_width_odd m) (halfArrayRow_width_even (m+1)) S hLaw
  refine ⟨U,Section4StrongBesqLocal.unequal m S U ?_⟩
  convert T.reflected using 1; rfl

end MatrixBMDrift
