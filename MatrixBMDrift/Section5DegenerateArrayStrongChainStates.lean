module

public import MatrixBMDrift.Section5DegenerateArrayStrongStates
public import MatrixBMDrift.Section4StrongBesqDensitySchedule

/-! The native causal recursion retains the exact unperturbed semigroup
and the genuine adjacent reflected equation. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Multilevel InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw
namespace MatrixBMDrift

/-- Exact parity-dependent native Markov law. -/
def DegenerateStrongRowLaw {Ω : Type*} [MeasurableSpace Ω]
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b) (j : ℕ)
    (P : Measure Ω) (X : Time → Ω → HalfArrayRow j) : Prop :=
  HasMarkovLaw P (fun t ω => section4StrongBesqRowEquiv j (X t ω))
    (if j % 2 = 0 then degenerateArrayPrimalSemigroup R hE (j/2)
      else degenerateArrayDualSemigroup R hE (j/2))

private theorem degenerateStrongRowLaw_width_iff
    {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    (j m : ℕ) (hdiv : j/2 = m) (hw : (j+2)/2 = m+1)
    (P : Measure Ω) (X : Time → Ω → HalfArrayRow j) :
    DegenerateStrongRowLaw R hE j P X ↔
      HasMarkovLaw P (fun t ω => halfArrayRowEquiv hw (X t ω))
        (if j % 2 = 0 then degenerateArrayPrimalSemigroup R hE m
          else degenerateArrayDualSemigroup R hE m) := by
  subst m
  rfl

theorem degenerateStrongRowLaw_even_iff
    {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    (m : ℕ) (P : Measure Ω) (X : Time → Ω → HalfArrayRow (2*m)) :
    DegenerateStrongRowLaw R hE (2*m) P X ↔
      HasMarkovLaw P (fun t ω => halfArrayRowEquiv (halfArrayRow_width_even m) (X t ω))
        (degenerateArrayPrimalSemigroup R hE m) := by
  rw [degenerateStrongRowLaw_width_iff R hE (2*m) m (by omega) (halfArrayRow_width_even m)]
  simp only [show (2*m)%2=0 by omega,ite_true]

theorem degenerateStrongRowLaw_odd_iff
    {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    (m : ℕ) (P : Measure Ω) (X : Time → Ω → HalfArrayRow (2*m+1)) :
    DegenerateStrongRowLaw R hE (2*m+1) P X ↔
      HasMarkovLaw P (fun t ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (X t ω))
        (degenerateArrayDualSemigroup R hE m) := by
  rw [degenerateStrongRowLaw_width_iff R hE (2*m+1) m (by omega) (halfArrayRow_width_odd m)]
  simp only [show (2*m+1)%2≠0 by omega,ite_false]

section LocalCertificates
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration Time mΩ}
    {ξ : ∀ j, Ω → HalfArrayRow j}
    {noise : ∀ j, Ω → Time → HalfArrayRow j}
    {Law : ∀ j, (Time → Ω → HalfArrayRow j) → Prop}

/-- The equal-row reflected certificate, in the concrete row coordinates. -/
def DegenerateStrongEqualCertificate (a b : ℝ → ℝ) (m : ℕ)
    (S : Section4CausalRowState P ℱ ξ noise Law (2*m))
    (T : Section4CausalRowState P ℱ ξ noise Law (2*m+1)) : Prop :=
  IsReflectedAbove P
    (fun t ω => halfArrayRowEquiv (halfArrayRow_width_even m) (S.path t ω))
    (fun t ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (T.path t ω))
    (fun t ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (noise (2*m+1) ω t))
    (fun t ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (T.lowerPush t ω))
    (fun t ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (T.upperPush t ω))
    a (fun z => deriv a z-b z)
    (InterlacingWallIndices.equal (m+1)).lower (InterlacingWallIndices.equal (m+1)).upper

/-- The unequal-row reflected certificate, in the concrete row coordinates. -/
def DegenerateStrongUnequalCertificate (a b : ℝ → ℝ) (m : ℕ)
    (S : Section4CausalRowState P ℱ ξ noise Law (2*m+1))
    (T : Section4CausalRowState P ℱ ξ noise Law (2*m+1+1)) : Prop :=
  IsReflectedAbove P
    (fun t ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (S.path t ω))
    (fun t ω => halfArrayRowEquiv (halfArrayRow_width_even (m+1)) (T.path t ω))
    (fun t ω => halfArrayRowEquiv (halfArrayRow_width_even (m+1)) (noise (2*m+1+1) ω t))
    (fun t ω => halfArrayRowEquiv (halfArrayRow_width_even (m+1)) (T.lowerPush t ω))
    (fun t ω => halfArrayRowEquiv (halfArrayRow_width_even (m+1)) (T.upperPush t ω))
    a b
    (InterlacingWallIndices.unequal (m+1)).lower (InterlacingWallIndices.unequal (m+1)).upper

/-- The actual parity-dependent reflected equation retained at a native
adjacent stage. The implication presentation exposes parity elimination
without dependent elimination through multiplication of row indices. -/
def DegenerateStrongLocal (a b : ℝ → ℝ) (j : ℕ)
    (S : Section4CausalRowState P ℱ ξ noise Law j)
    (T : Section4CausalRowState P ℱ ξ noise Law (j+1)) : Prop :=
  (∀ m (h : j=2*m), DegenerateStrongEqualCertificate a b m
    (h ▸ S) ((congrArg (fun k => k+1) h) ▸ T)) ∧
  (∀ m (h : j=2*m+1), DegenerateStrongUnequalCertificate a b m
    (h ▸ S) ((congrArg (fun k => k+1) h) ▸ T))

theorem DegenerateStrongLocal.equal {a b : ℝ → ℝ} (m : ℕ)
    (S : Section4CausalRowState P ℱ ξ noise Law (2*m))
    (T : Section4CausalRowState P ℱ ξ noise Law (2*m+1))
    (h : DegenerateStrongEqualCertificate a b m S T) :
    DegenerateStrongLocal a b (2*m) S T := by
  constructor
  · intro m' hm
    have he : m'=m := by omega
    subst m'
    simpa only [eq_rec_constant] using h
  · intro m' hm
    omega

theorem DegenerateStrongLocal.unequal {a b : ℝ → ℝ} (m : ℕ)
    (S : Section4CausalRowState P ℱ ξ noise Law (2*m+1))
    (T : Section4CausalRowState P ℱ ξ noise Law (2*m+1+1))
    (h : DegenerateStrongUnequalCertificate a b m S T) :
    DegenerateStrongLocal a b (2*m+1) S T := by
  constructor
  · intro m' hm
    omega
  · intro m' hm
    have he : m'=m := by omega
    subst m'
    simpa only [eq_rec_constant] using h

theorem DegenerateStrongLocal.equal_reflected {a b : ℝ → ℝ} {m : ℕ}
    {S : Section4CausalRowState P ℱ ξ noise Law (2*m)}
    {T : Section4CausalRowState P ℱ ξ noise Law (2*m+1)}
    (h : DegenerateStrongLocal a b (2*m) S T) :
    DegenerateStrongEqualCertificate a b m S T := h.1 m rfl

theorem DegenerateStrongLocal.unequal_reflected {a b : ℝ → ℝ} {m : ℕ}
    {S : Section4CausalRowState P ℱ ξ noise Law (2*m+1)}
    {T : Section4CausalRowState P ℱ ξ noise Law (2*m+1+1)}
    (h : DegenerateStrongLocal a b (2*m+1) S T) :
    DegenerateStrongUnequalCertificate a b m S T := h.2 m rfl

end LocalCertificates

/-- Preserve the actual equal reflected equation and its exact dual law
through the change to native causal row coordinates. -/
theorem Section4GeneralStrongTypedStep.degenerate_equal_causal_state
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration Time mΩ}
    {ξ : ∀ j, Ω → HalfArrayRow j}
    {noise : ∀ j, Ω → Time → HalfArrayRow j}
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b) {m : ℕ}
    (S : Section4CausalRowState P ℱ ξ noise (fun j X => DegenerateStrongRowLaw R hE j P X) (2*m))
    (T : Section4GeneralStrongTypedStep P ℱ
      (fun t ω => halfArrayRowEquiv (halfArrayRow_width_even m) (S.path t ω))
      (fun ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (ξ (2*m+1) ω))
      (fun t ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (noise (2*m+1) ω t))
      a (fun z => deriv a z-b z) (InterlacingWallIndices.equal (m+1))
      (degenerateArrayDualDensity R m))
    (hNative : HasMarkovLaw P T.path (degenerateArrayDualSemigroup R hE m)) :
    ∃ U : Section4CausalRowState P ℱ ξ noise
        (fun j X => DegenerateStrongRowLaw R hE j P X) (2*m+1),
      DegenerateStrongLocal a b (2*m) S U := by
  have hLaw : DegenerateStrongRowLaw R hE (2*m+1) P
      (fun t ω => (halfArrayRowEquiv (halfArrayRow_width_odd m)).symm (T.path t ω)) := by
    apply (degenerateStrongRowLaw_odd_iff R hE m P _).mpr
    simpa only [MeasurableEquiv.apply_symm_apply] using hNative
  let U := T.to_causalRowState (halfArrayRow_width_even m) (halfArrayRow_width_odd m) S hLaw
  refine ⟨U,DegenerateStrongLocal.equal m S U ?_⟩
  convert T.reflected using 1; rfl

/-- Preserve the actual unequal reflected equation and its exact primal law. -/
theorem Section4GeneralStrongTypedStep.degenerate_unequal_causal_state
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration Time mΩ}
    {ξ : ∀ j, Ω → HalfArrayRow j}
    {noise : ∀ j, Ω → Time → HalfArrayRow j}
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b) {m : ℕ}
    (S : Section4CausalRowState P ℱ ξ noise (fun j X => DegenerateStrongRowLaw R hE j P X) (2*m+1))
    (T : Section4GeneralStrongTypedStep P ℱ
      (fun t ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (S.path t ω))
      (fun ω => halfArrayRowEquiv (halfArrayRow_width_even (m+1)) (ξ (2*m+1+1) ω))
      (fun t ω => halfArrayRowEquiv (halfArrayRow_width_even (m+1)) (noise (2*m+1+1) ω t))
      a b (InterlacingWallIndices.unequal (m+1)) (degenerateArrayPrimalDensity R (m+1)))
    (hNative : HasMarkovLaw P T.path (degenerateArrayPrimalSemigroup R hE (m+1))) :
    ∃ U : Section4CausalRowState P ℱ ξ noise
        (fun j X => DegenerateStrongRowLaw R hE j P X) (2*m+1+1),
      DegenerateStrongLocal a b (2*m+1) S U := by
  have hLaw : DegenerateStrongRowLaw R hE (2*m+1+1) P
      (fun t ω => (halfArrayRowEquiv (halfArrayRow_width_even (m+1))).symm (T.path t ω)) := by
    apply (degenerateStrongRowLaw_even_iff R hE (m+1) P _).mpr
    simpa only [MeasurableEquiv.apply_symm_apply] using hNative
  let U := T.to_causalRowState (halfArrayRow_width_odd m) (halfArrayRow_width_even (m+1)) S hLaw
  refine ⟨U,DegenerateStrongLocal.unequal m S U ?_⟩
  convert T.reflected using 1; rfl

end MatrixBMDrift
