module

public import MatrixBMDrift.Section5DegenerateArrayStrongChainSteps

/-! The actual alternating original-space unperturbed recursion. Each upper
row uses its completed lower causal state and the fresh original driver
block; no already existing reflected array is an input. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Multilevel InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace MatrixBMDrift

section Construction
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → HalfArray n) (W : Time → Ω → HalfArray n)
    (hZ : Measurable Z) (hW : ∀ t, Measurable (W t))
    (hB : ∀ j : Particle n, IsBrownianReal (fun t ω => W t ω j.1 j.2) P)
    (hInd : iIndepFun (fun j : Particle n => fun ω t => W t ω j.1 j.2) P)
    (hFresh : IndepFun Z (fun ω t => W t ω) P)
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : P.map Z = degenerateArrayGibbsLaw R hE hn M)

local notation "F₀" => halfArrayDriverFiltration W Z hW hZ
local notation "ξ" => (fun j ω => halfArrayRow (Z ω) j)
local notation "noise" => halfArrayDriverPath W
local notation "Law" => (fun j X => DegenerateStrongRowLaw R hE j P X)

include hn R hE hYW hYWD
  P Z W hZ hW hB hInd hFresh M hM hLaw in
/-- Every completed native row below the finite top admits its actual
next original-space row, with law, raw adapted pushes and causal factor. -/
theorem degenerateStrong_native_step (j : ℕ) (hj : j < 2*n-2)
    (S : Section4CausalRowState P F₀ ξ noise Law j) :
    ∃ U : Section4CausalRowState P F₀ ξ noise Law (j+1),
      DegenerateStrongLocal a b j S U := by
  by_cases he : j % 2 = 0
  · obtain ⟨m,rfl⟩ : ∃ m, j=2*m := ⟨j/2,by omega⟩
    have hm : m+1<n := by omega
    have hMarkov := (degenerateStrongRowLaw_even_iff R hE m P S.path).mp S.law
    have hGeom : ∀ᵐ ω ∂P,
        Continuous (fun t => halfArrayRowEquiv (halfArrayRow_width_even m) (S.path t ω)) ∧
        ∀ t, halfArrayRowEquiv (halfArrayRow_width_even m) (S.path t ω) ∈ positiveChamber (m+1) := by
      filter_upwards [S.continuous_positive] with ω hω
      exact ⟨(continuous_halfArrayRowEquiv _).comp hω.1,
        fun t => (halfArrayRowEquiv_positiveChamber _ _).mpr (hω.2 t)⟩
    obtain ⟨T,hNative⟩ := degenerateStrong_construct_equal hn R hE hYW hYWD
      P Z W hZ hW hB hInd hFresh M hM hLaw
      m hm S.path S.adapted S.initial hGeom hMarkov S.factor
    exact T.degenerate_equal_causal_state R hE S hNative
  · obtain ⟨m,rfl⟩ : ∃ m, j=2*m+1 := ⟨j/2,by omega⟩
    have hm : m+1<n := by omega
    have hMarkov := (degenerateStrongRowLaw_odd_iff R hE m P S.path).mp S.law
    have hGeom : ∀ᵐ ω ∂P,
        Continuous (fun t => halfArrayRowEquiv (halfArrayRow_width_odd m) (S.path t ω)) ∧
        ∀ t, halfArrayRowEquiv (halfArrayRow_width_odd m) (S.path t ω) ∈ positiveChamber (m+1) := by
      filter_upwards [S.continuous_positive] with ω hω
      exact ⟨(continuous_halfArrayRowEquiv _).comp hω.1,
        fun t => (halfArrayRowEquiv_positiveChamber _ _).mpr (hω.2 t)⟩
    obtain ⟨T,hNative⟩ := degenerateStrong_construct_unequal hn R hE hYW hYWD
      P Z W hZ hW hB hInd hFresh M hM hLaw
      m hm S.path S.adapted S.initial hGeom hMarkov S.factor
    exact T.degenerate_unequal_causal_state R hE S hNative

include hn R hE hYW hYWD
  P Z W hZ hW hB hInd hFresh M hM hLaw in
/-- The actual finite alternating chain, retaining any exact bottom
certificate supplied by the scalar bottom construction. -/
theorem exists_degenerateStrong_native_chain
    (Bottom : Section4CausalRowState P F₀ ξ noise Law 0 → Prop)
    (hBottom : ∃ S : Section4CausalRowState P F₀ ξ noise Law 0, Bottom S) :
    ∃ rows : ∀ j : Fin ((2*n-2)+1), Section4CausalRowState P F₀ ξ noise Law j.val,
      Bottom (rows ⟨0,by omega⟩) ∧
      ∀ j : Fin (2*n-2), DegenerateStrongLocal a b j.val
        (rows j.castSucc) (rows j.succ) := by
  exact exists_section4CausalRowChain P F₀ ξ noise Law Bottom
    (fun j S U => DegenerateStrongLocal a b j S U) (2*n-2) hBottom
    (degenerateStrong_native_step hn R hE hYW hYWD P Z W hZ hW hB hInd hFresh M hM hLaw)

include hn R hE hYW hYWD
  P Z W hZ hW hB hInd hFresh M hM hLaw in
/-- A complete reflected alternating BESQ array on the supplied original
probability space and Brownian basis, with its literal initial array. -/
theorem exists_degenerateStrong_original_array :
    ∃ X LP UP : Time → Ω → HalfArray n,
      X 0=Z ∧ IsReflectedHalfArray P X W LP UP a (degenerateArrayDrift a b) := by
  have hInitial : ∀ᵐ ω ∂P, InHalfArray (Z ω) := by
    apply (ae_map_iff hZ.aemeasurable (measurableSet_InHalfArray n)).mp
    rw [hLaw]
    exact degenerateArrayGibbsLaw_support R hE hn M hM
  have hξPos : ∀ᵐ ω ∂P, halfArrayRow (Z ω) 0 ∈ positiveChamber 1 :=
    hInitial.mono fun ω hω => section4Row_positiveChamber (fun _ => Z)
      (by omega) (halfArrayRow_width_even 0) 0 ω hω
  have hBase := exists_degenerateStrongBottomState hn R hE P Z W hZ hW hB hInd hFresh
    hξPos Law (fun X h => (degenerateStrongRowLaw_even_iff R hE 0 P X).mpr h)
  obtain ⟨rows,hBottom,hLocal⟩ := exists_degenerateStrong_native_chain hn R hE hYW hYWD
    P Z W hZ hW hB hInd hFresh M hM hLaw (DegenerateStrongBottomCondition a b) hBase
  refine ⟨section4AssembleRows (section4CausalNativePath rows),
    section4AssembleRows (section4CausalNativeLowerPush rows),
    section4AssembleRows (section4CausalNativeUpperPush rows),?_⟩
  apply degenerateArrayStrongCausalAssembly hn P Z W hZ hW hB hInd hFresh a b Law rows
  · intro m hm
    exact (hLocal ⟨2*m,by omega⟩).equal_reflected
  · intro m hm
    exact (hLocal ⟨2*m+1,by omega⟩).unequal_reflected
  · apply ae_of_all
    intro ω t i
    dsimp only [section4CausalRowLowerPush,section4CausalRowUpperPush]
    rw [hBottom.1,hBottom.2.1]
    exact ⟨rfl,rfl⟩
  · exact hBottom.2.2

end Construction
end MatrixBMDrift
