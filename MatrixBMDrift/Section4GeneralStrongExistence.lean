module

public import MatrixBMDrift.Section4GeneralStrongStates
public import MatrixBMDrift.Section4GeneralStrongParity
public import MatrixBMDrift.Section4GeneralStrongBottomState
public import MatrixBMDrift.Section4GeneralStrongAssembly

/-! The actual alternating original-space BESQ recursion. Each upper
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
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (hYW : ∀ i : Fin n,
      let b := wideDrift D.a D.b (D.eigenfunction (parameter i.val))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z))
    (dualP : ℝ → Time → ℝ → ℝ → ℝ)
    (hDual : ∀ i : Fin n, IsKilledDualDensity D.a
      (wideDrift D.a D.b (D.eigenfunction (parameter i.val))) (dualP (parameter i.val)))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → HalfArray n) (W : Time → Ω → HalfArray n)
    (hZ : Measurable Z) (hW : ∀ t, Measurable (W t))
    (hB : ∀ j : Particle n, IsBrownianReal (fun t ω => W t ω j.1 j.2) P)
    (hInd : iIndepFun (fun j : Particle n => fun ω t => W t ω j.1 j.2) P)
    (hFresh : IndepFun Z (fun ω t => W t ω) P)
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : P.map Z = gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n) M)

local notation "F₀" => halfArrayDriverFiltration W Z hW hZ
local notation "ξ" => (fun j ω => halfArrayRow (Z ω) j)
local notation "noise" => halfArrayDriverPath W
local notation "Law" => (fun j X => Section4GeneralStrongRowLaw dualP parameter D j P X)

include hn D hI hcoef hzero hentrance parameter hrate hr0 hrD hYW dualP hDual
  P Z W hZ hW hB hInd hFresh M hM hLaw in
/-- Every completed native row below the finite top admits its actual
next original-space row, with law, raw adapted pushes and causal factor. -/
theorem section4GeneralStrong_native_step (j : ℕ) (hj : j < 2*n-2)
    (S : Section4CausalRowState P F₀ ξ noise Law j) :
    ∃ U : Section4CausalRowState P F₀ ξ noise Law (j+1),
      Section4GeneralStrongLocal D parameter j S U := by
  by_cases he : j % 2 = 0
  · obtain ⟨m,rfl⟩ : ∃ m, j=2*m := ⟨j/2,by omega⟩
    have hm : m+1<n := by omega
    obtain ⟨L,hMarkov,hDensity⟩ :=
      (section4GeneralStrongRowLaw_even_iff dualP parameter D m P S.path).mp S.law
    have hGeom : ∀ᵐ ω ∂P,
        Continuous (fun t => halfArrayRowEquiv (halfArrayRow_width_even m) (S.path t ω)) ∧
        ∀ t, halfArrayRowEquiv (halfArrayRow_width_even m) (S.path t ω) ∈ positiveChamber (m+1) := by
      filter_upwards [S.continuous_positive] with ω hω
      exact ⟨(continuous_halfArrayRowEquiv _).comp hω.1,
        fun t => (halfArrayRowEquiv_positiveChamber _ _).mpr (hω.2 t)⟩
    obtain ⟨T⟩ := section4GeneralStrong_construct_equal hn D hI hcoef hzero hentrance
      parameter hrate hr0 hrD hYW dualP hDual P Z W hZ hW hB hInd hFresh M hM hLaw
      m hm S.path S.adapted S.initial hGeom L hMarkov hDensity S.factor
    exact T.equal_causal_state S
  · obtain ⟨m,rfl⟩ : ∃ m, j=2*m+1 := ⟨j/2,by omega⟩
    have hm : m+1<n := by omega
    obtain ⟨L,hMarkov,hDensity⟩ :=
      (section4GeneralStrongRowLaw_odd_iff dualP parameter D m P S.path).mp S.law
    have hGeom : ∀ᵐ ω ∂P,
        Continuous (fun t => halfArrayRowEquiv (halfArrayRow_width_odd m) (S.path t ω)) ∧
        ∀ t, halfArrayRowEquiv (halfArrayRow_width_odd m) (S.path t ω) ∈ positiveChamber (m+1) := by
      filter_upwards [S.continuous_positive] with ω hω
      exact ⟨(continuous_halfArrayRowEquiv _).comp hω.1,
        fun t => (halfArrayRowEquiv_positiveChamber _ _).mpr (hω.2 t)⟩
    obtain ⟨T⟩ := section4GeneralStrong_construct_unequal hn D hI hcoef hzero hentrance
      parameter hrate hr0 hrD hYW dualP hDual P Z W hZ hW hB hInd hFresh M hM hLaw
      m hm S.path S.adapted S.initial hGeom L hMarkov hDensity S.factor
    exact T.unequal_causal_state S

include hn D hI hcoef hzero hentrance parameter hrate hr0 hrD hYW dualP hDual
  P Z W hZ hW hB hInd hFresh M hM hLaw in
/-- The actual finite alternating chain, retaining any exact bottom
certificate supplied by the scalar bottom construction. -/
theorem exists_section4GeneralStrong_native_chain
    (Bottom : Section4CausalRowState P F₀ ξ noise Law 0 → Prop)
    (hBottom : ∃ S : Section4CausalRowState P F₀ ξ noise Law 0, Bottom S) :
    ∃ rows : ∀ j : Fin ((2*n-2)+1), Section4CausalRowState P F₀ ξ noise Law j.val,
      Bottom (rows ⟨0,by omega⟩) ∧
      ∀ j : Fin (2*n-2), Section4GeneralStrongLocal D parameter j.val
        (rows j.castSucc) (rows j.succ) := by
  exact exists_section4CausalRowChain P F₀ ξ noise Law Bottom
    (fun j S U => Section4GeneralStrongLocal D parameter j S U) (2*n-2) hBottom
    (section4GeneralStrong_native_step hn D hI hcoef hzero hentrance
      parameter hrate hr0 hrD hYW dualP hDual P Z W hZ hW hB hInd hFresh M hM hLaw)

include hn D hI hcoef hzero hentrance parameter hrate hr0 hrD hYW dualP hDual
  P Z W hZ hW hB hInd hFresh M hM hLaw in
/-- A complete reflected alternating BESQ array on the supplied original
probability space and Brownian basis, with its literal initial array. -/
theorem exists_section4GeneralStrong_original_array :
    ∃ X LP UP : Time → Ω → HalfArray n,
      X 0=Z ∧ IsReflectedHalfArray P X W LP UP D.a
        (levelDrift D.a D.b D.eigenfunction
          (gibbsRatePrefix parameter n)) := by
  have hBase := section4GeneralStrong_construct_bottom hn D hI hcoef hzero hentrance
    parameter hrate hr0 hrD hYW dualP P Z W hZ hW hB hInd hFresh M hM hLaw
  obtain ⟨rows,hBottom,hLocal⟩ := exists_section4GeneralStrong_native_chain hn D hI hcoef
    hzero hentrance parameter hrate hr0 hrD hYW dualP hDual P Z W hZ hW hB hInd hFresh
    M hM hLaw (Section4GeneralStrongBottomCondition D (parameter 0)) hBase
  refine ⟨section4AssembleRows (section4CausalNativePath rows),
    section4AssembleRows (section4CausalNativeLowerPush rows),
    section4AssembleRows (section4CausalNativeUpperPush rows),?_⟩
  apply section4GeneralStrongCausalAssembly hn P Z W hZ hW hB hInd hFresh D parameter Law rows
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
