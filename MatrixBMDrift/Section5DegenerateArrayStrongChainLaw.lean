module

public import MatrixBMDrift.Section5DegenerateArrayStrongChainUniqueness
public import MatrixBMDrift.Section5DegenerateArrayMain

/-! Strong existence on the supplied basis, full same-basis uniqueness,
and the evolved Gibbs law of the constructed unperturbed array. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic InterlacingDiffusions.Multilevel
namespace MatrixBMDrift

/-- The strong solution and both original wall pushes are unique on the
supplied probability space, initial array and Brownian basis. -/
theorem exists_degenerateStrong_unique_original_array
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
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
    (hLaw : P.map Z = degenerateArrayGibbsLaw R hE hn M) :
    ∃ X LP UP : Time → Ω → HalfArray n,
      X 0 = Z ∧ IsReflectedHalfArray P X W LP UP a (degenerateArrayDrift a b) ∧
      ∀ Y L U : Time → Ω → HalfArray n,
        Y 0 =ᵐ[P] Z → IsReflectedHalfArray P Y W L U a (degenerateArrayDrift a b) →
        ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω ∧ LP t ω = L t ω ∧ UP t ω = U t ω := by
  obtain ⟨X,LP,UP,hX0,hRef⟩ := exists_degenerateStrong_original_array hn R hE hYW hYWD
    P Z W hZ hW hB hInd hFresh M hM hLaw
  refine ⟨X,LP,UP,hX0,hRef,?_⟩
  intro Y L U hY0 hYRef
  apply degenerateStrong_array_pathwise_unique_with_regulators hn R hYW hYWD hRef hYRef
  rw [hX0]
  exact hY0.symm

/-- The newly constructed solution has the literal top determinant
semigroup and complete Gibbs law (44),(45) at every time. -/
theorem exists_degenerateStrong_original_array_with_gibbs_law
    {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → HalfArray (n+1)) (W : Time → Ω → HalfArray (n+1))
    (hZ : Measurable Z) (hW : ∀ t, Measurable (W t))
    (hB : ∀ j : Particle (n+1), IsBrownianReal (fun t ω => W t ω j.1 j.2) P)
    (hInd : iIndepFun (fun j : Particle (n+1) => fun ω t => W t ω j.1 j.2) P)
    (hFresh : IndepFun Z (fun ω t => W t ω) P)
    (M : Measure (Row (n+1))) [IsProbabilityMeasure M]
    (hM : M (positiveChamber (n+1))ᶜ = 0)
    (hLaw : P.map Z = degenerateArrayGibbsLaw R hE (by omega) M) :
    ∃ X LP UP : Time → Ω → HalfArray (n+1),
      X 0 = Z ∧ IsReflectedHalfArray P X W LP UP a (degenerateArrayDrift a b) ∧
      HasMarkovLaw P (fun t ω => topRow (by omega) (X t ω))
        (degenerateArrayPrimalSemigroup R hE n) ∧
      HasInteriorDensity (degenerateArrayPrimalSemigroup R hE n) (degenerateArrayPrimalDensity R n) ∧
      ∀ t, P.map (X t) = degenerateArrayGibbsLaw R hE (by omega)
        (M.bind ((degenerateArrayPrimalSemigroup R hE n).kernel t)) := by
  obtain ⟨X,LP,UP,hX0,hRef⟩ := exists_degenerateStrong_original_array (by omega) R hE hYW hYWD
    P Z W hZ hW hB hInd hFresh M hM hLaw
  refine ⟨X,LP,UP,hX0,hRef,?_⟩
  apply degenerateArray_physical_supplied_gibbs_law n R hE hYW hYWD P X W LP UP hRef M
  rw [hX0]
  exact hLaw

end MatrixBMDrift
