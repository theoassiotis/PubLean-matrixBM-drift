module

public import MatrixBMDrift.Section5DegenerateArrayBottom

/-! The supplied-dynamics row laws and evolved Gibbs measure of
Proposition 5.6, on the literal finite HalfArray carrier. This theorem
receives the globally supplied reflected equation; strong construction
and a local-to-global continuation theorem are separate obligations. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic InterlacingDiffusions.Multilevel
namespace MatrixBMDrift

/-- Both complete native row families have the paper's literal harmonic
determinant semigroups and transition densities. -/
theorem degenerateArray_physical_supplied_row_laws
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X W Kplus Kminus : Time → Ω → HalfArray n)
    (hRef : IsReflectedHalfArray P X W Kplus Kminus a (degenerateArrayDrift a b))
    (M : Measure (Row n)) [IsProbabilityMeasure M]
    (hLaw : P.map (X 0) = degenerateArrayGibbsLaw R hE hn M) :
    (∀ m, m < n →
      HasMarkovLaw P (section4Row X (2*m) (halfArrayRow_width_even m))
        (degenerateArrayPrimalSemigroup R hE m) ∧
      HasInteriorDensity (degenerateArrayPrimalSemigroup R hE m) (degenerateArrayPrimalDensity R m)) ∧
    ∀ m, m+1 < n →
      HasMarkovLaw P (section4Row X (2*m+1) (halfArrayRow_width_odd m))
        (degenerateArrayDualSemigroup R hE m) ∧
      HasInteriorDensity (degenerateArrayDualSemigroup R hE m) (degenerateArrayDualDensity R m) := by
  have hSup := hRef
  obtain ⟨_,hW,hX₀,_,_,_,hAdapt,_⟩ := hSup
  have hX (t : Time) : Measurable (X t) := (hAdapt t).1.mono
    (sup_le (naturalPast_le W hW t) hX₀.comap_le) le_rfl
  have hBottom := degenerateArray_supplied_bottom_row_law hn R hE hYW hRef
  have hEqual := degenerateArray_supplied_even_pair_law hn R hE hYW hYWD P X W Kplus Kminus hRef M hLaw
  have hUnequal := degenerateArray_supplied_odd_pair_law hn R hE hYW hYWD P X W Kplus Kminus hRef M hLaw
  constructor
  · intro m hm
    exact ⟨degenerateArray_supplied_even_row_law R hE P X hX hBottom hEqual hUnequal m hm,
      degenerateArrayPrimalSemigroup_hasInteriorDensity R hE m⟩
  · intro m hm
    exact ⟨(degenerateArray_supplied_adjacent_laws R hE P X hX hBottom hEqual hUnequal m hm).1,
      degenerateArrayDualSemigroup_hasInteriorDensity R hE m⟩

/-- With N=n+1, the original top row has the actual primal semigroup and
the entire original array has the complete Gibbs law at its evolved top
marginal. All pair/autonomy/causal/scalar inputs are constructed from the
supplied equation and its original independent drivers. -/
theorem degenerateArray_physical_supplied_gibbs_law
    {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X W Kplus Kminus : Time → Ω → HalfArray (n+1))
    (hRef : IsReflectedHalfArray P X W Kplus Kminus a (degenerateArrayDrift a b))
    (M : Measure (Row (n+1))) [IsProbabilityMeasure M]
    (hLaw : P.map (X 0) = degenerateArrayGibbsLaw R hE (by omega) M) :
    HasMarkovLaw P (fun t ω => topRow (by omega) (X t ω))
      (degenerateArrayPrimalSemigroup R hE n) ∧
    HasInteriorDensity (degenerateArrayPrimalSemigroup R hE n) (degenerateArrayPrimalDensity R n) ∧
    ∀ t, P.map (X t) = degenerateArrayGibbsLaw R hE (by omega)
      (M.bind ((degenerateArrayPrimalSemigroup R hE n).kernel t)) := by
  let hn : 0 < n+1 := by omega
  have hSup := hRef
  obtain ⟨_,hW,hX₀,_,hInd,hFresh,hAdapt,_⟩ := hSup
  have hX (t : Time) : Measurable (X t) := (hAdapt t).1.mono
    (sup_le (naturalPast_le W hW t) hX₀.comap_le) le_rfl
  have hBottom := degenerateArray_supplied_bottom_row_law hn R hE hYW hRef
  have hEqual := degenerateArray_supplied_even_pair_law hn R hE hYW hYWD P X W Kplus Kminus hRef M hLaw
  have hUnequal := degenerateArray_supplied_odd_pair_law hn R hE hYW hYWD P X W Kplus Kminus hRef M hLaw
  have hMkv := degenerateArray_supplied_even_row_law R hE P X hX hBottom hEqual hUnequal n (by omega)
  have hRow : section4Row X (2*n) (halfArrayRow_width_even n) =
      fun t ω => topRow hn (X t ω) := by
    funext t ω i
    rw [section4Row_eq_arrayAt X (by omega)]
    have hlevel : 2*n = 2*(n+1)-2 := by omega
    rw [hlevel]
    have hk : 2*(n+1)-2 < 2*(n+1)-1 := by omega
    have hi : i.val < rowWidth (⟨2*(n+1)-2,hk⟩ : Level (n+1)) := by
      change i.val < rowWidth (topLevel hn)
      rw [rowWidth_top]
      exact i.isLt
    simp only [arrayAt,dite_eq_left hk,dite_eq_left hi,topRow,topLevel]
    rfl
  have hTop : HasMarkovLaw P (fun t ω => topRow hn (X t ω))
      (degenerateArrayPrimalSemigroup R hE n) := hRow ▸ hMkv
  have hTop0 := degenerateArray_initial_top_law hn R hE P X hX M hLaw
  refine ⟨hTop,degenerateArrayPrimalSemigroup_hasInteriorDensity R hE n,fun t => ?_⟩
  have hTopT : P.map (fun ω => topRow hn (X t ω)) =
      M.bind ((degenerateArrayPrimalSemigroup R hE n).kernel t) := by
    rw [← hTop0]
    exact hTop.map_eq_bind_initial t
  rw [← hTopT]
  apply degenerateArray_map_eq_gibbs_of_posterior hn R hE P X hX t
  exact degenerateArray_supplied_history_posterior hn R hE P X W hX hW hInd hFresh M hLaw
    (degenerateArray_rowCausalMaps hn R hYW hYWD hRef) hBottom hEqual hUnequal t

end MatrixBMDrift
