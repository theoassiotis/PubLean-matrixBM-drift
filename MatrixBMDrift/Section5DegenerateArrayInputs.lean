module

public import MatrixBMDrift.Section5DegenerateArrayCausal
public import MatrixBMDrift.Section4PathDriverGlue

/-! The normalized unperturbed Gibbs law and the original independent
drivers supply initial conditional laws, fresh drivers and lower autonomy. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic InterlacingDiffusions.Multilevel
namespace MatrixBMDrift

def degenerateArrayNativeLink {a b : ℝ → ℝ}
    (_R : ScalarDiffusionRegularOn a b (Ioi 0)) (_hE : EntranceZeroNaturalInfinity a b)
    (k : ℕ) : Kernel (HalfArrayRow (k+1)) (HalfArrayRow k) :=
  halfArrayAlternatingLink (degenerateArraySameLink a b) (degenerateArrayGrowLink a b) k

instance degenerateArrayNativeLink_markov {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b) (k : ℕ) :
    IsMarkovKernel (degenerateArrayNativeLink R hE k) := by
  letI : ∀ m, IsMarkovKernel (degenerateArraySameLink a b m) := degenerateArraySameLink_markov R hE
  letI : ∀ m, IsMarkovKernel (degenerateArrayGrowLink a b m) := degenerateArrayGrowLink_markov R hE
  unfold degenerateArrayNativeLink
  infer_instance

/-- Every original adjacent pair has the exact normalized initial link. -/
theorem degenerateArray_initial_adjacent_hasCondDistrib
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Time → Ω → HalfArray n) (hX₀ : Measurable (X 0))
    (M : Measure (Row n)) [IsProbabilityMeasure M]
    (hLaw : μ.map (X 0) = degenerateArrayGibbsLaw R hE hn M)
    (k : ℕ) (hk : k < 2*n-2) :
    HasCondDistrib (halfArrayRowProcess X k 0) (halfArrayRowProcess X (k+1) 0)
      (degenerateArrayNativeLink R hE k) μ := by

  let ν := M.map (halfArrayTopRowEquiv hn).symm
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff
      (halfArrayTopRowEquiv hn).symm.measurable.aemeasurable).mpr inferInstance
  let Z (j : ℕ) (_ : Time) := halfArrayRowProcess X j 0
  have hR : ∀ j t, Measurable (Z j t) := fun j _ => (measurable_halfArrayRow j).comp hX₀
  letI : ∀ m, IsMarkovKernel (degenerateArraySameLink a b m) := degenerateArraySameLink_markov R hE
  letI : ∀ m, IsMarkovKernel (degenerateArrayGrowLink a b m) := degenerateArrayGrowLink_markov R hE
  have hInit := halfArray_initial_link_product_of_law hn μ X hX₀
    (degenerateArraySameLink a b) (degenerateArrayGrowLink a b) M hLaw
  have hAt (j : ℕ) : lowerRowsAt Z 0 j = lowerRowsAt (halfArrayRowProcess X) 0 j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change (fun ω => (Z j 0 ω, lowerRowsAt Z 0 j ω)) =
        fun ω => (halfArrayRowProcess X j 0 ω, lowerRowsAt (halfArrayRowProcess X) 0 j ω)
      rw [ih]
  have hInit' : μ.map (fun ω => (Z (2*n-2) 0 ω, lowerRowsAt Z 0 (2*n-2) ω)) =
      ν ⊗ₘ lowerRowsLink (degenerateArrayNativeLink R hE) (2*n-2) := by
    rw [hAt]
    exact hInit
  have hSub := initial_lowerRows_law μ Z hR (degenerateArrayNativeLink R hE)
    (2*n-2) ν hInit' (k+1) (by omega)
  exact initial_adjacent_hasCondDistrib μ Z hR (degenerateArrayNativeLink R hE) k hSub

/-- Reverse initialization and fresh original next-row drivers. -/
theorem degenerateArray_adjacent_inputs_of_causal_maps
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X W Kplus Kminus : Time → Ω → HalfArray n)
    (hRef : IsReflectedHalfArray P X W Kplus Kminus a (degenerateArrayDrift a b))
    (M : Measure (Row n)) [IsProbabilityMeasure M]
    (hLaw : P.map (X 0) = degenerateArrayGibbsLaw R hE hn M)
    (C : ∀ t, RowCausalMaps P (halfArrayRowProcess X) (halfArrayDriverPath W) t (2*n-2))
    (k : ℕ) (hk : k < 2*n-2) :
    HasCondDistrib (halfArrayRowProcess X (k+1) 0)
      (fun ω t => halfArrayRowProcess X k t ω)
      ((adjacentInitialReverse P (fun j => halfArrayRowProcess X j 0)
        (degenerateArrayNativeLink R hE) k).comap
          (fun p : Time → HalfArrayRow k => p 0) (measurable_pi_apply _)) P ∧
    IndepFun (halfArrayDriverPath W (k+1))
      (fun ω => (halfArrayRowProcess X (k+1) 0 ω,fun t => halfArrayRowProcess X k t ω)) P := by

  let N := 2*n-2
  let rows := halfArrayRowProcess X
  let ξ (j : ℕ) := rows j 0
  let noise := halfArrayDriverPath W
  have H := hRef
  obtain ⟨_, _, hX₀, _, _, _, _, _, _⟩ := H
  have hξ (k : ℕ) : Measurable (ξ k) :=
    (measurable_halfArrayRow k).comp hX₀
  let K := degenerateArrayNativeLink R hE
  let ν := M.map (halfArrayTopRowEquiv hn).symm
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (halfArrayTopRowEquiv hn).symm.measurable.aemeasurable).mpr inferInstance
  letI : ∀ m, IsMarkovKernel (degenerateArraySameLink a b m) := degenerateArraySameLink_markov R hE
  letI : ∀ m, IsMarkovKernel (degenerateArrayGrowLink a b m) := degenerateArrayGrowLink_markov R hE
  have hInit := halfArray_initial_link_product_of_law hn P X hX₀
    (degenerateArraySameLink a b) (degenerateArrayGrowLink a b) M hLaw
  have hConst (k : ℕ) :
      lowerRowsAt (fun i _ => ξ i) 0 k = lowerRowsAt rows 0 k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [lowerRowsAt, lowerRowsAt]
      exact congrArg (fun f ω => (ξ k ω, f ω)) ih
  obtain ⟨hNoise, hNoiseInd, hInitInd⟩ := hRef.driverPaths_contract hn
  obtain ⟨read, hRead, hEq⟩ := rowPath_factor_of_prefix_readouts P rows noise N C k hk.le
  let path (ω : Ω) (t : Time) := rows k t ω
  obtain ⟨_, hReverse, hFresh⟩ := gibbs_adjacent_initial_path_driver P ξ hξ K N ν
    (by rw [hConst]; exact hInit) noise
    (fun i => (hNoise i).aemeasurable) hNoiseInd (by rw [hConst]; exact hInitInd) k hk path read hRead
    (by rw [hConst]; exact hEq) (fun p : Time → HalfArrayRow k => p 0)
    (measurable_pi_apply _) EventuallyEq.rfl
  exact ⟨hReverse, hFresh⟩


/-- Retained upper-initial-label autonomy on the literal native rows. -/
theorem degenerateArray_adjacent_autonomy_reindexed
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X W Kplus Kminus : Time → Ω → HalfArray n)
    (hRef : IsReflectedHalfArray P X W Kplus Kminus a (degenerateArrayDrift a b))
    (M : Measure (Row n)) [IsProbabilityMeasure M]
    (hLaw : P.map (X 0) = degenerateArrayGibbsLaw R hE hn M)
    (C : ∀ t, RowCausalMaps P (halfArrayRowProcess X) (halfArrayDriverPath W) t (2*n-2))
    (k : ℕ) (hk : k < 2*n-2) {l u : ℕ}
    (e : HalfArrayRow k ≃ᵐ Row l) (g : HalfArrayRow (k+1) ≃ᵐ Row u)
    (Q : MarkovSemigroup (Row l))
    (hQ : HasMarkovLaw P (fun t ω => e (halfArrayRowProcess X k t ω)) Q) :
    HasAutonomousLowerLaw P (fun t ω => e (halfArrayRowProcess X k t ω))
      (g ∘ halfArrayRowProcess X (k+1) 0) Q ∧
    IndepFun (fun ω t => g (halfArrayDriverPath W (k+1) ω t))
      (fun ω => (g (halfArrayRowProcess X (k+1) 0 ω),
        fun t => e (halfArrayRowProcess X k t ω))) P := by

  obtain ⟨hReverse,hFresh⟩ := degenerateArray_adjacent_inputs_of_causal_maps hn
    R hE P X W Kplus Kminus hRef M hLaw C k hk
  let K := adjacentInitialReverse P (fun j => halfArrayRowProcess X j 0)
    (degenerateArrayNativeLink R hE) k
  let pathEquiv := MeasurableEquiv.piCongrRight (fun _ : Time => e)
  let : IsMarkovKernel K := by unfold K; infer_instance
  have H := hRef
  obtain ⟨_, _, hX₀, _, _, _, _, _, _⟩ := H
  constructor
  · exact hQ.retain_initial_label_reindexed e g _ ((measurable_halfArrayRow (k+1)).comp hX₀)
      K hReverse
  · exact hFresh.comp (Measurable.of_eval fun t => g.measurable.comp (measurable_pi_apply t))
      (g.measurable.prodMap pathEquiv.measurable)

end MatrixBMDrift
