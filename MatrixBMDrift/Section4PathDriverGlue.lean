module

public import MatrixBMDrift.Section4ArrayDriverBlocks
public import MatrixBMDrift.Section4RetainedInitial
public import InterlacingDiffusions.Kernel.MultilevelDriverGlue

/-! A causal row history yields the full lower path readout needed by
the reverse Gibbs initialization and independent fresh driver laws. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions.Multilevel

namespace MatrixBMDrift

/-- Countably many finite prefixes suffice to read the whole lower
coordinate path from the original initial rows and driver block. -/
theorem rowPath_factor_of_prefix_readouts
    {Ω : Type*} [MeasurableSpace Ω]
    {Row Noise : ℕ → Type*} [∀ k, MeasurableSpace (Row k)] [∀ k, MeasurableSpace (Noise k)]
    (P : Measure Ω) (X : ∀ k, Time → Ω → Row k) (noise : ∀ k, Ω → Noise k)
    (N : ℕ) (C : ∀ t : Time, RowCausalMaps P X noise t N)
    (k : ℕ) (hk : k ≤ N) :
    ∃ read : (Row k × LowerRows Row k) × DriverPrefix Noise k → (Time → Row k),
      Measurable read ∧
      (fun ω => read ((X k 0 ω, lowerRowsAt X 0 k ω), driverPrefixAt noise k ω)) =ᵐ[P]
        fun ω t => X k t ω := by
  let horizon (t : Time) := ⌈(t : ℝ)⌉₊
  have hle (t : Time) : t ≤ (horizon t : Time) := by
    exact_mod_cast Nat.le_ceil (t : ℝ)
  let eval (t : Time) (z : (Row k × LowerRows Row k) × DriverPrefix Noise k) :=
    ((C (horizon t)).lowerReadout k hk z).1 ⟨t, hle t⟩
  have heval (t : Time) : Measurable (eval t) :=
    (measurable_pi_apply _).comp ((C (horizon t)).lowerReadout_measurable k hk).fst
  refine ⟨fun z t => eval t z, Measurable.of_eval heval, ?_⟩
  have hAll := ae_all_iff.mpr (fun j : ℕ => (C j).lowerReadout_eq k hk)
  filter_upwards [hAll] with ω h
  funext t
  have heq := congrArg Prod.fst (h (horizon t))
  exact congrFun heq ⟨t, hle t⟩

/-- The Gibbs initial law, the actual lower path readout, and the
driver independence give the reverse initial link and fresh next drivers. -/
theorem finiteGibbs_adjacent_inputs_of_causal_maps
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X W Kplus Kminus : Time → Ω → HalfArray n)
    (a : ℝ → ℝ) (b : Level n → ℝ → ℝ)
    (hRef : IsReflectedHalfArray P X W Kplus Kminus a b)
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n) M)
    (C : ∀ t, RowCausalMaps P (halfArrayRowProcess X) (halfArrayDriverPath W) t (2*n-2))
    (k : ℕ) (hk : k < 2*n-2) :
    letI := finiteGibbsLink_isMarkovKernel D hI hcoef hzero hentrance parameter hrate hr0 hrD
    HasCondDistrib (halfArrayRowProcess X (k+1) 0)
      (fun ω t => halfArrayRowProcess X k t ω)
      ((adjacentInitialReverse P (fun j => halfArrayRowProcess X j 0)
        (finiteGibbsLink D parameter n) k).comap
          (fun p : Time → HalfArrayRow k => p 0) (measurable_pi_apply _)) P ∧
    IndepFun (halfArrayDriverPath W (k+1))
      (fun ω => (halfArrayRowProcess X (k+1) 0 ω, fun t => halfArrayRowProcess X k t ω)) P := by
  let N := 2*n-2
  let rows := halfArrayRowProcess X
  let ξ (j : ℕ) := rows j 0
  let noise := halfArrayDriverPath W
  have H := hRef
  obtain ⟨_, _, hX₀, _, _, _, _, _, _⟩ := H
  have hξ (k : ℕ) : Measurable (ξ k) :=
    (measurable_halfArrayRow k).comp hX₀
  let K := finiteGibbsLink D parameter n
  let : ∀ k, IsMarkovKernel (K k) :=
    finiteGibbsLink_isMarkovKernel D hI hcoef hzero hentrance parameter hrate hr0 hrD
  let ν := M.map (halfArrayTopRowEquiv hn).symm
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (halfArrayTopRowEquiv hn).symm.measurable.aemeasurable).mpr inferInstance
  have hInit := finiteGibbs_initial_link_product hn D hI hcoef hzero hentrance parameter hrate hr0 hrD
    P X hX₀ M hM hLaw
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

/-- The exact finite Gibbs law and supplied driver paths give both
freshness and retained-initial-label autonomy at every adjacent pair.
The lower natural Markov law is the inductive input. -/
theorem finiteGibbs_adjacent_autonomy_of_causal_maps
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X W Kplus Kminus : Time → Ω → HalfArray n)
    (a : ℝ → ℝ) (b : Level n → ℝ → ℝ)
    (hRef : IsReflectedHalfArray P X W Kplus Kminus a b)
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n) M)
    (C : ∀ t, RowCausalMaps P (halfArrayRowProcess X) (halfArrayDriverPath W) t (2*n-2))
    (k : ℕ) (hk : k < 2*n-2) (Q : MarkovSemigroup (HalfArrayRow k))
    (hQ : HasMarkovLaw P (halfArrayRowProcess X k) Q) :
    HasAutonomousLowerLaw P (halfArrayRowProcess X k) (halfArrayRowProcess X (k+1) 0) Q ∧
    IndepFun (halfArrayDriverPath W (k+1))
      (fun ω => (halfArrayRowProcess X (k+1) 0 ω, fun t => halfArrayRowProcess X k t ω)) P := by
  let : ∀ k, IsMarkovKernel (finiteGibbsLink D parameter n k) :=
    finiteGibbsLink_isMarkovKernel D hI hcoef hzero hentrance parameter hrate hr0 hrD
  obtain ⟨hReverse, hFresh⟩ := finiteGibbs_adjacent_inputs_of_causal_maps hn
    D hI hcoef hzero hentrance parameter hrate hr0 hrD P X W Kplus Kminus a b hRef M hM hLaw C k hk
  have H := hRef
  obtain ⟨_, _, hX₀, _, _, _, _, _, _⟩ := H
  exact ⟨hQ.retain_initial_label _ ((measurable_halfArrayRow (k+1)).comp hX₀)
    (adjacentInitialReverse P (fun j => halfArrayRowProcess X j 0) (finiteGibbsLink D parameter n) k)
    hReverse, hFresh⟩

/-- Retain and reindex both actual rows without changing the supplied probability. -/
theorem finiteGibbs_adjacent_autonomy_reindexed
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X W Kplus Kminus : Time → Ω → HalfArray n)
    (a : ℝ → ℝ) (b : Level n → ℝ → ℝ)
    (hRef : IsReflectedHalfArray P X W Kplus Kminus a b)
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n) M)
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
  let : ∀ k, IsMarkovKernel (finiteGibbsLink D parameter n k) :=
    finiteGibbsLink_isMarkovKernel D hI hcoef hzero hentrance parameter hrate hr0 hrD
  obtain ⟨hReverse, hFresh⟩ := finiteGibbs_adjacent_inputs_of_causal_maps hn
    D hI hcoef hzero hentrance parameter hrate hr0 hrD P X W Kplus Kminus a b hRef M hM hLaw C k hk
  let K := adjacentInitialReverse P (fun j => halfArrayRowProcess X j 0)
    (finiteGibbsLink D parameter n) k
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
