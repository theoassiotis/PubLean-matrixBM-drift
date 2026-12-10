module

public import MatrixBMDrift.Section5BesqEntrance
public import MatrixBMDrift.Section5RightEdge
public import MatrixBMDrift.Section5DegenerateArrayCausal
public import MatrixBMDrift.Section5GeneralEntrance
public import MatrixBMDrift.Section5DegenerateArrayStrongChainLaw
public import MatrixBMDrift.Section5DegenerateArrayMain
public import MatrixBMDrift.Section5DegenerateArrayStrongChainUniqueness
public import MatrixBMDrift.Section5GeneralWithoutSuppliedDual
public import MatrixBMDrift.Section5BesqEntranceTheorem

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic InterlacingDiffusions.Multilevel

namespace MatrixBMDrift.ComparatorSection5

/-- Exact type of `MatrixBMDrift.exists_degenerateStrong_original_array_with_gibbs_law`. -/
theorem proposition56_strong_gibbs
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
    (hLaw : P.map Z = degenerateArrayGibbsLaw R hE (Nat.succ_pos n) M) :
    ∃ X LP UP : Time → Ω → HalfArray (n+1),
      X 0 = Z ∧ IsReflectedHalfArray P X W LP UP a (degenerateArrayDrift a b) ∧
      HasMarkovLaw P (fun t ω => topRow (Nat.succ_pos n) (X t ω))
        (degenerateArrayPrimalSemigroup R hE n) ∧
      HasInteriorDensity (degenerateArrayPrimalSemigroup R hE n) (degenerateArrayPrimalDensity R n) ∧
      ∀ t, P.map (X t) = degenerateArrayGibbsLaw R hE (Nat.succ_pos n)
        (M.bind ((degenerateArrayPrimalSemigroup R hE n).kernel t)) := by
  exact MatrixBMDrift.exists_degenerateStrong_original_array_with_gibbs_law n R hE hYW hYWD P Z W hZ hW hB hInd hFresh M hM hLaw

/-- Exact type of `MatrixBMDrift.proposition57_general_of_diagonalEntrance_withoutSuppliedDual`. -/
theorem proposition57_general_entrance
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (rate : Row n)
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients) (hzero : D.IsAdmissibleAt 0)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (hr : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i) (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (hYW : ∀ i, let b := wideDrift D.a D.b (D.eigenfunction (rate i))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun x => deriv D.a x-b x))
    (M : Time → Measure (Row n)) (Q : MarkovSemigroup (Row n))
    (hQ : HasInteriorDensity Q (generalConditionedDensity D.eigenfunction D.p rate))
    (xstar : ℝ) (hE : IsDiagonalChamberEntranceAt xstar M Q)
    (P : Measure Ω) (X W LP UP : Time → Ω → HalfArray n)
    (t s : Time) (ht : 0 < t)
    (hInit : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction rate (M t))
    (hRef : IsReflectedHalfArray P X W LP UP D.a (levelDrift D.a D.b D.eigenfunction rate)) :
    P.map (X s) = gibbsLaw hn D.a D.b D.eigenfunction rate (M (t+s)) := by
  exact MatrixBMDrift.proposition57_general_of_diagonalEntrance_withoutSuppliedDual hn D rate hI hcoef hzero hentrance hr hr0 hrD hYW M Q hQ xstar hE P X W LP UP t s ht hInit hRef

/-- Exact type of `MatrixBMDrift.lemma59_besq_zero_entrance`. -/
theorem lemma59_besq_zero_entrance {n : ℕ} (δ : ℝ) (hδ : 2 ≤ δ)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) :
    let ν := δ / 2 - 1
    ∃ Q : MarkovSemigroup (Row n),
      HasInteriorDensity Q (driftSpectralDensity ν μ.val) ∧
      IsStrictChamberEntranceLaw (wideBesqZeroEntranceMeasure ν μ) Q ∧
      ∀ (t : Time), 0 < t → ∀ A : Set (Row n), MeasurableSet A →
        Tendsto (fun x => (Q.kernel t x).real A) (𝓝[positiveChamber n] (0 : Row n))
          (𝓝 ((wideBesqZeroEntranceMeasure ν μ t).real A)) := by
  exact MatrixBMDrift.lemma59_besq_zero_entrance δ hδ μ hμ

/-- Exact type of `MatrixBMDrift.section5RightEdge_general_conditioned_proposition510_withoutSuppliedDual`. -/
theorem proposition510_conditioned_projected_edge
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (hI : D.interval = Ioi 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hr : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hYW : ∀ i, let b := wideDrift D.a D.b (D.eigenfunction (rate i))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun x => deriv D.a x-b x))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (P : Measure Ω) (X W Kplus Kminus : Time → Ω → HalfArray n)
    (hInit : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction rate M)
    (hRef : IsReflectedHalfArray P X W Kplus Kminus D.a
      (levelDrift D.a D.b D.eigenfunction rate)) :
    let R := M.bind (fun x => ProbabilityTheory.cond
      (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval))
    P.map (fun ω => section5RightEdge (X 0 ω)) =
        (gibbsLaw hn D.a D.b D.eigenfunction rate M).map section5RightEdge ∧
      P.map (fun ω t => section5RightEdge (X t ω) (topLevel hn)) =
        R.map (fun w t => section5RowMaximum hn (observe t w)) ∧
      ∃ (F : Ω → C(Time,ℝ)) (G : EnsemblePath n → C(Time,ℝ)),
        Measurable F ∧ Measurable G ∧
        (∀ᵐ ω ∂P, ∀ t, F ω t = section5RightEdge (X t ω) (topLevel hn)) ∧
        (∀ᵐ w ∂R, ∀ t, G w t = section5RowMaximum hn (observe t w)) ∧ P.map F = R.map G := by
  exact MatrixBMDrift.section5RightEdge_general_conditioned_proposition510_withoutSuppliedDual hn D hD hAO hI hentrance rate hr hr0 hYW M hM P X W Kplus Kminus hInit hRef

/-- Exact type of `MatrixBMDrift.degenerateArray_physical_supplied_row_laws`. -/
theorem proposition56_all_rows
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
  exact MatrixBMDrift.degenerateArray_physical_supplied_row_laws hn R hE hYW hYWD P X W Kplus Kminus hRef M hLaw

/-- Exact type of `MatrixBMDrift.degenerateStrong_array_pathwise_unique_with_regulators`. -/
theorem proposition56_same_basis
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    {P : Measure Ω} {X Y W L U L' U' : Time → Ω → HalfArray n}
    (hX : IsReflectedHalfArray P X W L U a (degenerateArrayDrift a b))
    (hY : IsReflectedHalfArray P Y W L' U' a (degenerateArrayDrift a b))
    (hStart : X 0 =ᵐ[P] Y 0) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω ∧ L t ω = L' t ω ∧ U t ω = U' t ω := by
  exact MatrixBMDrift.degenerateStrong_array_pathwise_unique_with_regulators hn R hYW hYWD hX hY hStart

end MatrixBMDrift.ComparatorSection5
