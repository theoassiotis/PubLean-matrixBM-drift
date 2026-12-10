module

public import MatrixBMDrift.Section4
public import MatrixBMDrift.FibreNormalizers
public import MatrixBMDrift.Section4GeneralUnequalZero
public import MatrixBMDrift.Section4GeneralEqualTheorem
public import MatrixBMDrift.Section4Theorem
public import MatrixBMDrift.Section4GeneralKilledDualTheorem
public import MatrixBMDrift.BesqTheorem17
public import MatrixBMDrift.BesqStrongGibbsSolution

open MatrixBMDrift Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace MatrixBMDrift.ComparatorArrays

public theorem proposition48 (n : ℕ) :
  ∀ (D : DiffusionFamily) (rate : Row n) (θ : ℝ),
    D.interval = Set.Ioi 0 → D.HasSmoothCoefficients → D.IsAdmissibleAt 0 →
    EntranceZeroNaturalInfinity D.a D.b → orderedParametersBelow rate θ →
    (∀ i, D.IsAdmissibleAt (rate i)) → D.IsAdmissibleAt θ →
    (∀ y : Row n, weakPositiveRow y →
      let A := {x | x ∈ positiveChamber n ∧ equalInterlaces x y}
      IntegrableOn (equalLinkWeight D rate θ) A ∧
      (∫ x in A, equalLinkWeight D rate θ x) = equalLinkNormalizer D rate θ y) ∧
    (∀ y : Row (n + 1), weakPositiveRow y →
      let A := {x | x ∈ positiveChamber n ∧ unequalInterlaces x y}
      IntegrableOn (unequalLinkWeight D rate θ) A ∧
      (∫ x in A, unequalLinkWeight D rate θ x) = unequalLinkNormalizer D rate θ y) := by
  exact MatrixBMDrift.proposition48 n

public theorem proposition412 (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] :
  ∀ (D : DiffusionFamily) (rate : Row n) (θ : ℝ) (dualP : Time → ℝ → ℝ → ℝ),
    commonTwoLevelAssumptions D rate θ dualP →
    ∀ (M : Measure (Row (n + 1))) (P : Measure Ω) (X : Time → Ω → Row n)
      (Y W Kplus Kminus : Time → Ω → Row (n + 1)) (L : MarkovSemigroup (Row n)),
      IsProbabilityMeasure M → M (positiveChamber (n + 1))ᶜ = 0 →
      (∀ᵐ ω ∂P, Continuous (fun t => X t ω) ∧ ∀ t, X t ω ∈ positiveChamber n) →
      HasAutonomousLowerLaw P X (Y 0) L →
      HasInteriorDensity L (dualConditionedDensity D dualP rate θ) →
      Measure.map (fun ω => (X 0 ω, Y 0 ω)) P = twoLevelLaw M (unequalLevelLink D rate θ) →
      IsReflectedAbove P X Y W Kplus Kminus D.a (wideDrift D.a D.b (D.eigenfunction θ))
        (fun i => if h : 0 < i.val then
          some ⟨i.val - 1, (Nat.sub_lt h Nat.zero_lt_one).trans_le (Nat.le_of_lt_succ i.isLt)⟩
        else none)
        (fun i => if h : i.val < n then some ⟨i.val, h⟩ else none) →
      HasTwoLevelProjection P X Y M (unequalLevelLink D rate θ)
        (generalConditionedDensity D.eigenfunction D.p (appendParameter rate θ)) := by
  exact MatrixBMDrift.proposition412_general n

public theorem proposition413 (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] :
  ∀ (D : DiffusionFamily) (rate : Row n) (θ : ℝ) (dualP : Time → ℝ → ℝ → ℝ),
    commonTwoLevelAssumptions D rate θ dualP →
    ∀ (M : Measure (Row n)) (P : Measure Ω) (X Y W Kplus Kminus : Time → Ω → Row n)
      (L : MarkovSemigroup (Row n)),
      IsProbabilityMeasure M → M (positiveChamber n)ᶜ = 0 →
      (∀ᵐ ω ∂P, Continuous (fun t => X t ω) ∧ ∀ t, X t ω ∈ positiveChamber n) →
      HasAutonomousLowerLaw P X (Y 0) L →
      HasInteriorDensity L (generalConditionedDensity D.eigenfunction D.p rate) →
      Measure.map (fun ω => (X 0 ω, Y 0 ω)) P = twoLevelLaw M (equalLevelLink D rate θ) →
      IsReflectedAbove P X Y W Kplus Kminus D.a
        (fun x => deriv D.a x - wideDrift D.a D.b (D.eigenfunction θ) x)
        some (fun i => if h : i.val + 1 < n then some ⟨i.val + 1, h⟩ else none) →
      HasTwoLevelProjection P X Y M (equalLevelLink D rate θ)
        (dualConditionedDensity D dualP rate θ) := by
  exact MatrixBMDrift.proposition413 n

public theorem section4 (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] :
  ∀ (hn : 0 < n) (D : DiffusionFamily) (rate : Row n),
    D.interval = Set.Ioi 0 → D.HasSmoothCoefficients → D.IsAdmissibleAt 0 →
    EntranceZeroNaturalInfinity D.a D.b →
    StrictMono rate → (∀ i, 0 ≤ rate i) →
    (∀ i, D.IsAdmissibleAt (rate i)) →
    (∀ i, let b := wideDrift D.a D.b (D.eigenfunction (rate i))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun x => deriv D.a x - b x)) →
    ∀ dualP : ℝ → Time → ℝ → ℝ → ℝ,
      (∀ i, IsKilledDualDensity D.a (wideDrift D.a D.b (D.eigenfunction (rate i)))
        (dualP (rate i))) →
      ∀ M : Measure (Row n), IsProbabilityMeasure M → M (positiveChamber n)ᶜ = 0 →
        IsProbabilityMeasure (gibbsLaw hn D.a D.b D.eigenfunction rate M) ∧
        Measure.map (topRow hn) (gibbsLaw hn D.a D.b D.eigenfunction rate M) = M ∧
        HasStrongGibbsSolution (Ω := Ω) hn D.a D.b D.eigenfunction rate M ∧
        ∀ (P : Measure Ω) (X W Kplus Kminus : Time → Ω → HalfArray n),
          Measure.map (X 0) P = gibbsLaw hn D.a D.b D.eigenfunction rate M →
          IsReflectedHalfArray P X W Kplus Kminus D.a (levelDrift D.a D.b D.eigenfunction rate) →
          ∃ (Qtop : MarkovSemigroup (Row n))
              (Q : (k : Level n) → MarkovSemigroup (Row (rowWidth k))),
            HasMarkovLaw P (fun t ω => topRow hn (X t ω)) Qtop ∧
            (∀ x ∈ positiveChamber n, ∀ t : Time, 0 < t →
              HasDensityOn (Qtop.kernel t x) volume (positiveChamber n)
                (generalConditionedDensity D.eigenfunction D.p rate t x)) ∧
            (∀ k, HasMarkovLaw P (fun t ω => X t ω k) (Q k) ∧
              ∀ x ∈ positiveChamber (rowWidth k), ∀ t : Time, 0 < t →
                HasDensityOn ((Q k).kernel t x) volume (positiveChamber (rowWidth k))
                  (levelDensity D rate dualP k t x)) ∧
            ∀ T : Time, Measure.map (X T) P =
              gibbsLaw hn D.a D.b D.eigenfunction rate (M.bind (Qtop.kernel T)) := by
  exact MatrixBMDrift.section4 n

public theorem section4ConstructedDual {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0<n)
    (D : DiffusionFamily) (rate : Row n)
    (hI : D.interval=Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (he : EntranceZeroNaturalInfinity D.a D.b)
    (hstrict : StrictMono rate) (hr : ∀ i, 0≤rate i)
    (hD : ∀ i, D.IsAdmissibleAt (rate i))
    (hYW : ∀ i, let b := wideDrift D.a D.b (D.eigenfunction (rate i))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z)) :
    ∃ dualP : ℝ → Time → ℝ → ℝ → ℝ,
      (∀ i, IsKilledDualDensity D.a (wideDrift D.a D.b (D.eigenfunction (rate i)))
        (dualP (rate i))) ∧
      ∀ M : Measure (Row n), IsProbabilityMeasure M → M (positiveChamber n)ᶜ=0 →
        IsProbabilityMeasure (gibbsLaw hn D.a D.b D.eigenfunction rate M) ∧
        (gibbsLaw hn D.a D.b D.eigenfunction rate M).map (topRow hn)=M ∧
        HasStrongGibbsSolution (Ω := Ω) hn D.a D.b D.eigenfunction rate M ∧
        ∀ (P : Measure Ω) (X W LP UP : Time → Ω → HalfArray n),
          P.map (X 0)=gibbsLaw hn D.a D.b D.eigenfunction rate M →
          IsReflectedHalfArray P X W LP UP D.a (levelDrift D.a D.b D.eigenfunction rate) →
          ∃ (Qtop : MarkovSemigroup (Row n))
              (Q : (k : Level n) → MarkovSemigroup (Row (rowWidth k))),
            HasMarkovLaw P (fun t ω => topRow hn (X t ω)) Qtop ∧
            (∀ x∈positiveChamber n, ∀ t : Time, 0<t →
              HasDensityOn (Qtop.kernel t x) volume (positiveChamber n)
                (generalConditionedDensity D.eigenfunction D.p rate t x)) ∧
            (∀ k, HasMarkovLaw P (fun t ω => X t ω k) (Q k) ∧
              ∀ x∈positiveChamber (rowWidth k), ∀ t : Time, 0<t →
                HasDensityOn ((Q k).kernel t x) volume (positiveChamber (rowWidth k))
                  (levelDensity D rate dualP k t x)) ∧
            ∀ T : Time, P.map (X T)=gibbsLaw hn D.a D.b D.eigenfunction rate
              (M.bind (Qtop.kernel T)) := by
  exact MatrixBMDrift.section4_without_supplied_dual hn D rate hI hcoef hzero he hstrict hr hD hYW

public theorem theorem17 (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] :
  ∀ (hn : 0 < n) (δ : ℝ) (μ : ClosedChamber n), 2 ≤ δ → StrictMono μ.val →
    let ν := δ / 2 - 1
    let ψ := besselPhi ν
    let rate : Row n := fun i => μ.val i / 2
    let a : ℝ → ℝ := fun x => 2 * x
    let b : ℝ → ℝ := fun _ => δ
    ∀ (M : Measure (Row n)) (P : Measure Ω) (X W Kplus Kminus : Time → Ω → HalfArray n),
      IsProbabilityMeasure M → M (positiveChamber n)ᶜ = 0 →
      Measure.map (X 0) P = gibbsLaw hn a b ψ rate M →
      IsReflectedHalfArray P X W Kplus Kminus a (levelDrift a b ψ rate) →
      ∃ Q : MarkovSemigroup (Row n),
        Measure.map (fun ω => topRow hn (X 0 ω)) P = M ∧
        HasMarkovLaw P (fun t ω => topRow hn (X t ω)) Q ∧
        ∀ x ∈ positiveChamber n, ∀ t : Time, 0 < t →
          HasDensityOn (Q.kernel t x) volume (positiveChamber n) (driftSpectralDensity ν μ.val t x) := by
  exact MatrixBMDrift.theorem17 n

public theorem besqStrongGibbsSolution (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] :
  ∀ (hn : 0 < n) (δ : ℝ) (μ : ClosedChamber n), 2 ≤ δ → StrictMono μ.val →
    ∀ M : Measure (Row n), IsProbabilityMeasure M → M (positiveChamber n)ᶜ = 0 →
      let a : ℝ → ℝ := fun x => 2 * x
      let b : ℝ → ℝ := fun _ => δ
      let ψ := besselPhi (δ / 2 - 1)
      let rate : Row n := fun i => μ.val i / 2
      IsProbabilityMeasure (gibbsLaw hn a b ψ rate M) ∧
      Measure.map (topRow hn) (gibbsLaw hn a b ψ rate M) = M ∧
      HasStrongGibbsSolution (Ω := Ω) hn a b ψ rate M := by
  exact MatrixBMDrift.besqStrongGibbsSolution n

end MatrixBMDrift.ComparatorArrays
