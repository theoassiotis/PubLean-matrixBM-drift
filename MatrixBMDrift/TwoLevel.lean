module

public import MatrixBMDrift.Interacting

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace MatrixBMDrift

/-- The density on the interior for the dual diffusion absorbed at zero.
Restricting its transition law to the interior gives the zero-killed law. -/
def IsKilledDualDensity (a b : ℝ → ℝ) (p : Time → ℝ → ℝ → ℝ) : Prop :=
  ∃ (L : ℝ → Measure RealPath) (Q : MarkovSemigroup ℝ),
    ∀ x : ℝ, 0 < x →
      (∀ᵐ w ∂(L x),
        w.val 0 = x ∧ (∀ t : Time, 0 ≤ w.val t) ∧
          ∀ s t : Time, s ≤ t → w.val s = 0 → w.val t = 0) ∧
      HasMarkovLaw (L x) (fun t w => w.val t) Q ∧
      SolvesDiffusionMartingaleProblem (Set.Ioi 0) a
        (fun z => deriv a z - b z) (L x) ∧
      ∀ t : Time, 0 < t →
        HasDensityOn ((Q.kernel t x).restrict (Set.Ioi 0)) volume (Set.Ioi 0) (p t x)

/-- Interlacing of a lower and an upper row with equal lengths. -/
def equalInterlaces {n : ℕ} (x y : Row n) : Prop :=
  (∀ i, x i ≤ y i) ∧ ∀ i j : Fin n, j.val = i.val + 1 → y i ≤ x j

/-- Interlacing of a lower row with an upper row one particle longer. -/
def unequalInterlaces {n : ℕ} (x : Row n) (y : Row (n + 1)) : Prop :=
  ∀ i : Fin n, y i.castSucc ≤ x i ∧ x i ≤ y i.succ

def weakPositiveRow {n : ℕ} (x : Row n) : Prop :=
  (∀ i, 0 < x i) ∧ Monotone x

def appendParameter {n : ℕ} (rate : Row n) (θ : ℝ) : Row (n + 1) :=
  fun i => if h : i.val < n then rate ⟨i.val, h⟩ else θ

noncomputable def relativeDeterminantH {n : ℕ} (ψ : ℝ → ℝ → ℝ)
    (rate : Row n) (θ : ℝ) (x : Row n) : ℝ :=
  determinantH ψ rate x / ∏ i, ψ θ (x i)

noncomputable def dualWeight {n : ℕ} (a b : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ)
    (rate : Row n) (θ : ℝ) (x : Row n) : ℝ :=
  let dualSpeed := scaleDensity a (wideDrift a b (ψ θ))
  (-1 : ℝ) ^ n * (Matrix.of fun (i j : Fin n) =>
    deriv (fun z => ψ (rate i) z / ψ θ z) (x j) / dualSpeed (x j)).det

noncomputable def equalLinkWeight {n : ℕ} (D : DiffusionFamily) (rate : Row n) (θ : ℝ)
    (x : Row n) : ℝ :=
  relativeDeterminantH D.eigenfunction rate θ x *
    ∏ i, speedDensity D.a (wideDrift D.a D.b (D.eigenfunction θ)) (x i)

noncomputable def unequalLinkWeight {n : ℕ}
    (D : DiffusionFamily) (rate : Row n) (θ : ℝ) (x : Row n) : ℝ :=
  dualWeight D.a D.b D.eigenfunction rate θ x *
    ∏ i, scaleDensity D.a (wideDrift D.a D.b (D.eigenfunction θ)) (x i)

noncomputable def equalLinkNormalizer {n : ℕ}
    (D : DiffusionFamily) (rate : Row n) (θ : ℝ) (y : Row n) : ℝ :=
  dualWeight D.a D.b D.eigenfunction rate θ y / ∏ i, (θ - rate i)

noncomputable def unequalLinkNormalizer {n : ℕ}
    (D : DiffusionFamily) (rate : Row n) (θ : ℝ) (y : Row (n + 1)) : ℝ :=
  relativeDeterminantH D.eigenfunction (appendParameter rate θ) θ y

def orderedParametersBelow {n : ℕ} (rate : Row n) (θ : ℝ) : Prop :=
  0 ≤ θ ∧ StrictMono rate ∧ ∀ i, 0 ≤ rate i ∧ rate i < θ

/-- Proposition 4.8, using the scale density as the unnormalized dual speed. -/
def proposition48Statement (n : ℕ) : Prop :=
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
      (∫ x in A, unequalLinkWeight D rate θ x) = unequalLinkNormalizer D rate θ y)

noncomputable def equalLevelLink {n : ℕ} (D : DiffusionFamily) (rate : Row n) (θ : ℝ)
    (y : Row n) : Measure (Row n) :=
  densityOn volume {x | x ∈ positiveChamber n ∧ equalInterlaces x y}
    (fun x => equalLinkWeight D rate θ x / equalLinkNormalizer D rate θ y)

noncomputable def unequalLevelLink {n : ℕ} (D : DiffusionFamily) (rate : Row n) (θ : ℝ)
    (y : Row (n + 1)) : Measure (Row n) :=
  densityOn volume {x | x ∈ positiveChamber n ∧ unequalInterlaces x y}
    (fun x => unequalLinkWeight D rate θ x / unequalLinkNormalizer D rate θ y)

noncomputable def dualConditionedDensity {n : ℕ} (D : DiffusionFamily)
    (dualP : Time → ℝ → ℝ → ℝ) (rate : Row n) (θ : ℝ)
    (t : Time) (x y : Row n) : ℝ :=
  let H := dualWeight D.a D.b D.eigenfunction rate θ
  Real.exp (-(∑ i, (rate i - θ)) * (t : ℝ)) * (H y / H x) *
    (Matrix.of fun (i j : Fin n) => dualP t (x i) (y j)).det

def HasInteriorDensity {n : ℕ} (Q : MarkovSemigroup (Row n))
    (d : Time → Row n → Row n → ℝ) : Prop :=
  ∀ x ∈ positiveChamber n, ∀ t : Time, 0 < t →
    HasDensityOn (Q.kernel t x) volume (positiveChamber n) (d t x)

noncomputable def twoLevelLaw {m n : ℕ} (M : Measure (Row m))
    (link : Row m → Measure (Row n)) : Measure (Row n × Row m) :=
  M.bind fun y => Measure.map (fun x => (x, y)) (link y)

/-- The upper row is driven by Brownian motions independent of the lower paths
and the initial upper row. The optional wall functions give its two contacts. -/
def IsReflectedAbove {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (P : Measure Ω) (X : Time → Ω → Row n) (Y W Kplus Kminus : Time → Ω → Row m)
    (a b : ℝ → ℝ) (lower upper : Fin m → Option (Fin n)) : Prop :=
  (∀ t, Measurable (X t) ∧ Measurable (W t)) ∧ Measurable (Y 0) ∧
  (∀ i, IsBrownianReal (fun t ω => W t ω i) P) ∧
  iIndepFun (fun i ω t => W t ω i) P ∧
  IndepFun (fun ω => ((fun t => X t ω), Y 0 ω)) (fun ω t => W t ω) P ∧
  (∀ t,
    let F := naturalPast X t ⊔ naturalPast W t ⊔ MeasurableSpace.comap (Y 0) inferInstance
    Measurable[F] (Y t) ∧ Measurable[F] (Kplus t) ∧ Measurable[F] (Kminus t)) ∧
  (∀ᵐ ω ∂P,
    Continuous (fun t => Y t ω) ∧ (∀ t, weakPositiveRow (Y t ω)) ∧
    ∀ i : Fin m,
      (∀ j ∈ lower i, ∀ t, X t ω j ≤ Y t ω i) ∧
      (∀ j ∈ upper i, ∀ t, Y t ω i ≤ X t ω j) ∧
      IsWallRegulator (fun t => Y t ω i) ((lower i).map fun j t => X t ω j)
        (fun t => Kplus t ω i) ∧
      IsWallRegulator (fun t => Y t ω i) ((upper i).map fun j t => X t ω j)
        (fun t => Kminus t ω i)) ∧
  ∀ (i : Fin m) (t : Time),
    let y := fun s ω => Y s ω i
    TendstoInMeasure P
      (fun r => itoSum (fun s ω => Real.sqrt (2 * a (y s ω)))
        (fun s ω => W s ω i) t r) atTop
      (fun ω => y t ω - y 0 ω -
        (∫ s in (0 : ℝ)..(t : ℝ), b (y (Real.toNNReal s) ω)) -
          Kplus t ω i + Kminus t ω i)

def commonTwoLevelAssumptions {n : ℕ}
    (D : DiffusionFamily) (rate : Row n) (θ : ℝ) (dualP : Time → ℝ → ℝ → ℝ) : Prop :=
  D.interval = Set.Ioi 0 ∧ D.HasSmoothCoefficients ∧ D.IsAdmissibleAt 0 ∧
  EntranceZeroNaturalInfinity D.a D.b ∧ orderedParametersBelow rate θ ∧
  (∀ i, D.IsAdmissibleAt (rate i)) ∧ D.IsAdmissibleAt θ ∧
  let b := wideDrift D.a D.b (D.eigenfunction θ)
  YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun x => deriv D.a x - b x) ∧
    IsKilledDualDensity D.a b dualP

/-- The lower row evolves autonomously after sampling both starting rows.
Its Markov property persists after the initial upper row is observed. -/
def HasAutonomousLowerLaw {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (P : Measure Ω) (X : Time → Ω → Row n) (Y₀ : Ω → Row m)
    (L : MarkovSemigroup (Row n)) : Prop :=
  HasMarkovLawIn P X L
    (fun s => naturalPast X s ⊔ MeasurableSpace.comap Y₀ inferInstance)

/-- The common conclusion of Propositions 4.12 and 4.13, with the exact upper
transition density and the evolved two-level law. -/
def HasTwoLevelProjection {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ} (P : Measure Ω)
    (X : Time → Ω → Row n) (Y : Time → Ω → Row m) (M : Measure (Row m))
    (link : Row m → Measure (Row n)) (d : Time → Row m → Row m → ℝ) : Prop :=
  ∃ Q : MarkovSemigroup (Row m),
    HasInteriorDensity Q d ∧ HasMarkovLaw P Y Q ∧ Measure.map (Y 0) P = M ∧
    (∀ᵐ ω ∂P, ∀ t : Time, Y t ω ∈ positiveChamber m) ∧
    ∀ T : Time, Measure.map (fun ω => (X T ω, Y T ω)) P =
      twoLevelLaw (M.bind (Q.kernel T)) link

/-- Proposition 4.12, with an upper row of length `n+1`. -/
def proposition412Statement (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] : Prop :=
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
        (fun i => if h : 0 < i.val then some ⟨i.val - 1, by omega⟩ else none)
        (fun i => if h : i.val < n then some ⟨i.val, h⟩ else none) →
      HasTwoLevelProjection P X Y M (unequalLevelLink D rate θ)
        (generalConditionedDensity D.eigenfunction D.p (appendParameter rate θ))

/-- Proposition 4.13, with an upper row of the same length as the lower row. -/
def proposition413Statement (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] : Prop :=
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
        (dualConditionedDensity D dualP rate θ)

end MatrixBMDrift
