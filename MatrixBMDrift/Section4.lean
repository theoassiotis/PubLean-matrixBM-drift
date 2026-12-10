module

public import MatrixBMDrift.TwoLevel

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace MatrixBMDrift

def rowPrefix {n : ℕ} (rate : Row n) (k : Level n) : Row (rowWidth k) :=
  fun i => if hi : i.val < n then rate ⟨i.val, hi⟩ else 0

def evenParameter {n : ℕ} (rate : Row n) (k : Level n) : ℝ :=
  if hk : rowWidth k < n then rate ⟨rowWidth k, hk⟩ else 0

/-- Equations (34) and (35), with zero-based row indexing. -/
noncomputable def levelDensity {n : ℕ} (D : DiffusionFamily) (rate : Row n)
    (dualP : ℝ → Time → ℝ → ℝ → ℝ) (k : Level n)
    (t : Time) (x y : Row (rowWidth k)) : ℝ :=
  if k.val % 2 = 0 then
    generalConditionedDensity D.eigenfunction D.p (rowPrefix rate k) t x y
  else
    let θ := evenParameter rate k
    dualConditionedDensity D (dualP θ) (rowPrefix rate k) θ t x y

/-- Existence and pathwise uniqueness for (36) under the Gibbs initialization.
The input is the supplied independent Brownian family and initial array. -/
def HasStrongGibbsSolution {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (a b : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (rate : Row n) (M : Measure (Row n)) : Prop :=
  ∀ (P : Measure Ω) (Z : Ω → HalfArray n) (W : Time → Ω → HalfArray n),
    IsProbabilityMeasure P → Measurable Z → (∀ t, Measurable (W t)) →
    (∀ j : Particle n, IsBrownianReal (fun t ω => W t ω j.1 j.2) P) →
    iIndepFun (fun (j : Particle n) ω t => W t ω j.1 j.2) P →
    IndepFun Z (fun ω t => W t ω) P →
    Measure.map Z P = gibbsLaw hn a b ψ rate M →
    ∃ (X Kplus Kminus : Time → Ω → HalfArray n),
      X 0 = Z ∧ IsReflectedHalfArray P X W Kplus Kminus a (levelDrift a b ψ rate) ∧
      ∀ (Y Lplus Lminus : Time → Ω → HalfArray n),
        (∀ᵐ ω ∂P, Y 0 ω = Z ω) →
        IsReflectedHalfArray P Y W Lplus Lminus a (levelDrift a b ψ rate) →
        ∀ᵐ ω ∂P, ∀ t : Time, X t ω = Y t ω

/-- Proposition 4.17. Each row is Markov in its own past, and the full
array at every fixed time has the evolved Gibbs law. -/
def section4Statement (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] : Prop :=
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
              gibbsLaw hn D.a D.b D.eigenfunction rate (M.bind (Qtop.kernel T))

/-- The BESQ existence and uniqueness obligation used with Theorem 1.7. -/
def besqStrongGibbsSolutionStatement (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] : Prop :=
  ∀ (hn : 0 < n) (δ : ℝ) (μ : ClosedChamber n), 2 ≤ δ → StrictMono μ.val →
    ∀ M : Measure (Row n), IsProbabilityMeasure M → M (positiveChamber n)ᶜ = 0 →
      let a : ℝ → ℝ := fun x => 2 * x
      let b : ℝ → ℝ := fun _ => δ
      let ψ := besselPhi (δ / 2 - 1)
      let rate : Row n := fun i => μ.val i / 2
      IsProbabilityMeasure (gibbsLaw hn a b ψ rate M) ∧
      Measure.map (topRow hn) (gibbsLaw hn a b ψ rate M) = M ∧
      HasStrongGibbsSolution (Ω := Ω) hn a b ψ rate M

end MatrixBMDrift
