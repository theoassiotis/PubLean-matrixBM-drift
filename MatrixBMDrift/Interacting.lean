module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.BrownianMotion.Basic
public import MatrixBMDrift.Conditioned

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace MatrixBMDrift

noncomputable def scaleDensity (a b : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-(∫ z in (1 : ℝ)..x, b z / a z))

noncomputable def speedDensity (a b : ℝ → ℝ) (x : ℝ) : ℝ :=
  (a x * scaleDensity a b x)⁻¹

noncomputable def endpointIntegral (left : Bool) (f g : ℝ → ℝ) : ℝ≥0∞ :=
  if left then
    ∫⁻ x in Set.Ioo 0 1, (∫⁻ y in Set.Ioo 0 x, ENNReal.ofReal (f y)) *
      ENNReal.ofReal (g x)
  else
    ∫⁻ x in Set.Ioi 1, (∫⁻ y in Set.Ioi x, ENNReal.ofReal (f y)) *
      ENNReal.ofReal (g x)

def EntranceZeroNaturalInfinity (a b : ℝ → ℝ) : Prop :=
  let s := scaleDensity a b
  let m := speedDensity a b
  endpointIntegral true s m = ∞ ∧ endpointIntegral true m s < ∞ ∧
    endpointIntegral false s m = ∞ ∧ endpointIntegral false m s = ∞

def YamadaWatanabe (a b : ℝ → ℝ) : Prop :=
  ∃ ρ : ℝ → ℝ, ∃ C₁ C₂ : ℝ,
    Measurable ρ ∧ MonotoneOn ρ (Set.Ioi 0) ∧ (∀ u > 0, 0 < ρ u) ∧
    (∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (ρ u)⁻¹) = ∞ ∧
    0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    (∀ x > 0, (Real.sqrt (a x)) ^ 2 ≤ C₁ * (1 + x ^ 2)) ∧
    ∀ x y : ℝ, 0 < x → 0 < y → x ≠ y →
      |Real.sqrt (a x) - Real.sqrt (a y)| ^ 2 ≤ ρ |x - y| ∧
      |b x - b y| ≤ C₂ * |x - y|

abbrev Level (n : ℕ) := Fin (2 * n - 1)

def rowWidth {n : ℕ} (k : Level n) : ℕ :=
  (k.val + 2) / 2

abbrev HalfArray (n : ℕ) := (k : Level n) → Row (rowWidth k)
abbrev Particle (n : ℕ) := Σ k : Level n, Fin (rowWidth k)

def topLevel {n : ℕ} (hn : 0 < n) : Level n :=
  ⟨2 * n - 2, by omega⟩

theorem rowWidth_top {n : ℕ} (hn : 0 < n) : rowWidth (topLevel hn) = n := by
  change (2 * n - 2 + 2) / 2 = n
  omega

def topRow {n : ℕ} (hn : 0 < n) (x : HalfArray n) : Row n :=
  fun i => x (topLevel hn) (Fin.cast (rowWidth_top hn).symm i)

def arrayAt {n : ℕ} (x : HalfArray n) (k i : ℕ) : ℝ :=
  if hk : k < 2 * n - 1 then
    if hi : i < rowWidth (⟨k, hk⟩ : Level n) then x ⟨k, hk⟩ ⟨i, hi⟩ else 0
  else 0

/-- Neighbor locations below the particle, as zero-based (row, column) pairs.
A missing neighbor contributes no regulator. -/
def lowerNeighbor {n : ℕ} (j : Particle n) : Option (ℕ × ℕ) :=
  let k := j.1.val
  let i := j.2.val
  if k = 0 then none
  else if k % 2 = 1 then some (k - 1, i)
  else if i = 0 then none else some (k - 1, i - 1)

def upperNeighbor {n : ℕ} (j : Particle n) : Option (ℕ × ℕ) :=
  let k := j.1.val
  let i := j.2.val
  if k = 0 then none
  else if k % 2 = 1 then
    if i + 1 < rowWidth j.1 then some (k - 1, i + 1) else none
  else if i + 1 < rowWidth j.1 then some (k - 1, i) else none

def InHalfArray {n : ℕ} (x : HalfArray n) : Prop :=
  (∀ k, x k ∈ positiveChamber (rowWidth k)) ∧
    ∀ j : Particle n,
      (∀ v ∈ lowerNeighbor j, arrayAt x v.1 v.2 ≤ x j.1 j.2) ∧
      ∀ v ∈ upperNeighbor j, x j.1 j.2 ≤ arrayAt x v.1 v.2

noncomputable def levelDrift {n : ℕ}
    (a b : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (rate : Row n) (k : Level n) (x : ℝ) : ℝ :=
  if h : k.val / 2 + k.val % 2 < n then
    let θ := rate ⟨k.val / 2 + k.val % 2, h⟩
    if k.val % 2 = 0 then wideDrift a b (ψ θ) x
    else deriv a x - wideDrift a b (ψ θ) x
  else 0

/-- The reference law with top row fixed and Lebesgue measure on every other row. -/
noncomputable def gibbsReference {n : ℕ} (hn : 0 < n) (x : Row n) :
    Measure (HalfArray n) :=
  Measure.pi (fun k =>
    if hk : k = topLevel hn then
      Measure.dirac (fun i => x (Fin.cast ((congrArg rowWidth hk).trans (rowWidth_top hn)) i))
    else volume)

-- The dual speed density here is scaleDensity, so the powers of a(1) cancel
-- the conversion to the dual speed convention of Proposition 4.16.
/-- The relative density in Proposition 4.16. The indicator of interlacing
is applied by restricting the reference law. -/
noncomputable def gibbsDensity {n : ℕ} (hn : 0 < n) (a b : ℝ → ℝ)
    (ψ : ℝ → ℝ → ℝ) (rate : Row n) (x : HalfArray n) : ℝ :=
  let last := rate ⟨n - 1, by omega⟩
  let parameter := fun j : ℕ => if hj : j < n then rate ⟨j, hj⟩ else 0
  crossBlockVandermonde rate / determinantH ψ rate (topRow hn x) *
    (∏ i : Fin n, ψ last (topRow hn x i)) *
    ∏ j ∈ Finset.range (n - 1), ∏ i ∈ Finset.range (j + 1),
      let odd := arrayAt x (2 * j) i
      let even := arrayAt x (2 * j + 1) i
      ψ (parameter (j + 1)) odd * ψ (parameter j) odd * speedDensity a b odd *
        (ψ (parameter (j + 1)) even)⁻¹ ^ 2 * scaleDensity a b even

noncomputable def gibbsLaw {n : ℕ} (hn : 0 < n) (a b : ℝ → ℝ)
    (ψ : ℝ → ℝ → ℝ) (rate : Row n) (M : Measure (Row n)) : Measure (HalfArray n) :=
  M.bind (fun x =>
    densityOn (gibbsReference hn x) {z | InHalfArray z} (gibbsDensity hn a b ψ rate))

noncomputable def gridTime (t : Time) (m l : ℕ) : Time :=
  t * (l : Time) / ((m + 1 : ℕ) : Time)

/-- The left-point approximation of the Itô integral on a uniform partition. -/
noncomputable def itoSum {Ω : Type*} (H W : Time → Ω → ℝ) (t : Time)
    (m : ℕ) (ω : Ω) : ℝ :=
  ∑ l ∈ Finset.range (m + 1),
    H (gridTime t m l) ω * (W (gridTime t m (l + 1)) ω - W (gridTime t m l) ω)

def IsWallRegulator (position : Time → ℝ) (wall : Option (Time → ℝ))
    (K : Time → ℝ) : Prop :=
  K 0 = 0 ∧ Continuous K ∧ Monotone K ∧
    (wall = none → ∀ t, K t = 0) ∧
    ∀ b ∈ wall, ∀ s t : Time, s ≤ t →
      (∀ r ∈ Set.Icc s t, position r ≠ b r) → K t = K s

def IsRegulator {n : ℕ} (j : Particle n) (neighbor : Option (ℕ × ℕ))
    (X : Time → HalfArray n) (K : Time → ℝ) : Prop :=
  IsWallRegulator (fun t => X t j.1 j.2)
    (neighbor.map fun v t => arrayAt (X t) v.1 v.2) K

/-- Strong reflecting SDEs (36)–(39) with regulators. The normalization is
K⁺ = L⁺/2 and K⁻ = L⁻/2 with the one-sided local times of nonnegative gaps. -/
def IsReflectedHalfArray {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (X W Kplus Kminus : Time → Ω → HalfArray n)
    (a : ℝ → ℝ) (b : Level n → ℝ → ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ t, Measurable (W t)) ∧ Measurable (X 0) ∧
    (∀ j : Particle n, IsBrownianReal (fun t ω => W t ω j.1 j.2) P) ∧
    iIndepFun (fun (j : Particle n) ω t => W t ω j.1 j.2) P ∧
    IndepFun (X 0) (fun ω t => W t ω) P ∧
    (∀ t,
      let F := naturalPast W t ⊔ MeasurableSpace.comap (X 0) inferInstance
      Measurable[F] (X t) ∧ Measurable[F] (Kplus t) ∧ Measurable[F] (Kminus t)) ∧
    (∀ᵐ ω ∂P,
      (∀ t, InHalfArray (X t ω)) ∧
      Continuous (fun t => X t ω) ∧
      ∀ j : Particle n,
        IsRegulator j (lowerNeighbor j) (fun t => X t ω) (fun t => Kplus t ω j.1 j.2) ∧
        IsRegulator j (upperNeighbor j) (fun t => X t ω) (fun t => Kminus t ω j.1 j.2)) ∧
    ∀ (j : Particle n) (t : Time),
      let x := fun u ω => X u ω j.1 j.2
      TendstoInMeasure P
        (fun m => itoSum (fun u ω => Real.sqrt (2 * a (x u ω)))
          (fun u ω => W u ω j.1 j.2) t m)
        atTop (fun ω =>
          x t ω - x 0 ω -
            (∫ r in (0 : ℝ)..(t : ℝ), b j.1 (x (Real.toNNReal r) ω)) -
              Kplus t ω j.1 j.2 + Kminus t ω j.1 j.2)

/-- Theorem 1.7 with explicit nonnegative drift parameters and the initial
Gibbs law on the full array. -/
def theorem17Statement (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] : Prop :=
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
          HasDensityOn (Q.kernel t x) volume (positiveChamber n) (driftSpectralDensity ν μ.val t x)

end MatrixBMDrift
