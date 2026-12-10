module

public import MatrixBMDrift.Section4GeneralSuppliedLaws
public import MatrixBMDrift.Section5DensityLimit
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Proposition 5.7 for general coefficients, with the actual supplied
array law and the entrance consistency discharged by the density-limit form of (E). -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace MatrixBMDrift

/-- A Markov transition row as a probability measure with its weak topology. -/
def MarkovSemigroup.probabilityKernel {E : Type*} [MeasurableSpace E]
    (Q : MarkovSemigroup E) (t : Time) (x : E) : ProbabilityMeasure E := by
  let := Q.isMarkov t
  exact ⟨Q.kernel t x,inferInstance⟩

/-- Assumption (E) of Section 5.2 at a nonnegative diagonal starting point.
The convergence is weak convergence of probability measures, taken from strict
interior starts; the entrance consistency is kept as its exact separate field. -/
structure IsDiagonalChamberEntranceAt {n : ℕ} (xstar : ℝ)
    (M : Time → Measure (Row n)) (Q : MarkovSemigroup (Row n)) : Prop where
  nonnegative : 0 ≤ xstar
  entrance : IsStrictChamberEntranceLaw M Q
  weakLimit : ∀ (t : Time) (ht : 0 < t),
    Tendsto (Q.probabilityKernel t)
      (𝓝[positiveChamber n] (fun _ => xstar))
      (@nhds (ProbabilityMeasure (Row n)) inferInstance ⟨M t,(entrance t ht).1⟩)

/-- Positive-time Gibbs entrance measures evolve under the original supplied
general array. The full Section 4 theorem is not an additional premise. -/
theorem proposition57_general
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (rate : Row n)
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients) (hzero : D.IsAdmissibleAt 0)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (hr : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i) (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (hYW : ∀ i, let b := wideDrift D.a D.b (D.eigenfunction (rate i))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun x => deriv D.a x-b x))
    (dualP : ℝ → Time → ℝ → ℝ → ℝ)
    (hDual : ∀ i, IsKilledDualDensity D.a (wideDrift D.a D.b (D.eigenfunction (rate i)))
      (dualP (rate i)))
    (M : Time → Measure (Row n)) (Q : MarkovSemigroup (Row n))
    (hQ : HasInteriorDensity Q (generalConditionedDensity D.eigenfunction D.p rate))
    (hE : IsStrictChamberEntranceLaw M Q)
    (P : Measure Ω) (X W LP UP : Time → Ω → HalfArray n)
    (t s : Time) (ht : 0 < t)
    (hInit : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction rate (M t))
    (hRef : IsReflectedHalfArray P X W LP UP D.a (levelDrift D.a D.b D.eigenfunction rate)) :
    P.map (X s) = gibbsLaw hn D.a D.b D.eigenfunction rate (M (t+s)) := by
  obtain ⟨hProb,hSupport,hEvolve⟩ := hE t ht
  let : IsProbabilityMeasure P := hRef.1
  let : IsProbabilityMeasure (M t) := hProb
  obtain ⟨Qtop,_,_,hDensity,_,hEvolution⟩ := section4General_supplied_array_law_of_rate
    hn D hI hcoef hzero hentrance rate hr hr0 hrD hYW dualP hDual
    P X W LP UP hRef (M t) hSupport hInit
  rw [hEvolution s,chamber_bind_eq_of_same_density hDensity hQ hSupport,hEvolve s]

/-- The probability-density limit form of assumption (E) supplies the
strictly supported entrance law used in Proposition 5.7. -/
theorem proposition57_general_of_density_limit
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (rate : Row n)
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients) (hzero : D.IsAdmissibleAt 0)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (hr : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i) (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (hYW : ∀ i, let b := wideDrift D.a D.b (D.eigenfunction (rate i))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun x => deriv D.a x-b x))
    (dualP : ℝ → Time → ℝ → ℝ → ℝ)
    (hDual : ∀ i, IsKilledDualDensity D.a (wideDrift D.a D.b (D.eigenfunction (rate i)))
      (dualP (rate i)))
    (x₀ : Row n) [NeBot (𝓝[positiveChamber n] x₀)]
    (Q : MarkovSemigroup (Row n))
    (hQ : HasInteriorDensity Q (generalConditionedDensity D.eigenfunction D.p rate))
    (M : Time → Measure (Row n)) (g : Time → Row n → ℝ)
    (hProb : ∀ t : Time, 0 < t → IsProbabilityMeasure (M t))
    (hM : ∀ t : Time, 0 < t → HasDensityOn (M t) volume (positiveChamber n) (g t))
    (hlim : ∀ t : Time, 0 < t → ∀ᵐ y ∂(volume : Measure (Row n)).restrict (positiveChamber n),
      Tendsto (fun x => generalConditionedDensity D.eigenfunction D.p rate t x y)
        (𝓝[positiveChamber n] x₀) (𝓝 (g t y)))
    (P : Measure Ω) (X W LP UP : Time → Ω → HalfArray n)
    (t s : Time) (ht : 0 < t)
    (hInit : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction rate (M t))
    (hRef : IsReflectedHalfArray P X W LP UP D.a (levelDrift D.a D.b D.eigenfunction rate)) :
    P.map (X s) = gibbsLaw hn D.a D.b D.eigenfunction rate (M (t+s)) :=
  proposition57_general hn D rate hI hcoef hzero hentrance hr hr0 hrD hYW dualP hDual
    M Q hQ (strictChamberEntrance_of_density_limit x₀ Q _ hQ M g hProb hM hlim)
    P X W LP UP t s ht hInit hRef

/-- Proposition 5.7 under the complete weak entrance assumption (E). -/
theorem proposition57_general_of_diagonalEntrance
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (rate : Row n)
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients) (hzero : D.IsAdmissibleAt 0)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (hr : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i) (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (hYW : ∀ i, let b := wideDrift D.a D.b (D.eigenfunction (rate i))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun x => deriv D.a x-b x))
    (dualP : ℝ → Time → ℝ → ℝ → ℝ)
    (hDual : ∀ i, IsKilledDualDensity D.a (wideDrift D.a D.b (D.eigenfunction (rate i)))
      (dualP (rate i)))
    (M : Time → Measure (Row n)) (Q : MarkovSemigroup (Row n))
    (hQ : HasInteriorDensity Q (generalConditionedDensity D.eigenfunction D.p rate))
    (xstar : ℝ) (hE : IsDiagonalChamberEntranceAt xstar M Q)
    (P : Measure Ω) (X W LP UP : Time → Ω → HalfArray n)
    (t s : Time) (ht : 0 < t)
    (hInit : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction rate (M t))
    (hRef : IsReflectedHalfArray P X W LP UP D.a (levelDrift D.a D.b D.eigenfunction rate)) :
    P.map (X s) = gibbsLaw hn D.a D.b D.eigenfunction rate (M (t+s)) :=
  proposition57_general hn D rate hI hcoef hzero hentrance hr hr0 hrD hYW dualP hDual
    M Q hQ hE.entrance P X W LP UP t s ht hInit hRef

end MatrixBMDrift
