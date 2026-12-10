module

public import MatrixBMDrift.Section5DegenerateArrayMain
public import MatrixBMDrift.Section5GeneralEntrance

/-! Remark 5.8 of arXiv:2107.05028v2: the degenerate analogue of
Proposition 5.7, under the corresponding entrance assumption (E).
No boundary density jets or interchange of differentiation and integration
is asserted. The actual supplied dynamics and full Gibbs law are retained. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- The part of degenerate assumption (E) used by the fixed-time evolution
is precisely the probability, strict support and entrance consistency of
the actual primal harmonic determinant semigroup. -/
theorem remark58_degenerate
    {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hBoundary : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    (M : Time → Measure (Row (n+1)))
    (hE : IsStrictChamberEntranceLaw M (degenerateArrayPrimalSemigroup R hBoundary n))
    (P : Measure Ω) (X W LP UP : Time → Ω → HalfArray (n+1))
    (t s : Time) (ht : 0<t)
    (hInit : P.map (X 0) = degenerateArrayGibbsLaw R hBoundary (by omega) (M t))
    (hRef : IsReflectedHalfArray P X W LP UP a (degenerateArrayDrift a b)) :
    P.map (X s) = degenerateArrayGibbsLaw R hBoundary (by omega) (M (t+s)) := by
  obtain ⟨hProb,_hSupport,hConsistency⟩ := hE t ht
  letI : IsProbabilityMeasure P := hRef.1
  letI : IsProbabilityMeasure (M t) := hProb
  have h := (degenerateArray_physical_supplied_gibbs_law n R hBoundary hYW hYWD
    P X W LP UP hRef (M t) hInit).2.2 s
  rw [hConsistency s] at h
  exact h

/-- Remark 5.8 under the full diagonal weak entrance assumption (E),
with its actual point-start limit and entrance consistency. -/
theorem remark58_degenerate_of_diagonalEntrance
    {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hBoundary : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    (M : Time → Measure (Row (n+1))) (xstar : ℝ)
    (hE : IsDiagonalChamberEntranceAt xstar M (degenerateArrayPrimalSemigroup R hBoundary n))
    (P : Measure Ω) (X W LP UP : Time → Ω → HalfArray (n+1))
    (t s : Time) (ht : 0<t)
    (hInit : P.map (X 0) = degenerateArrayGibbsLaw R hBoundary (by omega) (M t))
    (hRef : IsReflectedHalfArray P X W LP UP a (degenerateArrayDrift a b)) :
    P.map (X s) = degenerateArrayGibbsLaw R hBoundary (by omega) (M (t+s)) :=
  remark58_degenerate n R hBoundary hYW hYWD M hE.entrance P X W LP UP t s ht hInit hRef

/-- An explicit probability-density limit is sufficient for the same
supplied-dynamics conclusion. This is a receiving theorem for an actual
limit, and does not assume general endpoint derivative regularity. -/
theorem remark58_degenerate_of_density_limit
    {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hBoundary : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    (x₀ : Row (n+1)) [NeBot (𝓝[positiveChamber (n+1)] x₀)]
    (M : Time → Measure (Row (n+1))) (g : Time → Row (n+1) → ℝ)
    (hProb : ∀ t : Time, 0<t → IsProbabilityMeasure (M t))
    (hDensity : ∀ t : Time, 0<t → HasDensityOn (M t) volume (positiveChamber (n+1)) (g t))
    (hlim : ∀ t : Time, 0<t → ∀ᵐ y ∂(volume : Measure (Row (n+1))).restrict (positiveChamber (n+1)),
      Tendsto (fun x => degenerateArrayPrimalDensity R n t x y)
        (𝓝[positiveChamber (n+1)] x₀) (𝓝 (g t y)))
    (P : Measure Ω) (X W LP UP : Time → Ω → HalfArray (n+1))
    (t s : Time) (ht : 0<t)
    (hInit : P.map (X 0) = degenerateArrayGibbsLaw R hBoundary (by omega) (M t))
    (hRef : IsReflectedHalfArray P X W LP UP a (degenerateArrayDrift a b)) :
    P.map (X s) = degenerateArrayGibbsLaw R hBoundary (by omega) (M (t+s)) :=
  remark58_degenerate n R hBoundary hYW hYWD M
    (strictChamberEntrance_of_density_limit x₀ (degenerateArrayPrimalSemigroup R hBoundary n)
      (degenerateArrayPrimalDensity R n) (degenerateArrayPrimalSemigroup_hasInteriorDensity R hBoundary n)
      M g hProb hDensity hlim) P X W LP UP t s ht hInit hRef

end MatrixBMDrift
