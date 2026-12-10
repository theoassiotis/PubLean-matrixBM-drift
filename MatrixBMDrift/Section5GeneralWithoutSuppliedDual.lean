module

public import MatrixBMDrift.Section5GeneralEntrance
public import MatrixBMDrift.Section5GeneralRightEdgeConditioned
public import MatrixBMDrift.Section4GeneralKilledDual

/-! Section-5 entrance and right-edge theorems with the actual killed-dual
density family constructed from the original smoothness, entrance, finite
admissibility, and Yamada--Watanabe hypotheses. The original theorem types
are retained; only the supplied dual family and its certificate disappear. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- Proposition 5.7 under (E), with the required killed dual densities
constructed rather than supplied as additional inputs. -/
theorem proposition57_general_of_diagonalEntrance_withoutSuppliedDual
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
  obtain ⟨dualP,hDual⟩ := hcoef.exists_section4GeneralKilledDualDensities
    hI hentrance rate hr0 hrD (fun i => (hYW i).1)
  exact proposition57_general_of_diagonalEntrance hn D rate hI hcoef hzero hentrance
    hr hr0 hrD hYW dualP hDual M Q hQ xstar hE P X W LP UP t s ht hInit hRef

/-- Proposition 5.10 for the actual conditioned independent-path law,
with the killed dual densities constructed from the remaining hypotheses. -/
theorem section5RightEdge_general_conditioned_proposition510_withoutSuppliedDual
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
  obtain ⟨dualP,hDual⟩ := hD.1.exists_section4GeneralKilledDualDensities
    hI hentrance rate hr0 (fun i => hD.2 (rate i) (hr0 i)) (fun i => (hYW i).1)
  exact section5RightEdge_general_conditioned_proposition510 hn D hD hAO hI hentrance
    rate hr hr0 hYW dualP hDual M hM P X W Kplus Kminus hInit hRef

end MatrixBMDrift
