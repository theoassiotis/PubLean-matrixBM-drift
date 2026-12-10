module

public import MatrixBMDrift.Section5RightEdgePaths

/-! The §5.3 Gibbs initialization and Proposition 5.10 path comparison.
The actual top-row Markov law is supplied by Proposition 4.17's interface;
all initial-marginal and right-edge identifications below are proved. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace MatrixBMDrift

/-- Initialization of the actual edge is the pushforward by the paper's
literal right-edge map, for any given measurable initial array law. -/
theorem section5RightEdge_initial_map {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {X₀ : Ω → HalfArray n} (hX₀ : Measurable X₀)
    {μ : Measure (HalfArray n)} (hInit : P.map X₀ = μ) :
    P.map (fun ω => section5RightEdge (X₀ ω)) = μ.map section5RightEdge := by
  rw [show (fun ω => section5RightEdge (X₀ ω)) = section5RightEdge ∘ X₀ from rfl,
    ← Measure.map_map measurable_section5RightEdge hX₀, hInit]

/-- The actual Gibbs-initialized top row has precisely the mixing law `M`.
This proves the common-initial-law input to the §5.3 path comparison. -/
theorem section5RightEdge_gibbs_top_initial {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : 0 < n) (D : DiffusionFamily) (hI : D.interval = Ioi 0)
    (hcoef : D.HasSmoothCoefficients) (hzero : D.IsAdmissibleAt 0)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hr : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (M : Measure (Row n)) (hM : M (positiveChamber n)ᶜ = 0)
    {P : Measure Ω} {X₀ : Ω → HalfArray n} (hX₀ : Measurable X₀)
    (hInit : P.map X₀ = gibbsLaw hn D.a D.b D.eigenfunction rate M) :
    P.map (fun ω => topRow hn (X₀ ω)) = M := by
  rw [show (fun ω => topRow hn (X₀ ω)) = topRow hn ∘ X₀ from rfl,
    ← Measure.map_map (measurable_topRow hn) hX₀, hInit]
  exact gibbsLaw_top_marginal hn D hI hcoef hzero hentrance rate hr hr0 hrD M hM

/-- Proposition 5.10's full evaluation-path comparison for the actual
Gibbs-initialized array, using the common top Markov semigroup from
Proposition 4.17. The selected drivers and equation (48) are exactly those
proved in `section5RightEdge_drivers` and `section5RightEdge_equation48`. -/
theorem section5RightEdge_proposition510 {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {n : ℕ}
    (hn : 0 < n) (D : DiffusionFamily) (hI : D.interval = Ioi 0)
    (hcoef : D.HasSmoothCoefficients) (hzero : D.IsAdmissibleAt 0)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hr : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (M : Measure (Row n)) (hM : M (positiveChamber n)ᶜ = 0)
    {P : Measure Ω} {R : Measure Ξ} {X W Kplus Kminus : Time → Ω → HalfArray n}
    {Y : Time → Ξ → Row n} {Q : MarkovSemigroup (Row n)}
    (hRef : IsReflectedHalfArray P X W Kplus Kminus D.a
      (levelDrift D.a D.b D.eigenfunction rate))
    (hInit : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction rate M)
    (hTop : HasMarkovLaw P (fun t ω => topRow hn (X t ω)) Q)
    (hComparison : HasMarkovLaw R Y Q) (hYInit : R.map (Y 0) = M) :
    P.map (fun ω => section5RightEdge (X 0 ω)) =
      (gibbsLaw hn D.a D.b D.eigenfunction rate M).map section5RightEdge ∧
    P.map (fun ω t => section5RightEdge (X t ω) (topLevel hn)) =
      R.map (fun ω t => section5RowMaximum hn (Y t ω)) := by
  have hX₀ := hRef.2.2.1
  refine ⟨section5RightEdge_initial_map hX₀ hInit, ?_⟩
  have hTopInit := section5RightEdge_gibbs_top_initial hn D hI hcoef hzero hentrance
    rate hr hr0 hrD M hM hX₀ hInit
  exact section5RightEdge_final_maximum_pathLaw_of_reflected hn hRef hTop hComparison
    (hTopInit.trans hYInit.symm)

end MatrixBMDrift
