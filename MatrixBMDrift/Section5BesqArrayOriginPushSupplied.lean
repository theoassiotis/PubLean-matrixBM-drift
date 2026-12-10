module
public import MatrixBMDrift.Section5BesqArrayOriginPushActual

/-! Compact expected separate BESQ push bounds from original Gibbs initialization. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.LinearTraceOccupation
namespace MatrixBMDrift

theorem IsReflectedHalfArray.gibbs_besq_lower_compact_push_expectation
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hBesq : D.a = fun z => 2*z) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (hYW : ∀ i, let b := wideDrift D.a D.b (D.eigenfunction (rate i))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z))
    (dualP : ℝ → Time → ℝ → ℝ → ℝ)
    (hdual : ∀ i, IsKilledDualDensity D.a
      (wideDrift D.a D.b (D.eigenfunction (rate i))) (dualP (rate i)))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X W L U : Time → Ω → HalfArray n)
    (hRef : IsReflectedHalfArray P X W L U D.a (levelDrift D.a D.b D.eigenfunction rate))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction rate M)
    (i j : Particle n) (hij : i ≠ j)
    (hNeighbor : lowerNeighbor i = some (j.1.val,j.2.val)) (m : ℕ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ T : Time,
      (∫⁻ ω, ENNReal.ofReal (∫ t in Icc 0 T, arrayContactCutoff m (X t ω)
        ∂(localTimeArrayRegulator L i ω).measure) ∂P) ≤ A*ENNReal.ofReal (T:ℝ) := by
  obtain ⟨Qtop,Q,hMarkov,hDensity,hRows,hEvolution⟩ :=
    section4General_supplied_array_law_of_rate hn D hI hcoef hzero hentrance rate hrate hr0 hrD
      hYW dualP hdual P X W L U hRef M hM hLaw
  obtain ⟨ha,hb,ha0⟩ := hcoef.localTimeArray_coefficients_of_rates hI rate hr0 hrD
  have hM' (t : Time) : IsProbabilityMeasure (M.bind (Qtop.kernel t)) := by
    let := Qtop.isMarkov t
    infer_instance
  exact hRef.besq_lower_compact_push_expectation hn D hI hcoef hzero hentrance
    rate hrate hr0 hrD hBesq hb (fun t => M.bind (Qtop.kernel t)) hM' hEvolution i j hij hNeighbor m

theorem IsReflectedHalfArray.gibbs_besq_upper_compact_push_expectation
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hBesq : D.a = fun z => 2*z) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (hYW : ∀ i, let b := wideDrift D.a D.b (D.eigenfunction (rate i))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z))
    (dualP : ℝ → Time → ℝ → ℝ → ℝ)
    (hdual : ∀ i, IsKilledDualDensity D.a
      (wideDrift D.a D.b (D.eigenfunction (rate i))) (dualP (rate i)))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X W L U : Time → Ω → HalfArray n)
    (hRef : IsReflectedHalfArray P X W L U D.a (levelDrift D.a D.b D.eigenfunction rate))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction rate M)
    (i j : Particle n) (hij : i ≠ j)
    (hNeighbor : upperNeighbor i = some (j.1.val,j.2.val)) (m : ℕ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ T : Time,
      (∫⁻ ω, ENNReal.ofReal (∫ t in Icc 0 T, arrayContactCutoff m (X t ω)
        ∂(localTimeArrayRegulator U i ω).measure) ∂P) ≤ A*ENNReal.ofReal (T:ℝ) := by
  obtain ⟨Qtop,Q,hMarkov,hDensity,hRows,hEvolution⟩ :=
    section4General_supplied_array_law_of_rate hn D hI hcoef hzero hentrance rate hrate hr0 hrD
      hYW dualP hdual P X W L U hRef M hM hLaw
  obtain ⟨ha,hb,ha0⟩ := hcoef.localTimeArray_coefficients_of_rates hI rate hr0 hrD
  have hM' (t : Time) : IsProbabilityMeasure (M.bind (Qtop.kernel t)) := by
    let := Qtop.isMarkov t
    infer_instance
  exact hRef.besq_upper_compact_push_expectation hn D hI hcoef hzero hentrance
    rate hrate hr0 hrD hBesq hb (fun t => M.bind (Qtop.kernel t)) hM' hEvolution i j hij hNeighbor m

end MatrixBMDrift
