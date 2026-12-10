module
public import MatrixBMDrift.Section5BesqArrayOriginPushSupplied
public import MatrixBMDrift.BesqTheorem17

/-! Separate compact push estimates for the literal supplied BESQ array. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- The actual lower BESQ push has finite compactly weighted expected mass.
The constant is uniform in the time horizon. -/
theorem IsReflectedHalfArray.besq_gibbs_lower_compact_push_expectation
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    {P : Measure Ω} [IsProbabilityMeasure P] {X W L U : Time → Ω → HalfArray n}
    (hRef : IsReflectedHalfArray P X W L U (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hInitial : P.map (X 0) = gibbsLaw hn (fun z => 2*z) (fun _ => δ)
      (besselPhi (δ/2-1)) (fun i => μ.val i/2) M)
    (i j : Particle n) (hij : i ≠ j)
    (hNeighbor : lowerNeighbor i = some (j.1.val,j.2.val)) (m : ℕ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ T : Time,
      (∫⁻ ω, ENNReal.ofReal (∫ t in Icc 0 T, arrayContactCutoff m (X t ω)
        ∂(localTimeArrayRegulator L i ω).measure) ∂P) ≤ A*ENNReal.ofReal (T:ℝ) := by
  obtain ⟨Q,hTop0,hTop,hQ,hEvolution⟩ := wideBesq_supplied_top_evolved_gibbs
    hn δ μ hδ hμ M P X W L U inferInstance hM hInitial hRef
  obtain ⟨D,hI,ha,hb,hp,hψ,hD⟩ := exists_besq_admissibleInteriorDiffusionFamily δ hδ
  let rate : Row n := fun i => μ.val i/2
  have hr : StrictMono rate := hμ.div_const (by norm_num)
  have hr0 (i : Fin n) : 0 ≤ rate i := div_nonneg (μ.property.1 i) (by norm_num)
  have hrD (i : Fin n) : D.IsAdmissibleAt (rate i) := hD.2 _ (hr0 i)
  have hν : 0 ≤ δ/2-1 := by linarith
  have hentrance : EntranceZeroNaturalInfinity D.a D.b := by
    rw [ha,hb,show δ=2*((δ/2-1)+1) by ring]
    exact entranceZeroNaturalInfinity_bessel hν
  have hRefD : IsReflectedHalfArray P X W L U D.a (levelDrift D.a D.b D.eigenfunction rate) := by
    rw [ha,hb,hψ]
    exact hRef
  obtain ⟨_,hbc,_⟩ := hD.1.localTimeArray_coefficients_of_rates hI rate hr0 hrD
  have hM' (t : Time) : IsProbabilityMeasure (M.bind (Q.kernel t)) := by
    let := Q.isMarkov t
    infer_instance
  have hLawD (t : Time) : P.map (X t) = gibbsLaw hn D.a D.b D.eigenfunction rate (M.bind (Q.kernel t)) := by
    rw [ha,hb,hψ]
    exact hEvolution t
  exact hRefD.besq_lower_compact_push_expectation hn D hI hD.1 (hD.2 0 le_rfl)
    hentrance rate hr hr0 hrD ha hbc (fun t => M.bind (Q.kernel t)) hM' hLawD i j hij hNeighbor m

/-- The actual upper BESQ push has finite compactly weighted expected mass.
The constant is uniform in the time horizon. -/
theorem IsReflectedHalfArray.besq_gibbs_upper_compact_push_expectation
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    {P : Measure Ω} [IsProbabilityMeasure P] {X W L U : Time → Ω → HalfArray n}
    (hRef : IsReflectedHalfArray P X W L U (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hInitial : P.map (X 0) = gibbsLaw hn (fun z => 2*z) (fun _ => δ)
      (besselPhi (δ/2-1)) (fun i => μ.val i/2) M)
    (i j : Particle n) (hij : i ≠ j)
    (hNeighbor : upperNeighbor i = some (j.1.val,j.2.val)) (m : ℕ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ T : Time,
      (∫⁻ ω, ENNReal.ofReal (∫ t in Icc 0 T, arrayContactCutoff m (X t ω)
        ∂(localTimeArrayRegulator U i ω).measure) ∂P) ≤ A*ENNReal.ofReal (T:ℝ) := by
  obtain ⟨Q,hTop0,hTop,hQ,hEvolution⟩ := wideBesq_supplied_top_evolved_gibbs
    hn δ μ hδ hμ M P X W L U inferInstance hM hInitial hRef
  obtain ⟨D,hI,ha,hb,hp,hψ,hD⟩ := exists_besq_admissibleInteriorDiffusionFamily δ hδ
  let rate : Row n := fun i => μ.val i/2
  have hr : StrictMono rate := hμ.div_const (by norm_num)
  have hr0 (i : Fin n) : 0 ≤ rate i := div_nonneg (μ.property.1 i) (by norm_num)
  have hrD (i : Fin n) : D.IsAdmissibleAt (rate i) := hD.2 _ (hr0 i)
  have hν : 0 ≤ δ/2-1 := by linarith
  have hentrance : EntranceZeroNaturalInfinity D.a D.b := by
    rw [ha,hb,show δ=2*((δ/2-1)+1) by ring]
    exact entranceZeroNaturalInfinity_bessel hν
  have hRefD : IsReflectedHalfArray P X W L U D.a (levelDrift D.a D.b D.eigenfunction rate) := by
    rw [ha,hb,hψ]
    exact hRef
  obtain ⟨_,hbc,_⟩ := hD.1.localTimeArray_coefficients_of_rates hI rate hr0 hrD
  have hM' (t : Time) : IsProbabilityMeasure (M.bind (Q.kernel t)) := by
    let := Q.isMarkov t
    infer_instance
  have hLawD (t : Time) : P.map (X t) = gibbsLaw hn D.a D.b D.eigenfunction rate (M.bind (Q.kernel t)) := by
    rw [ha,hb,hψ]
    exact hEvolution t
  exact hRefD.besq_upper_compact_push_expectation hn D hI hD.1 (hD.2 0 le_rfl)
    hentrance rate hr hr0 hrD ha hbc (fun t => M.bind (Q.kernel t)) hM' hLawD i j hij hNeighbor m

end MatrixBMDrift
