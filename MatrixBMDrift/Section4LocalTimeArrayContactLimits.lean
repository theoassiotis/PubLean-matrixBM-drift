module
public import MatrixBMDrift.Section4LocalTimeArrayContactSupplied

/-! Unconditional actual own-gap curvature limits, after completing the
neighboring-regulator induction. Includes top-row own particles. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.LinearTraceOccupation
namespace MatrixBMDrift

/-- With proved Gibbs marginals, the lower-wall limit has no separate contact
avoidance or receiving-regulator-null input. The own particle may be top. -/
theorem IsReflectedHalfArray.lower_gap_half_curvature_tendsto_of_gibbs_marginals
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (D : DiffusionFamily)
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    {X W L U : Time → Ω → HalfArray n} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U D.a b)
    (ha : ContinuousOn D.a (Ioi 0)) (hb : ∀ k, ContinuousOn (b k) (Ioi 0))
    (ha0 : ∀ z > 0, 0 ≤ D.a z)
    (M : Time → Measure (Row n)) (hM : ∀ t, IsProbabilityMeasure (M t))
    (hLaw : ∀ t, P.map (X t) = gibbsLaw hn D.a D.b D.eigenfunction rate (M t))
    (i j : Particle n) (hij : i ≠ j)
    (hNeighbor : lowerNeighbor i = some (j.1.val,j.2.val)) (T : Time) :
    TendstoInMeasure P (fun (m : ℕ) ω => (1/2:ℝ)*curvatureIntegral
      (fun t ω => X t ω i.1 i.2-X t ω j.1 j.2)
      (fun t ω => 2*D.a (X t ω i.1 i.2)+2*D.a (X t ω j.1 j.2))
      (fun _ => T) (1/(m+1:ℝ)) ω) atTop (fun ω => L T ω i.1 i.2) := by
  obtain ⟨p,hp,hlt⟩ := lowerNeighbor_particle_exists i (j.1.val,j.2.val) hNeighbor
  have hlevel : j.1.val < i.1.val := by
    have hh := congrArg Prod.fst hp
    dsimp only at hh
    omega
  have hj : j.1.val < (topLevel hn).val := by
    have hi := i.1.isLt
    dsimp only [topLevel]
    omega
  have hXm (t : Time) : Measurable (X t) :=
    (hRef.2.2.2.2.2.2.1 t).1.mono
      (sup_le (naturalPast_le W hRef.2.1 t) hRef.2.2.1.comap_le) le_rfl
  apply hRef.lower_gap_half_curvature_tendsto ha hb ha0 i j hij hNeighbor
  · intro t _
    exact (gibbsArray_fixedTime_scalar_ne hn D hI hcoef hzero hentrance rate hrate hr0 hrD
      X hXm M hLaw j i hij.symm hj t).mono (fun _ h => h.symm)
  · simpa only [eq_comm] using hRef.regulators_ae_higher_contact_null hn D hI hcoef hzero hentrance
      rate hrate hr0 hrD ha hb ha0 M hM hLaw j i hlevel T

/-- With proved Gibbs marginals, the upper-wall limit has no separate contact
avoidance or receiving-regulator-null input. The own particle may be top. -/
theorem IsReflectedHalfArray.upper_gap_half_curvature_tendsto_of_gibbs_marginals
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (D : DiffusionFamily)
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    {X W L U : Time → Ω → HalfArray n} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U D.a b)
    (ha : ContinuousOn D.a (Ioi 0)) (hb : ∀ k, ContinuousOn (b k) (Ioi 0))
    (ha0 : ∀ z > 0, 0 ≤ D.a z)
    (M : Time → Measure (Row n)) (hM : ∀ t, IsProbabilityMeasure (M t))
    (hLaw : ∀ t, P.map (X t) = gibbsLaw hn D.a D.b D.eigenfunction rate (M t))
    (i j : Particle n) (hij : i ≠ j)
    (hNeighbor : upperNeighbor i = some (j.1.val,j.2.val)) (T : Time) :
    TendstoInMeasure P (fun (m : ℕ) ω => (1/2:ℝ)*curvatureIntegral
      (fun t ω => X t ω j.1 j.2-X t ω i.1 i.2)
      (fun t ω => 2*D.a (X t ω j.1 j.2)+2*D.a (X t ω i.1 i.2))
      (fun _ => T) (1/(m+1:ℝ)) ω) atTop (fun ω => U T ω i.1 i.2) := by
  obtain ⟨p,hp,hlt⟩ := upperNeighbor_particle_exists i (j.1.val,j.2.val) hNeighbor
  have hlevel : j.1.val < i.1.val := by
    have hh := congrArg Prod.fst hp
    dsimp only at hh
    omega
  have hj : j.1.val < (topLevel hn).val := by
    have hi := i.1.isLt
    dsimp only [topLevel]
    omega
  have hXm (t : Time) : Measurable (X t) :=
    (hRef.2.2.2.2.2.2.1 t).1.mono
      (sup_le (naturalPast_le W hRef.2.1 t) hRef.2.2.1.comap_le) le_rfl
  apply hRef.upper_gap_half_curvature_tendsto ha hb ha0 i j hij hNeighbor
  · intro t _
    exact (gibbsArray_fixedTime_scalar_ne hn D hI hcoef hzero hentrance rate hrate hr0 hrD
      X hXm M hLaw j i hij.symm hj t).mono (fun _ h => h.symm)
  · simpa only [eq_comm] using hRef.regulators_ae_higher_contact_null hn D hI hcoef hzero hentrance
      rate hrate hr0 hrD ha hb ha0 M hM hLaw j i hlevel T

/-- The actual lower regulator is the half-curvature limit under the original
initial Gibbs law, at every valid level including the top row. -/
theorem IsReflectedHalfArray.gibbs_lower_gap_half_curvature_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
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
    (hNeighbor : lowerNeighbor i = some (j.1.val,j.2.val)) (T : Time) :
    TendstoInMeasure P (fun (m : ℕ) ω => (1/2:ℝ)*curvatureIntegral
      (fun t ω => X t ω i.1 i.2-X t ω j.1 j.2)
      (fun t ω => 2*D.a (X t ω i.1 i.2)+2*D.a (X t ω j.1 j.2))
      (fun _ => T) (1/(m+1:ℝ)) ω) atTop (fun ω => L T ω i.1 i.2) := by
  obtain ⟨Qtop,Q,hMarkov,hDensity,hRows,hEvolution⟩ :=
    section4General_supplied_array_law_of_rate hn D hI hcoef hzero hentrance rate hrate hr0 hrD
      hYW dualP hdual P X W L U hRef M hM hLaw
  obtain ⟨ha,hb,ha0⟩ := hcoef.localTimeArray_coefficients_of_rates hI rate hr0 hrD
  have hM' (t : Time) : IsProbabilityMeasure (M.bind (Qtop.kernel t)) := by
    let := Qtop.isMarkov t
    infer_instance
  exact hRef.lower_gap_half_curvature_tendsto_of_gibbs_marginals hn D hI hcoef hzero hentrance
    rate hrate hr0 hrD ha hb ha0 (fun t => M.bind (Qtop.kernel t)) hM' hEvolution
    i j hij hNeighbor T

/-- The actual upper regulator is the half-curvature limit under the original
initial Gibbs law, at every valid level including the top row. -/
theorem IsReflectedHalfArray.gibbs_upper_gap_half_curvature_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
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
    (hNeighbor : upperNeighbor i = some (j.1.val,j.2.val)) (T : Time) :
    TendstoInMeasure P (fun (m : ℕ) ω => (1/2:ℝ)*curvatureIntegral
      (fun t ω => X t ω j.1 j.2-X t ω i.1 i.2)
      (fun t ω => 2*D.a (X t ω j.1 j.2)+2*D.a (X t ω i.1 i.2))
      (fun _ => T) (1/(m+1:ℝ)) ω) atTop (fun ω => U T ω i.1 i.2) := by
  obtain ⟨Qtop,Q,hMarkov,hDensity,hRows,hEvolution⟩ :=
    section4General_supplied_array_law_of_rate hn D hI hcoef hzero hentrance rate hrate hr0 hrD
      hYW dualP hdual P X W L U hRef M hM hLaw
  obtain ⟨ha,hb,ha0⟩ := hcoef.localTimeArray_coefficients_of_rates hI rate hr0 hrD
  have hM' (t : Time) : IsProbabilityMeasure (M.bind (Qtop.kernel t)) := by
    let := Qtop.isMarkov t
    infer_instance
  exact hRef.upper_gap_half_curvature_tendsto_of_gibbs_marginals hn D hI hcoef hzero hentrance
    rate hrate hr0 hrD ha hb ha0 (fun t => M.bind (Qtop.kernel t)) hM' hEvolution
    i j hij hNeighbor T

end MatrixBMDrift
