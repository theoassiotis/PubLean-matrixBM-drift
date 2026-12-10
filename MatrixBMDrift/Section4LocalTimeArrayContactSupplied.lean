module
public import MatrixBMDrift.Section4LocalTimeArrayContactInduction

/-! Neighboring-regulator nullity on the original supplied array, from its
original initialization and coefficient assumptions. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- Only the finitely supplied rates are needed for the local-time coefficient
continuity and positivity conclusions. -/
lemma DiffusionFamily.HasSmoothCoefficients.localTimeArray_coefficients_of_rates
    {D : DiffusionFamily} (hcoef : D.HasSmoothCoefficients) (hI : D.interval=Ioi 0)
    {n : ℕ} (rate : Row n) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) :
    ContinuousOn D.a (Ioi 0) ∧
      (∀ k : Level n, ContinuousOn (levelDrift D.a D.b D.eigenfunction rate k) (Ioi 0)) ∧
      ∀ z > 0, 0 ≤ D.a z := by
  refine ⟨hI ▸ hcoef.2.1.continuousOn, ?_, ?_⟩
  · intro k
    unfold levelDrift
    split_ifs with hk hp
    · exact hI ▸ (hcoef.wideDrift_contDiffOn (hrD ⟨_,hk⟩) (hr0 ⟨_,hk⟩)).continuousOn
    · exact hI ▸ (hcoef.dualWideDrift_contDiffOn (hrD ⟨_,hk⟩) (hr0 ⟨_,hk⟩)).continuousOn
    · exact continuousOn_const
  · intro z hz
    exact (hcoef.2.2.2 z (hI ▸ hz)).le

/-- The full receiving-regulator null induction follows from the original
supplied SDE and initial Gibbs law. No evolved marginal, cutoff, curvature
limit, or regulator-null hypothesis is assumed. -/
theorem IsReflectedHalfArray.gibbs_regulators_ae_higher_contact_null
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
    (j k : Particle n) (hjk : j.1.val < k.1.val) (T : Time) :
    ∀ᵐ ω ∂P,
      ((localTimeArrayRegulator L j ω).measure.restrict (Icc 0 T))
        {t | X t ω j.1 j.2=X t ω k.1 k.2}=0 ∧
      ((localTimeArrayRegulator U j ω).measure.restrict (Icc 0 T))
        {t | X t ω j.1 j.2=X t ω k.1 k.2}=0 := by
  obtain ⟨Qtop,Q,hMarkov,hDensity,hRows,hEvolution⟩ :=
    section4General_supplied_array_law_of_rate hn D hI hcoef hzero hentrance rate hrate hr0 hrD
      hYW dualP hdual P X W L U hRef M hM hLaw
  obtain ⟨ha,hb,ha0⟩ := hcoef.localTimeArray_coefficients_of_rates hI rate hr0 hrD
  have hM' (t : Time) : IsProbabilityMeasure (M.bind (Qtop.kernel t)) := by
    let := Qtop.isMarkov t
    infer_instance
  exact hRef.regulators_ae_higher_contact_null hn D hI hcoef hzero hentrance rate hrate hr0 hrD
    ha hb ha0 (fun t => M.bind (Qtop.kernel t)) hM' hEvolution j k hjk T

end MatrixBMDrift
