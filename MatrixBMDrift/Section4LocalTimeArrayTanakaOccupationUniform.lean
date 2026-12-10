module
public import MatrixBMDrift.Section4LocalTimeArrayTanakaUniform

/-! Compact-uniform almost-sure subsequences of the actual normalized
one-sided occupation approximations, for both literal source orientations. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.LinearTraceOccupation
namespace MatrixBMDrift

lemma curvatureIntegral_monotone_horizon {Ω : Type*}
    (Z Q : Time → Ω → ℝ) (ε : ℝ) (hε : 0 < ε) (ω : Ω)
    (hZ : Continuous (fun t => Z t ω)) (hQ : Continuous (fun t => Q t ω))
    (hQpos : ∀ t, 0 ≤ Q t ω) :
    Monotone (fun T => curvatureIntegral Z Q (fun _ => T) ε ω) := by
  intro s t hst
  have h := (actualCurvaturePrimitive Z Q ε hε ω).mono hst
  rw [actualCurvaturePrimitive_apply Z Q ε hε ω hZ hQ hQpos s,
    actualCurvaturePrimitive_apply Z Q ε hε ω hZ hQ hQpos t] at h
  linarith only [h]

lemma ae_rightSmoothOccupation_monotone
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z Q : Time → Ω → ℝ)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hQc : ∀ᵐ ω ∂P, Continuous (fun t => Q t ω))
    (hQpos : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Q t ω)
    (hNonneg : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hOcc : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), Z r.toNNReal ω≠0) :
    ∀ᵐ ω ∂P, ∀ m : ℕ, Monotone (fun T => rightSmoothOccupation Z Q T (1/(m+1:ℝ)) ω) := by
  filter_upwards [hZc,hQc,hQpos,hNonneg,hOcc] with ω hz hq hqp hn ho m
  have heq (T : Time) := rightSmoothOccupation_eq_curvature Z Q T (1/(m+1:ℝ)) ω
    (fun t _ => hn t) (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self ho)
  intro s t hst
  dsimp only
  rw [heq s,heq t]
  exact curvatureIntegral_monotone_horizon Z Q _ (by positivity) ω hz hq hqp hst

lemma ae_leftSmoothOccupation_monotone
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z Q : Time → Ω → ℝ)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hQc : ∀ᵐ ω ∂P, Continuous (fun t => Q t ω))
    (hQpos : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Q t ω)
    (hNonpos : ∀ᵐ ω ∂P, ∀ t, Z t ω ≤ 0)
    (hOcc : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), Z r.toNNReal ω≠0) :
    ∀ᵐ ω ∂P, ∀ m : ℕ, Monotone (fun T => leftSmoothOccupation Z Q T (1/(m+1:ℝ)) ω) := by
  exact ae_rightSmoothOccupation_monotone P (fun t ω => -Z t ω) Q
    (hZc.mono fun _ h => h.neg) hQc hQpos
    (hNonpos.mono fun ω h t => neg_nonneg.mpr (h t))
    (hOcc.mono fun ω h => h.mono (fun r hr => neg_ne_zero.mpr hr))

/-- The right-sided process limit is compact-uniform along a further a.s.
subsequence of every subsequence, rather than only a separate limit at each time. -/
theorem rightSmoothOccupation_uniform_subsequence
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z Q ℓ : Time → Ω → ℝ)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hQc : ∀ᵐ ω ∂P, Continuous (fun t => Q t ω))
    (hQpos : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Q t ω)
    (hNonneg : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hOcc : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), Z r.toNNReal ω≠0)
    (hℓc : ∀ᵐ ω ∂P, Continuous (fun t => ℓ t ω))
    (hlimit : HasRightSmoothOccupationLimit P Z Q ℓ)
    (T : Time) (ns : ℕ → ℕ) (hns : StrictMono ns) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∀ᵐ ω ∂P,
      TendstoUniformlyOn (fun m t => rightSmoothOccupation Z Q t (1/(ns (ms m)+1:ℝ)) ω)
        (fun t => ℓ t ω) atTop (Icc 0 T) :=
  exists_uniform_subsequence_of_cumulative_tendstoInMeasure P
    (fun m t => rightSmoothOccupation Z Q t (1/(m+1:ℝ))) ℓ T
    (ae_rightSmoothOccupation_monotone P Z Q hZc hQc hQpos hNonneg hOcc) hℓc hlimit ns hns

/-- The corresponding compact-uniform statement for the nonpositive literal
upper source gap, with its normalized left-sided occupation convention. -/
theorem leftSmoothOccupation_uniform_subsequence
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z Q ℓ : Time → Ω → ℝ)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hQc : ∀ᵐ ω ∂P, Continuous (fun t => Q t ω))
    (hQpos : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Q t ω)
    (hNonpos : ∀ᵐ ω ∂P, ∀ t, Z t ω ≤ 0)
    (hOcc : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), Z r.toNNReal ω≠0)
    (hℓc : ∀ᵐ ω ∂P, Continuous (fun t => ℓ t ω))
    (hlimit : HasLeftSmoothOccupationLimit P Z Q ℓ)
    (T : Time) (ns : ℕ → ℕ) (hns : StrictMono ns) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∀ᵐ ω ∂P,
      TendstoUniformlyOn (fun m t => leftSmoothOccupation Z Q t (1/(ns (ms m)+1:ℝ)) ω)
        (fun t => ℓ t ω) atTop (Icc 0 T) :=
  exists_uniform_subsequence_of_cumulative_tendstoInMeasure P
    (fun m t => leftSmoothOccupation Z Q t (1/(m+1:ℝ))) ℓ T
    (ae_leftSmoothOccupation_monotone P Z Q hZc hQc hQpos hNonpos hOcc) hℓc hlimit ns hns

lemma IsReflectedHalfArray.sourceQuadratic_continuous_nonneg
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b) (ha : ContinuousOn a (Ioi 0))
    (ha0 : ∀ z > 0, 0 ≤ a z) (i j : Particle n) :
    ∀ᵐ ω ∂P,
      Continuous (fun t => 2*a (X t ω i.1 i.2)+2*a (X t ω j.1 j.2)) ∧
      ∀ t, 0 ≤ 2*a (X t ω i.1 i.2)+2*a (X t ω j.1 j.2) := by
  filter_upwards [hRef.2.2.2.2.2.2.2.1] with ω hp
  have hc (p : Particle n) : Continuous (fun t => a (X t ω p.1 p.2)) :=
    ha.comp_continuous ((continuous_apply p.2).comp ((continuous_apply p.1).comp hp.2.1))
      (fun t => (hp.1 t).1 p.1 |>.1 p.2)
  refine ⟨(continuous_const.mul (hc i)).add (continuous_const.mul (hc j)),fun t => ?_⟩
  exact add_nonneg (mul_nonneg (by norm_num) (ha0 _ ((hp.1 t).1 i.1 |>.1 i.2)))
    (mul_nonneg (by norm_num) (ha0 _ ((hp.1 t).1 j.1 |>.1 j.2)))

/-- Actual normalized right occupation converges compact-uniformly almost
surely along a further subsequence of every subsequence, to twice the
original supplied lower push. -/
theorem IsReflectedHalfArray.gibbs_lower_sourceGap_occupation_uniform_subsequence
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
    (hNeighbor : lowerNeighbor i=some (j.1.val,j.2.val))
    (T : Time) (ns : ℕ → ℕ) (hns : StrictMono ns) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∀ᵐ ω ∂P,
      TendstoUniformlyOn (fun m t => rightSmoothOccupation (arraySourceGap X i j)
        (fun t ω => 2*D.a (X t ω i.1 i.2)+2*D.a (X t ω j.1 j.2))
        t (1/(ns (ms m)+1:ℝ)) ω)
        (fun t => 2*L t ω i.1 i.2) atTop (Icc 0 T) := by
  obtain ⟨ha,hb,ha0⟩ := hcoef.localTimeArray_coefficients_of_rates hI rate hr0 hrD
  have hAvoid := hRef.gibbs_sourceGap_avoid hn D hI hcoef hzero hentrance rate hrate hr0 hrD
    hYW dualP hdual P X W L U M hM hLaw i j hij (Or.inr (lowerNeighbor_below_top hn i j hNeighbor))
  have hOcc := ae_zero_occupation_of_fixedTime_avoidance (arraySourceGap X i j)
    (hRef.arraySourceGap_measurable i j) (hRef.arraySourceGap_continuous i j) hAvoid
  have hLT := hRef.gibbs_lower_sourceGap_localTime hn D hI hcoef hzero hentrance rate hrate hr0 hrD
    hYW dualP hdual P X W L U M hM hLaw i j hij hNeighbor
  have hQ := hRef.sourceQuadratic_continuous_nonneg ha ha0 i j
  apply rightSmoothOccupation_uniform_subsequence P (arraySourceGap X i j) _
    (fun t ω => 2*L t ω i.1 i.2) (hRef.arraySourceGap_continuous i j)
    (hQ.mono fun _ h => h.1) (hQ.mono fun _ h => h.2)
    (hRef.lower_sourceGap_nonneg i j hNeighbor) hOcc
    (hLT.1.mono fun _ h => h.1) _ T ns hns
  exact hLT.2.1

/-- Actual normalized left occupation converges compact-uniformly almost
surely along a further subsequence of every subsequence, to twice the
original supplied upper push. -/
theorem IsReflectedHalfArray.gibbs_upper_sourceGap_occupation_uniform_subsequence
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
    (hNeighbor : upperNeighbor i=some (j.1.val,j.2.val))
    (T : Time) (ns : ℕ → ℕ) (hns : StrictMono ns) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∀ᵐ ω ∂P,
      TendstoUniformlyOn (fun m t => leftSmoothOccupation (arraySourceGap X i j)
        (fun t ω => 2*D.a (X t ω i.1 i.2)+2*D.a (X t ω j.1 j.2))
        t (1/(ns (ms m)+1:ℝ)) ω)
        (fun t => 2*U t ω i.1 i.2) atTop (Icc 0 T) := by
  obtain ⟨ha,hb,ha0⟩ := hcoef.localTimeArray_coefficients_of_rates hI rate hr0 hrD
  have hAvoid := hRef.gibbs_sourceGap_avoid hn D hI hcoef hzero hentrance rate hrate hr0 hrD
    hYW dualP hdual P X W L U M hM hLaw i j hij (Or.inr (upperNeighbor_below_top hn i j hNeighbor))
  have hOcc := ae_zero_occupation_of_fixedTime_avoidance (arraySourceGap X i j)
    (hRef.arraySourceGap_measurable i j) (hRef.arraySourceGap_continuous i j) hAvoid
  have hLT := hRef.gibbs_upper_sourceGap_localTime hn D hI hcoef hzero hentrance rate hrate hr0 hrD
    hYW dualP hdual P X W L U M hM hLaw i j hij hNeighbor
  have hQ := hRef.sourceQuadratic_continuous_nonneg ha ha0 i j
  apply leftSmoothOccupation_uniform_subsequence P (arraySourceGap X i j) _
    (fun t ω => 2*U t ω i.1 i.2) (hRef.arraySourceGap_continuous i j)
    (hQ.mono fun _ h => h.1) (hQ.mono fun _ h => h.2)
    (hRef.upper_sourceGap_nonpos i j hNeighbor) hOcc
    (hLT.1.mono fun _ h => h.1) _ T ns hns
  exact hLT.2.1

end MatrixBMDrift
