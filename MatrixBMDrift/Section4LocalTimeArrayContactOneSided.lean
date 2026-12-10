module
public import MatrixBMDrift.Section4LocalTimeArrayContactResidual
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Explicit right-sided smooth occupation convention. These statements
identify the normalized occupation limit, without assuming a general Tanaka API. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.LinearTraceOccupation
namespace MatrixBMDrift

/-- The smooth square-root curvature, supported on the positive side.
Its positive-side mass tends to one on every fixed interval `(0,A)`, `A>0`. -/
def rightOccupationKernel (ε z : ℝ) : ℝ := if 0 < z then softAbsoluteCurvature ε z else 0
lemma rightOccupationKernel_nonneg (ε z : ℝ) : 0 ≤ rightOccupationKernel ε z := by
  unfold rightOccupationKernel
  split_ifs <;> first | exact softAbsoluteCurvature_nonneg _ _ | exact le_rfl

/-- Exact mass-one normalization on the positive half-line, at each positive
scale (rather than only an asymptotic normalization). -/
theorem integral_rightOccupationKernel_Ioi (ε : ℝ) (hε : 0 < ε) :
    (∫ z in Ioi (0:ℝ), rightOccupationKernel ε z)=1 := by
  have hlim : Tendsto (softAbsoluteSlope ε) atTop (𝓝 (1:ℝ)) := by
    have hdiv : Tendsto (fun x : ℝ => ε/x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hb := (tendsto_const_nhds.add (hdiv.pow 2) :
      Tendsto (fun x : ℝ => 1+(ε/x)^2) atTop (𝓝 (1+0^2)))
    norm_num only [zero_pow,add_zero] at hb
    have hroot := Real.continuous_sqrt.tendsto (1:ℝ) |>.comp hb
    norm_num only [Real.sqrt_one] at hroot
    have hh : Tendsto (fun x : ℝ => 1 / Real.sqrt (1+(ε/x)^2)) atTop (𝓝 (1/1:ℝ)) :=
      tendsto_const_nhds.div hroot (by norm_num : (1:ℝ) ≠ 0)
    norm_num only [div_one] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have he : 1+(ε/x)^2=(x^2+ε^2)/x^2 := by field_simp
    rw [he,Real.sqrt_div (by positivity : (0:ℝ) ≤ x^2+ε^2),Real.sqrt_sq hx.le]
    unfold softAbsoluteSlope
    field_simp
  have he := integral_Ioi_of_hasDerivAt_of_nonneg'
    (a := (0:ℝ)) (g := softAbsoluteSlope ε) (g' := softAbsoluteCurvature ε)
    (fun x _ => hasDerivAt_softAbsoluteSlope ε x hε)
    (fun x _ => softAbsoluteCurvature_nonneg ε x) hlim
  have hEq : (∫ z in Ioi (0:ℝ), rightOccupationKernel ε z)=
      ∫ z in Ioi (0:ℝ), softAbsoluteCurvature ε z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with z hz
    exact ite_eq_left hz
  rw [hEq,he]
  simp [softAbsoluteSlope]

/-- Positive-side normalization of the actual kernel at the actual scales. -/
theorem rightOccupationKernel_mass_tendsto_one {A : ℝ} (hA : 0 < A) :
    Tendsto (fun n : ℕ => ∫ z in (0:ℝ)..A, rightOccupationKernel (1/(n+1:ℝ)) z)
      atTop (𝓝 1) := by
  have hmass (n : ℕ) : (∫ z in (0:ℝ)..A, rightOccupationKernel (1/(n+1:ℝ)) z) =
      1-halfContactWeight n A := by
    have hε : (0:ℝ) < 1/(n+1:ℝ) := by positivity
    have he : (∫ z in (0:ℝ)..A, rightOccupationKernel (1/(n+1:ℝ)) z) =
        ∫ z in (0:ℝ)..A, softAbsoluteCurvature (1/(n+1:ℝ)) z := by
      rw [intervalIntegral.integral_of_le hA.le,intervalIntegral.integral_of_le hA.le]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with z hz
      exact ite_eq_left hz.1
    rw [he,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ => hasDerivAt_softAbsoluteSlope (1/(n+1:ℝ)) z hε)
      ((continuous_softAbsoluteCurvature _ hε).intervalIntegrable 0 A)]
    simp only [halfContactWeight,softAbsoluteSlope,zero_div]
    ring
  simp_rw [hmass]
  simpa only [sub_zero] using
    (tendsto_const_nhds.sub (halfContactWeight_tendsto_zero_of_pos hA) :
      Tendsto (fun n => 1-halfContactWeight n A) atTop (𝓝 (1-0:ℝ)))

/-- Right-sided bracket occupation on the literal original time interval. -/
def rightSmoothOccupation {Ω : Type*} (Z Q : Time → Ω → ℝ) (T : Time) (ε : ℝ) (ω : Ω) : ℝ :=
  ∫ r in Ioc (0:ℝ) (T:ℝ), rightOccupationKernel ε (Z r.toNNReal ω)*Q r.toNNReal ω

/-- An explicit process-level one-sided occupation convention. The kernel
normalization is fixed above; the limit is required at every deterministic time. -/
def HasRightSmoothOccupationLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z Q ℓ : Time → Ω → ℝ) : Prop :=
  ∀ T : Time, TendstoInMeasure P
    (fun n : ℕ => rightSmoothOccupation Z Q T (1/(n+1:ℝ))) atTop (ℓ T)

/-- The fixed normalized occupation convention determines its process at
every deterministic time, up to almost sure equality. -/
theorem rightSmoothOccupationLimit_ae_unique
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z Q ℓ ℓ' : Time → Ω → ℝ}
    (hℓ : HasRightSmoothOccupationLimit P Z Q ℓ)
    (hℓ' : HasRightSmoothOccupationLimit P Z Q ℓ') (T : Time) : ℓ T =ᵐ[P] ℓ' T :=
  tendstoInMeasure_ae_unique (hℓ T) (hℓ' T)

lemma rightSmoothOccupation_eq_curvature {Ω : Type*}
    (Z Q : Time → Ω → ℝ) (T : Time) (ε : ℝ) (ω : Ω)
    (hNonneg : ∀ t ≤ T, 0 ≤ Z t ω)
    (hOcc : ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), Z r.toNNReal ω ≠ 0) :
    rightSmoothOccupation Z Q T ε ω=curvatureIntegral Z Q (fun _ => T) ε ω := by
  apply integral_congr_ae
  filter_upwards [hOcc,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r ho hr
  have hpos : 0 < Z r.toNNReal ω := lt_of_le_of_ne
    (hNonneg _ (Real.toNNReal_le_iff_le_coe.mpr hr.2)) (Ne.symm ho)
  simp only [rightOccupationKernel,ite_eq_left hpos]

lemma TendstoInMeasure.twice_real {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (h : TendstoInMeasure P f atTop g) :
    TendstoInMeasure P (fun n ω => 2*f n ω) atTop (fun ω => 2*g ω) := by
  rw [tendstoInMeasure_iff_dist] at h ⊢
  intro ε hε
  have hs (n : ℕ) : {ω | ε ≤ dist (2*f n ω) (2*g ω)} =
      {ω | ε/2 ≤ dist (f n ω) (g ω)} := by
    ext ω
    simp only [mem_ofPred_eq,Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    constructor <;> intro hh <;> linarith
  simp_rw [hs]
  exact h (ε/2) (half_pos hε)

/-- A half-curvature limit to the supplied push is exactly a right-sided
occupation limit to twice that push, when the nonnegative gap has zero time occupation. -/
theorem hasRightSmoothOccupationLimit_of_half_curvature
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z Q K : Time → Ω → ℝ)
    (hNonneg : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hOcc : ∀ T : Time, ∀ᵐ ω ∂P,
      ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), Z r.toNNReal ω≠0)
    (hcurv : ∀ T, TendstoInMeasure P
      (fun n : ℕ => fun ω => (1/2:ℝ)*curvatureIntegral Z Q (fun _ => T) (1/(n+1:ℝ)) ω)
      atTop (K T)) :
    HasRightSmoothOccupationLimit P Z Q (fun t ω => 2*K t ω) := by
  intro T
  apply (TendstoInMeasure.twice_real (hcurv T)).congr_left
  intro n
  filter_upwards [hNonneg,hOcc T] with ω hn ho
  rw [rightSmoothOccupation_eq_curvature Z Q T (1/(n+1:ℝ)) ω (fun t _ => hn t) ho]
  ring

/-- Twice the actual lower push satisfies the explicit normalized right-sided
occupation convention on the original supplied basis. -/
theorem IsReflectedHalfArray.gibbs_lower_rightSmoothOccupationLimit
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
    (hNeighbor : lowerNeighbor i=some (j.1.val,j.2.val)) :
    HasRightSmoothOccupationLimit P
      (fun t ω => X t ω i.1 i.2-X t ω j.1 j.2)
      (fun t ω => 2*D.a (X t ω i.1 i.2)+2*D.a (X t ω j.1 j.2))
      (fun t ω => 2*L t ω i.1 i.2) := by
  let Z := fun t ω => X t ω i.1 i.2-X t ω j.1 j.2
  let Q := fun t ω => 2*D.a (X t ω i.1 i.2)+2*D.a (X t ω j.1 j.2)
  have hg := hRef.2.2.2.2.2.2.2.1
  obtain ⟨p,hp,hlt⟩ := lowerNeighbor_particle_exists i (j.1.val,j.2.val) hNeighbor
  have hj : j.1.val < (topLevel hn).val := by
    have hh := congrArg Prod.fst hp
    have hi := i.1.isLt
    dsimp only [topLevel] at *
    omega
  obtain ⟨Qtop,Qrows,hMarkov,hDensity,hRows,hEvolution⟩ :=
    section4General_supplied_array_law_of_rate hn D hI hcoef hzero hentrance rate hrate hr0 hrD
      hYW dualP hdual P X W L U hRef M hM hLaw
  have hXm (t : Time) : Measurable (X t) :=
    (hRef.2.2.2.2.2.2.1 t).1.mono
      (sup_le (naturalPast_le W hRef.2.1 t) hRef.2.2.1.comap_le) le_rfl
  have hZm (t : Time) : StronglyMeasurable (Z t) :=
    ((((measurable_pi_apply i.2).comp
      ((measurable_pi_apply i.1).comp (hXm t))).sub
      ((measurable_pi_apply j.2).comp
        ((measurable_pi_apply j.1).comp (hXm t))))).stronglyMeasurable
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) := by
    filter_upwards [hg] with ω hp
    exact (((continuous_apply i.2).comp
      (continuous_apply i.1)).comp hp.2.1).sub
      (((continuous_apply j.2).comp
        (continuous_apply j.1)).comp hp.2.1)
  have hAvoid : ∀ t > 0, ∀ᵐ ω ∂P, Z t ω≠0 := by
    intro t _
    exact (gibbsArray_fixedTime_scalar_ne hn D hI hcoef hzero hentrance rate hrate hr0 hrD
      X hXm (fun t => M.bind (Qtop.kernel t)) hEvolution j i hij.symm hj t).mono
      (fun ω h => sub_ne_zero.mpr h.symm)
  have hOcc := ae_zero_occupation_of_fixedTime_avoidance Z hZm hZc hAvoid
  apply hasRightSmoothOccupationLimit_of_half_curvature P Z Q
    (fun t ω => L t ω i.1 i.2) _ _
  · intro T
    exact hRef.gibbs_lower_gap_half_curvature_tendsto hn D hI hcoef hzero hentrance rate hrate hr0 hrD
      hYW dualP hdual P X W L U M hM hLaw i j hij hNeighbor T
  · filter_upwards [hg] with ω hp t
    change 0 ≤ X t ω i.1 i.2-X t ω j.1 j.2
    rw [sub_nonneg]
    have hh := (hp.1 t).2 i |>.1 (j.1.val,j.2.val) (by simp [hNeighbor])
    simpa only [arrayAt_particle] using hh
  · intro T
    exact hOcc.mono (fun ω ho => ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self ho)

/-- Twice the actual upper push satisfies the explicit normalized right-sided
occupation convention on the original supplied basis. -/
theorem IsReflectedHalfArray.gibbs_upper_rightSmoothOccupationLimit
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
    (hNeighbor : upperNeighbor i=some (j.1.val,j.2.val)) :
    HasRightSmoothOccupationLimit P
      (fun t ω => X t ω j.1 j.2-X t ω i.1 i.2)
      (fun t ω => 2*D.a (X t ω j.1 j.2)+2*D.a (X t ω i.1 i.2))
      (fun t ω => 2*U t ω i.1 i.2) := by
  let Z := fun t ω => X t ω j.1 j.2-X t ω i.1 i.2
  let Q := fun t ω => 2*D.a (X t ω j.1 j.2)+2*D.a (X t ω i.1 i.2)
  have hg := hRef.2.2.2.2.2.2.2.1
  obtain ⟨p,hp,hlt⟩ := upperNeighbor_particle_exists i (j.1.val,j.2.val) hNeighbor
  have hj : j.1.val < (topLevel hn).val := by
    have hh := congrArg Prod.fst hp
    have hi := i.1.isLt
    dsimp only [topLevel] at *
    omega
  obtain ⟨Qtop,Qrows,hMarkov,hDensity,hRows,hEvolution⟩ :=
    section4General_supplied_array_law_of_rate hn D hI hcoef hzero hentrance rate hrate hr0 hrD
      hYW dualP hdual P X W L U hRef M hM hLaw
  have hXm (t : Time) : Measurable (X t) :=
    (hRef.2.2.2.2.2.2.1 t).1.mono
      (sup_le (naturalPast_le W hRef.2.1 t) hRef.2.2.1.comap_le) le_rfl
  have hZm (t : Time) : StronglyMeasurable (Z t) :=
    ((((measurable_pi_apply j.2).comp
      ((measurable_pi_apply j.1).comp (hXm t))).sub
      ((measurable_pi_apply i.2).comp
        ((measurable_pi_apply i.1).comp (hXm t))))).stronglyMeasurable
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) := by
    filter_upwards [hg] with ω hp
    exact (((continuous_apply j.2).comp
      (continuous_apply j.1)).comp hp.2.1).sub
      (((continuous_apply i.2).comp
        (continuous_apply i.1)).comp hp.2.1)
  have hAvoid : ∀ t > 0, ∀ᵐ ω ∂P, Z t ω≠0 := by
    intro t _
    exact (gibbsArray_fixedTime_scalar_ne hn D hI hcoef hzero hentrance rate hrate hr0 hrD
      X hXm (fun t => M.bind (Qtop.kernel t)) hEvolution j i hij.symm hj t).mono
      (fun ω h => sub_ne_zero.mpr h)
  have hOcc := ae_zero_occupation_of_fixedTime_avoidance Z hZm hZc hAvoid
  apply hasRightSmoothOccupationLimit_of_half_curvature P Z Q
    (fun t ω => U t ω i.1 i.2) _ _
  · intro T
    exact hRef.gibbs_upper_gap_half_curvature_tendsto hn D hI hcoef hzero hentrance rate hrate hr0 hrD
      hYW dualP hdual P X W L U M hM hLaw i j hij hNeighbor T
  · filter_upwards [hg] with ω hp t
    change 0 ≤ X t ω j.1 j.2-X t ω i.1 i.2
    rw [sub_nonneg]
    have hh := (hp.1 t).2 i |>.2 (j.1.val,j.2.val) (by simp [hNeighbor])
    simpa only [arrayAt_particle] using hh
  · intro T
    exact hOcc.mono (fun ω ho => ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self ho)

end MatrixBMDrift
