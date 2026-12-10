module
public import MatrixBMDrift.Section4LocalTimeArrayContactOneSided

/-! The literal contact-indicator noise has a genuine zero class in the
predictable L² closure, hence a zero original-basis terminal Itô integral. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- Zero fixed-time contact occupation makes the literal discontinuous
contact-noise horizon integrand zero in product measure. The noise itself
requires no boundedness because it is carried by a product-null set. -/
theorem horizonContactIntegrand_ae_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z H : Time → Ω → ℝ) (T : Time)
    (hZm : ∀ t, StronglyMeasurable (Z t))
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hAvoid : ∀ t > 0, ∀ᵐ ω ∂P, Z t ω≠0) :
    horizonIntegrand (fun t ω => if Z t ω=0 then H t ω else 0) T =ᵐ[volume.prod P] 0 := by
  classical
  obtain ⟨F,hFm,hFfull,hFc⟩ := exists_measurable_full_set hZc
  let Y := fun t ω => F.piecewise (Z t) (fun _ => 0) ω
  have hYc (ω : Ω) : Continuous (fun t => Y t ω) := by
    by_cases hω : ω ∈ F
    · simpa only [Y,piecewise_eq_of_mem F _ _ hω] using hFc ω hω
    · simpa only [Y,piecewise_eq_of_notMem F _ _ hω] using
        (continuous_const : Continuous (fun _ : Time => (0:ℝ)))
  have hYm (t : Time) : StronglyMeasurable (Y t) :=
    (hZm t).piecewise hFm stronglyMeasurable_const
  have hYjoint : Measurable (fun p : ℝ × Ω => Y p.1.toNNReal p.2) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hYc hYm).measurable.comp
      ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hYZ : ∀ᵐ ω ∂P, ∀ t, Y t ω=Z t ω := by
    filter_upwards [hFfull] with ω hω t
    exact piecewise_eq_of_mem F _ _ hω
  have hp : ∀ᵐ p : ℝ × Ω ∂volume.prod P,
      p.1 ∈ Ioc (0:ℝ) (T:ℝ) → Y p.1.toNNReal p.2≠0 := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × Ω =>
      p.1 ∈ Ioc (0:ℝ) (T:ℝ) → Y p.1.toNNReal p.2≠0) ?_).mpr
    · exact ae_of_all _ (fun r => by
        by_cases hr : r ∈ Ioc (0:ℝ) (T:ℝ)
        · filter_upwards [hYZ,hAvoid r.toNNReal (Real.toNNReal_pos.mpr hr.1)] with ω he hn _
          rw [he]
          exact hn
        · exact ae_of_all _ (fun _ h => (hr h).elim))
    · have hA : MeasurableSet {p : ℝ × Ω | p.1 ∈ Ioc (0:ℝ) (T:ℝ)} :=
        measurableSet_Ioc.preimage measurable_fst
      have hC : MeasurableSet {p : ℝ × Ω | Y p.1.toNNReal p.2=0} :=
        measurableSet_eq_fun hYjoint measurable_const
      convert hA.compl.union hC.compl using 1
      ext p
      simp only [mem_union,mem_compl_iff,mem_ofPred_eq]
      tauto
  filter_upwards [hp,(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := P)).ae hYZ]
    with p hp he
  by_cases hw : p ∈ itoTimeWindow T
  · rw [horizonIntegrand,indicator_of_mem hw]
    have hn : Z p.1.toNNReal p.2≠0 := by rw [← he]; exact hp hw
    simp only [ite_eq_right hn,Pi.zero_apply]
  · simp only [horizonIntegrand,indicator_of_notMem hw,Pi.zero_apply]

/-- For a nonnegative gap, a literal positive-side noise integrand has the
same product-L² class as the original noise, because its contact part is zero. -/
theorem horizonPositiveIntegrand_ae_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z H : Time → Ω → ℝ) (T : Time)
    (hZm : ∀ t, StronglyMeasurable (Z t))
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hAvoid : ∀ t > 0, ∀ᵐ ω ∂P, Z t ω≠0)
    (hNonneg : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω) :
    horizonIntegrand (fun t ω => if 0 < Z t ω then H t ω else 0) T =ᵐ[volume.prod P]
      horizonIntegrand H T := by
  filter_upwards [horizonContactIntegrand_ae_zero P Z H T hZm hZc hAvoid,
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := P)).ae hNonneg]
      with p hc hn
  by_cases hw : p ∈ itoTimeWindow T
  · rw [horizonIntegrand,indicator_of_mem hw] at hc ⊢
    rw [horizonIntegrand,indicator_of_mem hw]
    by_cases hz : Z p.1.toNNReal p.2=0
    · simp only [hz,lt_self_iff_false,ite_false,ite_true,Pi.zero_apply] at hc ⊢
      exact hc.symm
    · rw [ite_eq_left (lt_of_le_of_ne (hn _) (Ne.symm hz))]
  · simp only [horizonIntegrand,indicator_of_notMem hw]

/-- Thus any actual predictable-L² representative of the original noise is
also a representative of the literal positive-indicator noise, with exactly
the same original-basis Itô isometry value. -/
theorem predictableL2_represents_positiveIndicator
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration Time mΩ) (Z H : Time → Ω → ℝ) (T : Time)
    (hZm : ∀ t, StronglyMeasurable (Z t))
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hAvoid : ∀ t > 0, ∀ᵐ ω ∂P, Z t ω≠0)
    (hNonneg : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (G : predictableL2Closure ℱ P)
    (hG : (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand H T) :
    (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
      horizonIntegrand (fun t ω => if 0 < Z t ω then H t ω else 0) T :=
  hG.trans (horizonPositiveIntegrand_ae_eq P Z H T hZm hZc hAvoid hNonneg).symm

/-- The literal contact-indicator drift vanishes pathwise, with no time
absolute-continuity assertion made about any regulator. -/
theorem ae_contact_drift_integral_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (Z A : Time → Ω → ℝ) (T : Time)
    (hZm : ∀ t, StronglyMeasurable (Z t))
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hAvoid : ∀ t > 0, ∀ᵐ ω ∂P, Z t ω≠0) :
    ∀ᵐ ω ∂P, (∫ r in Ioc (0:ℝ) (T:ℝ),
      if Z r.toNNReal ω=0 then A r.toNNReal ω else 0)=0 := by
  filter_upwards [ae_zero_occupation_of_fixedTime_avoidance Z hZm hZc hAvoid] with ω ho
  apply integral_eq_zero_of_ae
  exact (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self ho).mono
    (fun r hr => by simp only [ite_eq_right hr,Pi.zero_apply])

/-- A literal contact-indicator noise has an actual predictable-L²
representative on the given original filtered Brownian basis, and its
terminal Itô isometry value is exactly zero. This is an L² equivalence,
not an assumption of continuity of the indicator integrand. -/
theorem exists_contactIndicator_Ito_eq_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Time → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (ℱ : Filtration Time mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (Z H : Time → Ω → ℝ) (T : Time)
    (hZm : ∀ t, StronglyMeasurable (Z t))
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hAvoid : ∀ t > 0, ∀ᵐ ω ∂P, Z t ω≠0) :
    ∃ G : predictableL2Closure ℱ P,
      (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => if Z t ω=0 then H t ω else 0) T ∧
      itoTerminalIsometry hB ℱ hBa hind G=0 := by
  refine ⟨0, ?_, map_zero _⟩
  have hz : (((0 : predictableL2Closure ℱ P).val) : ℝ × Ω → ℝ) =ᵐ[volume.prod P] 0 :=
    Lp.coeFn_zero _ _ _
  exact hz.trans (horizonContactIntegrand_ae_zero P Z H T hZm hZc hAvoid).symm

/-- Literal indicator noise on the actual supplied Brownian filtration.
The lower scalar may be compared with a top particle; no artificial basis,
Brownian driver, density, or local-time process is substituted. -/
theorem IsReflectedHalfArray.gibbs_literal_contact_noise_Ito_eq_zero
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
    (i j : Particle n) (hij : i ≠ j) (hi : i.1.val < (topLevel hn).val)
    (p : Particle n) (T : Time) :
    let ℱ := halfArrayDriverFiltration W (X 0) hRef.2.1 hRef.2.2.1
    ∃ (hBa : StronglyAdapted ℱ (fun t ω => W t ω p.1 p.2))
      (hind : ∀ s t, s ≤ t →
        Indep (MeasurableSpace.comap (fun ω => W t ω p.1 p.2-W s ω p.1 p.2) inferInstance) (ℱ s) P)
      (G : predictableL2Closure ℱ P),
      (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => if X t ω i.1 i.2=X t ω j.1 j.2 then
          Real.sqrt (2*D.a (X t ω p.1 p.2)) else 0) T ∧
      itoTerminalIsometry (hRef.2.2.2.1 p).toIsPreBrownianReal ℱ hBa hind G=0 := by
  let ℱ := halfArrayDriverFiltration W (X 0) hRef.2.1 hRef.2.2.1
  have hBa := halfArrayDriverFiltration_driver_adapted W (X 0) hRef.2.1 hRef.2.2.1 p
  have hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => W t ω p.1 p.2-W s ω p.1 p.2) inferInstance) (ℱ s) P :=
    fun s t hst => halfArrayDriverFiltration_increment_indep W (X 0) hRef.2.1 hRef.2.2.1
      hRef.2.2.2.1 hRef.2.2.2.2.1 hRef.2.2.2.2.2.1 p hst
  obtain ⟨Qtop,Q,hMarkov,hDensity,hRows,hEvolution⟩ :=
    section4General_supplied_array_law_of_rate hn D hI hcoef hzero hentrance rate hrate hr0 hrD
      hYW dualP hdual P X W L U hRef M hM hLaw
  let Z := fun t ω => X t ω i.1 i.2-X t ω j.1 j.2
  have hXm (t : Time) : Measurable (X t) :=
    (hRef.2.2.2.2.2.2.1 t).1.mono
      (sup_le (naturalPast_le W hRef.2.1 t) hRef.2.2.1.comap_le) le_rfl
  have hZm (t : Time) : StronglyMeasurable (Z t) :=
    ((((measurable_pi_apply i.2).comp ((measurable_pi_apply i.1).comp (hXm t))).sub
      ((measurable_pi_apply j.2).comp ((measurable_pi_apply j.1).comp (hXm t))))).stronglyMeasurable
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) := by
    filter_upwards [hRef.2.2.2.2.2.2.2.1] with ω hp
    exact (((continuous_apply i.2).comp (continuous_apply i.1)).comp hp.2.1).sub
      (((continuous_apply j.2).comp (continuous_apply j.1)).comp hp.2.1)
  have hAvoid : ∀ t > 0, ∀ᵐ ω ∂P, Z t ω≠0 := by
    intro t _
    exact (gibbsArray_fixedTime_scalar_ne hn D hI hcoef hzero hentrance rate hrate hr0 hrD
      X hXm (fun t => M.bind (Qtop.kernel t)) hEvolution i j hij hi t).mono
      (fun ω h => sub_ne_zero.mpr h)
  obtain ⟨G,hG,hGI⟩ := exists_contactIndicator_Ito_eq_zero (hRef.2.2.2.1 p).toIsPreBrownianReal
    ℱ hBa hind Z (fun t ω => Real.sqrt (2*D.a (X t ω p.1 p.2))) T hZm hZc hAvoid
  exact ⟨hBa,hind,G,by simpa only [Z,sub_eq_zero] using hG,hGI⟩

/-- Contact drift vanishing for the literal supplied array under its original
initial Gibbs law, including comparisons with a top particle. -/
theorem IsReflectedHalfArray.gibbs_contact_drift_integral_zero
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
    (i j : Particle n) (hij : i ≠ j) (hi : i.1.val < (topLevel hn).val)
    (A : Time → Ω → ℝ) (T : Time) :
    ∀ᵐ ω ∂P, (∫ r in Ioc (0:ℝ) (T:ℝ),
      if X r.toNNReal ω i.1 i.2=X r.toNNReal ω j.1 j.2 then A r.toNNReal ω else 0)=0 := by
  obtain ⟨Qtop,Q,hMarkov,hDensity,hRows,hEvolution⟩ :=
    section4General_supplied_array_law_of_rate hn D hI hcoef hzero hentrance rate hrate hr0 hrD
      hYW dualP hdual P X W L U hRef M hM hLaw
  let Z := fun t ω => X t ω i.1 i.2-X t ω j.1 j.2
  have hXm (t : Time) : Measurable (X t) :=
    (hRef.2.2.2.2.2.2.1 t).1.mono
      (sup_le (naturalPast_le W hRef.2.1 t) hRef.2.2.1.comap_le) le_rfl
  have hZm (t : Time) : StronglyMeasurable (Z t) :=
    ((((measurable_pi_apply i.2).comp ((measurable_pi_apply i.1).comp (hXm t))).sub
      ((measurable_pi_apply j.2).comp ((measurable_pi_apply j.1).comp (hXm t))))).stronglyMeasurable
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) := by
    filter_upwards [hRef.2.2.2.2.2.2.2.1] with ω hp
    exact (((continuous_apply i.2).comp (continuous_apply i.1)).comp hp.2.1).sub
      (((continuous_apply j.2).comp (continuous_apply j.1)).comp hp.2.1)
  have hAvoid : ∀ t > 0, ∀ᵐ ω ∂P, Z t ω≠0 := by
    intro t _
    exact (gibbsArray_fixedTime_scalar_ne hn D hI hcoef hzero hentrance rate hrate hr0 hrD
      X hXm (fun t => M.bind (Qtop.kernel t)) hEvolution i j hij hi t).mono
      (fun ω h => sub_ne_zero.mpr h)
  simpa only [Z,sub_eq_zero] using ae_contact_drift_integral_zero P Z A T hZm hZc hAvoid

/-- Exact lower-gap contact finite variation: the Lebesgue drift vanishes
and the signed literal Stieltjes contact integral is the own supplied push. -/
theorem IsReflectedHalfArray.gibbs_lower_contact_finiteVariation_residual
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
    (hNeighbor : lowerNeighbor i=some (j.1.val,j.2.val)) (T : Time) :
    let A := fun t ω => levelDrift D.a D.b D.eigenfunction rate i.1 (X t ω i.1 i.2)-levelDrift D.a D.b D.eigenfunction rate j.1 (X t ω j.1 j.2)
    ∀ᵐ ω ∂P,
      (∫ r in Ioc (0:ℝ) (T:ℝ), if X r.toNNReal ω i.1 i.2=X r.toNNReal ω j.1 j.2
        then A r.toNNReal ω else 0) +
      (arrayContactPushIntegral X L i j i T ω - arrayContactPushIntegral X U i j i T ω -
        arrayContactPushIntegral X L i j j T ω + arrayContactPushIntegral X U i j j T ω) = L T ω i.1 i.2 := by
  dsimp only
  let A := fun t ω => levelDrift D.a D.b D.eigenfunction rate i.1 (X t ω i.1 i.2)-levelDrift D.a D.b D.eigenfunction rate j.1 (X t ω j.1 j.2)
  obtain ⟨p,hp,hlt⟩ := lowerNeighbor_particle_exists i (j.1.val,j.2.val) hNeighbor
  have hj : j.1.val < (topLevel hn).val := by
    have hh := congrArg Prod.fst hp
    have hi := i.1.isLt
    dsimp only [topLevel] at *
    omega
  have hd : ∀ᵐ ω ∂P, (∫ r in Ioc (0:ℝ) (T:ℝ),
      if X r.toNNReal ω i.1 i.2=X r.toNNReal ω j.1 j.2 then A r.toNNReal ω else 0)=0 := by
    simpa only [eq_comm] using hRef.gibbs_contact_drift_integral_zero hn D hI hcoef hzero hentrance
      rate hrate hr0 hrD hYW dualP hdual P X W L U M hM hLaw j i hij.symm hj A T
  filter_upwards [hd,hRef.gibbs_lower_contact_signed_push_residual hn D hI hcoef hzero hentrance
    rate hrate hr0 hrD hYW dualP hdual P X W L U M hM hLaw i j hNeighbor T] with ω hd hs
  change (∫ r in Ioc (0:ℝ) (T:ℝ),
      if X r.toNNReal ω i.1 i.2=X r.toNNReal ω j.1 j.2 then A r.toNNReal ω else 0) + _ = _
  rw [hd,zero_add]
  exact hs

/-- Exact upper-gap contact finite variation: the Lebesgue drift vanishes
and the signed literal Stieltjes contact integral is the own supplied push. -/
theorem IsReflectedHalfArray.gibbs_upper_contact_finiteVariation_residual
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
    (hNeighbor : upperNeighbor i=some (j.1.val,j.2.val)) (T : Time) :
    let A := fun t ω => levelDrift D.a D.b D.eigenfunction rate j.1 (X t ω j.1 j.2)-levelDrift D.a D.b D.eigenfunction rate i.1 (X t ω i.1 i.2)
    ∀ᵐ ω ∂P,
      (∫ r in Ioc (0:ℝ) (T:ℝ), if X r.toNNReal ω i.1 i.2=X r.toNNReal ω j.1 j.2
        then A r.toNNReal ω else 0) +
      (arrayContactPushIntegral X U i j i T ω - arrayContactPushIntegral X L i j i T ω +
        arrayContactPushIntegral X L i j j T ω - arrayContactPushIntegral X U i j j T ω) = U T ω i.1 i.2 := by
  dsimp only
  let A := fun t ω => levelDrift D.a D.b D.eigenfunction rate j.1 (X t ω j.1 j.2)-levelDrift D.a D.b D.eigenfunction rate i.1 (X t ω i.1 i.2)
  obtain ⟨p,hp,hlt⟩ := upperNeighbor_particle_exists i (j.1.val,j.2.val) hNeighbor
  have hj : j.1.val < (topLevel hn).val := by
    have hh := congrArg Prod.fst hp
    have hi := i.1.isLt
    dsimp only [topLevel] at *
    omega
  have hd : ∀ᵐ ω ∂P, (∫ r in Ioc (0:ℝ) (T:ℝ),
      if X r.toNNReal ω i.1 i.2=X r.toNNReal ω j.1 j.2 then A r.toNNReal ω else 0)=0 := by
    simpa only [eq_comm] using hRef.gibbs_contact_drift_integral_zero hn D hI hcoef hzero hentrance
      rate hrate hr0 hrD hYW dualP hdual P X W L U M hM hLaw j i hij.symm hj A T
  filter_upwards [hd,hRef.gibbs_upper_contact_signed_push_residual hn D hI hcoef hzero hentrance
    rate hrate hr0 hrD hYW dualP hdual P X W L U M hM hLaw i j hNeighbor T] with ω hd hs
  change (∫ r in Ioc (0:ℝ) (T:ℝ),
      if X r.toNNReal ω i.1 i.2=X r.toNNReal ω j.1 j.2 then A r.toNNReal ω else 0) + _ = _
  rw [hd,zero_add]
  exact hs

end MatrixBMDrift
