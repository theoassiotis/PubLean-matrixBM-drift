module
public import MatrixBMDrift.Section5BesqArrayOriginPushActual
public import MatrixBMDrift.Section5BesqArrayOriginPushEntrance

/-! Unweighted marginal half-curvature bounds control the actual separate
BESQ pushes on the original probability basis. No spatial cutoff occurs. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.LinearTraceOccupation
namespace MatrixBMDrift

/-- Fatou and genuine time/space Tonelli turn an unweighted marginal cost
bound into a bound on an actual terminal curvature-limit variable. -/
theorem besq_absolute_push_expectation_of_marginal_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (X : Time → Ω → HalfArray n) (hXm : ∀ t, Measurable (X t))
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hCarrier : ∀ᵐ ω ∂P, ∀ t, InHalfArray (X t ω))
    (i j : Particle n) (T : Time) (K : Ω → ℝ)
    (hcurv : TendstoInMeasure P (fun (m : ℕ) ω => (1/2:ℝ)*curvatureIntegral
      (fun t ω => X t ω i.1 i.2-X t ω j.1 j.2)
      (fun t ω => 4*X t ω i.1 i.2+4*X t ω j.1 j.2)
      (fun _ => T) (1/(m+1:ℝ)) ω) atTop K)
    (C : ℝ≥0∞)
    (hbound : ∀ ε : ℝ, 0<ε → ∀ r : Time, r≤T →
      (∫⁻ x, ENNReal.ofReal (besqGapHalfCurvatureCost ε (x i.1 i.2) (x j.1 j.2)) ∂P.map (X r))≤C) :
    (∫⁻ ω, ENNReal.ofReal (K ω) ∂P)≤C*ENNReal.ofReal (T:ℝ) := by
  classical
  let Z := fun t ω => X t ω i.1 i.2-X t ω j.1 j.2
  let Q := fun t ω => 4*X t ω i.1 i.2+4*X t ω j.1 j.2
  have hm (p : Particle n) (t : Time) : Measurable (fun ω => X t ω p.1 p.2) :=
    (measurable_pi_apply p.2).comp ((measurable_pi_apply p.1).comp (hXm t))
  have hc (p : Particle n) : ∀ᵐ ω ∂P, Continuous (fun t => X t ω p.1 p.2) :=
    hXc.mono fun _ h => (continuous_apply p.2).comp ((continuous_apply p.1).comp h)
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) := by
    filter_upwards [hc i,hc j] with ω hi hj
    exact hi.sub hj
  have hQc : ∀ᵐ ω ∂P, Continuous (fun t => Q t ω) := by
    filter_upwards [hc i,hc j] with ω hi hj
    exact (continuous_const.mul hi).add (continuous_const.mul hj)
  have hQpos : ∀ᵐ ω ∂P, ∀ t, 0≤Q t ω := by
    filter_upwards [hCarrier] with ω hx t
    exact add_nonneg (mul_nonneg (by norm_num) (((hx t).1 i.1).1 i.2).le)
      (mul_nonneg (by norm_num) (((hx t).1 j.1).1 j.2).le)
  have hf (m : ℕ) : AEStronglyMeasurable
      (fun ω => (1/2:ℝ)*curvatureIntegral Z Q (fun _ => T) (1/(m+1:ℝ)) ω) P := by
    have hε : 0<(1/(m+1:ℝ)) := by positivity
    apply (actualCurvaturePrimitive_aestronglyMeasurable P Z Q _ hε
      (fun t => ((hm i t).sub (hm j t)).aestronglyMeasurable)
      (fun t => ((measurable_const.mul (hm i t)).add (measurable_const.mul (hm j t))).aestronglyMeasurable)
      hZc hQc hQpos T).congr
    filter_upwards [hZc,hQc,hQpos] with ω hz hq hp
    exact actualCurvaturePrimitive_apply Z Q _ hε ω hz hq hp T
  obtain ⟨G,hG,hfull,hGc⟩ := exists_measurable_full_set hXc
  let Y := fun t ω => G.piecewise (X t) (fun _ => (0:HalfArray n)) ω
  have hYc (ω : Ω) : Continuous (fun t => Y t ω) := by
    by_cases hω : ω∈G
    · simpa only [Y,piecewise_eq_of_mem G _ _ hω] using hGc ω hω
    · simpa only [Y,piecewise_eq_of_notMem G _ _ hω] using
        (continuous_const : Continuous (fun _ : Time => (0:HalfArray n)))
  have hYm (t : Time) : StronglyMeasurable (Y t) :=
    (hXm t).stronglyMeasurable.piecewise hG stronglyMeasurable_const
  have hYjoint := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hYc hYm
  have hYX : ∀ᵐ ω ∂P, ∀ t, Y t ω=X t ω := hfull.mono fun ω hω t => piecewise_eq_of_mem G _ _ hω
  have hAll (m : ℕ) : (∫⁻ ω, ENNReal.ofReal ((1/2:ℝ)*curvatureIntegral Z Q
      (fun _ => T) (1/(m+1:ℝ)) ω) ∂P)≤C*ENNReal.ofReal (T:ℝ) := by
    let ε : ℝ := 1/(m+1:ℝ)
    have hε : 0<ε := by dsimp [ε]; positivity
    let cost := fun x : HalfArray n => ENNReal.ofReal (besqGapHalfCurvatureCost ε (x i.1 i.2) (x j.1 j.2))
    have hci : Continuous (fun x : HalfArray n => x i.1 i.2) :=
      (continuous_apply i.2).comp (continuous_apply i.1)
    have hcj : Continuous (fun x : HalfArray n => x j.1 j.2) :=
      (continuous_apply j.2).comp (continuous_apply j.1)
    have hcostReal : Continuous (fun x : HalfArray n => besqGapHalfCurvatureCost ε (x i.1 i.2) (x j.1 j.2)) := by
      unfold besqGapHalfCurvatureCost
      exact (continuous_const.mul ((continuous_softAbsoluteCurvature ε hε).comp (hci.sub hcj))).mul
        ((continuous_const.mul hci).add (continuous_const.mul hcj))
    have hcost : Measurable cost := hcostReal.measurable.ennreal_ofReal
    have hF : Measurable (fun p : ℝ×Ω => cost (Y p.1.toNNReal p.2)) := hcost.comp
      (hYjoint.measurable.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
    have hMarginal (r : Time) (hr : r≤T) : (∫⁻ ω, cost (Y r ω) ∂P)≤C := by
      calc
        _ = ∫⁻ ω, cost (X r ω) ∂P := lintegral_congr_ae (hYX.mono fun _ h => congrArg cost (h r))
        _ = ∫⁻ x, cost x ∂P.map (X r) := (lintegral_map hcost (hXm r)).symm
        _ ≤ C := hbound ε hε r hr
    have hDom : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)),
        ENNReal.ofReal ((1/2:ℝ)*softAbsoluteCurvature ε (Z r.toNNReal ω)*Q r.toNNReal ω*1)≤
          cost (Y r.toNNReal ω) := by
      filter_upwards [hYX] with ω he
      exact ae_of_all _ fun r => by
        dsimp only [cost,Z,Q]
        rw [he r.toNNReal]
        simp only [mul_one,besqGapHalfCurvatureCost,le_refl]
    have hApprox := lintegral_half_curvature_le_of_domination P Z Q (fun _ _ => 1)
      (fun r ω => cost (Y r.toNNReal ω)) ε T hQpos (ae_of_all _ fun _ _ => zero_le_one) hDom
    simp only [mul_one] at hApprox
    have hTime := lintegral_timeOccupation_le_of_marginal_bound P _ hF T C (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hMarginal r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2))
    exact hApprox.trans hTime

  exact lintegral_ofReal_le_of_tendstoInMeasure P
    (f := fun (m : ℕ) ω => (1/2:ℝ)*curvatureIntegral Z Q (fun _ => T) (1/(m+1:ℝ)) ω)
    (g := K) (C := C*ENNReal.ofReal (T:ℝ)) hf hcurv hAll

theorem IsReflectedHalfArray.besq_lower_absolute_push_expectation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (D : DiffusionFamily)
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    {X W L U : Time → Ω → HalfArray n} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U D.a b)
    (hBesq : D.a = fun z => 2*z)
    (hb : ∀ k, ContinuousOn (b k) (Ioi 0))
    (M : Time → Measure (Row n)) (hM : ∀ t, IsProbabilityMeasure (M t))
    (hLaw : ∀ t, P.map (X t) = gibbsLaw hn D.a D.b D.eigenfunction rate (M t))
    (i j : Particle n) (hij : i ≠ j)
    (hNeighbor : lowerNeighbor i = some (j.1.val,j.2.val)) (T : Time) (C : ℝ≥0∞)
    (hbound : ∀ ε : ℝ, 0<ε → ∀ r : Time, r≤T →
      (∫⁻ x, ENNReal.ofReal (besqGapHalfCurvatureCost ε (x i.1 i.2) (x j.1 j.2)) ∂P.map (X r))≤C) :
    (∫⁻ ω, ENNReal.ofReal (L T ω i.1 i.2) ∂P)≤C*ENNReal.ofReal (T:ℝ) := by
  have hg := hRef.2.2.2.2.2.2.2.1
  have hXm (t : Time) : Measurable (X t) :=
    (hRef.2.2.2.2.2.2.1 t).1.mono
      (sup_le (naturalPast_le W hRef.2.1 t) hRef.2.2.1.comap_le) le_rfl
  have ha : ContinuousOn D.a (Ioi 0) := by rw [hBesq]; fun_prop
  have ha0 : ∀ z>0, 0≤D.a z := by intro z hz; rw [hBesq]; positivity
  have hlimit := hRef.lower_gap_half_curvature_tendsto_of_gibbs_marginals hn D hI hcoef
    hzero hentrance rate hrate hr0 hrD ha hb ha0 M hM hLaw i j hij hNeighbor T
  have he : (fun t ω => 2*D.a (X t ω i.1 i.2)+2*D.a (X t ω j.1 j.2))=
      (fun t ω => 4*X t ω i.1 i.2+4*X t ω j.1 j.2) := by
    funext t ω
    rw [hBesq]
    ring
  rw [he] at hlimit
  exact besq_absolute_push_expectation_of_marginal_bound X hXm (hg.mono fun _ h => h.2.1)
    (hg.mono fun _ h => h.1) i j T (fun ω => L T ω i.1 i.2) hlimit C hbound

theorem IsReflectedHalfArray.besq_upper_absolute_push_expectation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (D : DiffusionFamily)
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    {X W L U : Time → Ω → HalfArray n} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U D.a b)
    (hBesq : D.a = fun z => 2*z)
    (hb : ∀ k, ContinuousOn (b k) (Ioi 0))
    (M : Time → Measure (Row n)) (hM : ∀ t, IsProbabilityMeasure (M t))
    (hLaw : ∀ t, P.map (X t) = gibbsLaw hn D.a D.b D.eigenfunction rate (M t))
    (i j : Particle n) (hij : i ≠ j)
    (hNeighbor : upperNeighbor i = some (j.1.val,j.2.val)) (T : Time) (C : ℝ≥0∞)
    (hbound : ∀ ε : ℝ, 0<ε → ∀ r : Time, r≤T →
      (∫⁻ x, ENNReal.ofReal (besqGapHalfCurvatureCost ε (x i.1 i.2) (x j.1 j.2)) ∂P.map (X r))≤C) :
    (∫⁻ ω, ENNReal.ofReal (U T ω i.1 i.2) ∂P)≤C*ENNReal.ofReal (T:ℝ) := by
  have hg := hRef.2.2.2.2.2.2.2.1
  have hXm (t : Time) : Measurable (X t) :=
    (hRef.2.2.2.2.2.2.1 t).1.mono
      (sup_le (naturalPast_le W hRef.2.1 t) hRef.2.2.1.comap_le) le_rfl
  have ha : ContinuousOn D.a (Ioi 0) := by rw [hBesq]; fun_prop
  have ha0 : ∀ z>0, 0≤D.a z := by intro z hz; rw [hBesq]; positivity
  have hlimit := hRef.upper_gap_half_curvature_tendsto_of_gibbs_marginals hn D hI hcoef
    hzero hentrance rate hrate hr0 hrD ha hb ha0 M hM hLaw i j hij hNeighbor T
  have he : (fun t ω => 2*D.a (X t ω j.1 j.2)+2*D.a (X t ω i.1 i.2))=
      (fun t ω => 4*X t ω j.1 j.2+4*X t ω i.1 i.2) := by
    funext t ω
    rw [hBesq]
    ring
  rw [he] at hlimit
  have hbound' : ∀ ε : ℝ, 0<ε → ∀ r : Time, r≤T →
      (∫⁻ x, ENNReal.ofReal (besqGapHalfCurvatureCost ε (x j.1 j.2) (x i.1 i.2)) ∂P.map (X r))≤C := by
    intro ε hε r hr
    have hs (x y : ℝ) : besqGapHalfCurvatureCost ε y x=besqGapHalfCurvatureCost ε x y := by
      unfold besqGapHalfCurvatureCost softAbsoluteCurvature
      rw [show y-x=-(x-y) by ring]
      simp only [neg_sq]
      ring
    simpa only [hs] using hbound ε hε r hr
  exact besq_absolute_push_expectation_of_marginal_bound X hXm (hg.mono fun _ h => h.2.1)
    (hg.mono fun _ h => h.1) j i T (fun ω => U T ω i.1 i.2) hlimit C hbound'


/-- Direct physical positive-time entrance specialization, with the cost bound
required only on the actual horizon and with no spatial cutoff. -/
theorem IsReflectedHalfArray.besq_entrance_lower_absolute_push_expectation
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    {P : Measure Ω} [IsProbabilityMeasure P] {X W L U : Time → Ω → HalfArray n}
    (hRef : IsReflectedHalfArray P X W L U (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)))
    (s : Time) (hs : 0 < s)
    (hLaw : ∀ r : Time, P.map (X r)=besqZeroEntranceGibbs hn δ μ (s+r))
    (i j : Particle n) (hij : i ≠ j)
    (hNeighbor : lowerNeighbor i = some (j.1.val,j.2.val)) (T : Time) (C : ℝ≥0∞)
    (hbound : ∀ ε : ℝ, 0<ε → ∀ r : Time, r≤T →
      (∫⁻ x, ENNReal.ofReal (besqGapHalfCurvatureCost ε (x i.1 i.2) (x j.1 j.2))
        ∂besqZeroEntranceGibbs hn δ μ (s+r))≤C) :
    (∫⁻ ω, ENNReal.ofReal (L T ω i.1 i.2) ∂P)≤C*ENNReal.ofReal (T:ℝ) := by
  obtain ⟨D,hI,ha,hb,hp,hψ,hD⟩ := exists_besq_admissibleInteriorDiffusionFamily δ hδ
  let rate : Row n := fun i => μ.val i/2
  have hr : StrictMono rate := hμ.div_const (by norm_num)
  have hr0 (i : Fin n) : 0≤rate i := div_nonneg (μ.property.1 i) (by norm_num)
  have hrD (i : Fin n) : D.IsAdmissibleAt (rate i) := hD.2 _ (hr0 i)
  have hν : 0≤δ/2-1 := by linarith
  have hentrance : EntranceZeroNaturalInfinity D.a D.b := by
    rw [ha,hb,show δ=2*((δ/2-1)+1) by ring]
    exact entranceZeroNaturalInfinity_bessel hν
  have hRefD : IsReflectedHalfArray P X W L U D.a (levelDrift D.a D.b D.eigenfunction rate) := by
    rw [ha,hb,hψ]
    exact hRef
  obtain ⟨_,hbc,_⟩ := hD.1.localTimeArray_coefficients_of_rates hI rate hr0 hrD
  let M := fun r : Time => wideBesqZeroEntranceMeasure (δ/2-1) μ (s+r)
  have hM (r : Time) : IsProbabilityMeasure (M r) :=
    isProbabilityMeasure_wideBesqZeroEntranceMeasure hν μ hμ (s+r)
      (add_pos_of_pos_of_nonneg hs (show 0≤r from bot_le))
  have hLawD (r : Time) : P.map (X r)=gibbsLaw hn D.a D.b D.eigenfunction rate (M r) := by
    rw [ha,hb,hψ]
    exact hLaw r
  apply hRefD.besq_lower_absolute_push_expectation hn D hI hD.1 (hD.2 0 le_rfl)
    hentrance rate hr hr0 hrD ha hbc M hM hLawD i j hij hNeighbor T C
  intro ε hε r hrT
  rw [hLaw r]
  exact hbound ε hε r hrT

/-- Direct physical positive-time entrance specialization, with the cost bound
required only on the actual horizon and with no spatial cutoff. -/
theorem IsReflectedHalfArray.besq_entrance_upper_absolute_push_expectation
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    {P : Measure Ω} [IsProbabilityMeasure P] {X W L U : Time → Ω → HalfArray n}
    (hRef : IsReflectedHalfArray P X W L U (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)))
    (s : Time) (hs : 0 < s)
    (hLaw : ∀ r : Time, P.map (X r)=besqZeroEntranceGibbs hn δ μ (s+r))
    (i j : Particle n) (hij : i ≠ j)
    (hNeighbor : upperNeighbor i = some (j.1.val,j.2.val)) (T : Time) (C : ℝ≥0∞)
    (hbound : ∀ ε : ℝ, 0<ε → ∀ r : Time, r≤T →
      (∫⁻ x, ENNReal.ofReal (besqGapHalfCurvatureCost ε (x i.1 i.2) (x j.1 j.2))
        ∂besqZeroEntranceGibbs hn δ μ (s+r))≤C) :
    (∫⁻ ω, ENNReal.ofReal (U T ω i.1 i.2) ∂P)≤C*ENNReal.ofReal (T:ℝ) := by
  obtain ⟨D,hI,ha,hb,hp,hψ,hD⟩ := exists_besq_admissibleInteriorDiffusionFamily δ hδ
  let rate : Row n := fun i => μ.val i/2
  have hr : StrictMono rate := hμ.div_const (by norm_num)
  have hr0 (i : Fin n) : 0≤rate i := div_nonneg (μ.property.1 i) (by norm_num)
  have hrD (i : Fin n) : D.IsAdmissibleAt (rate i) := hD.2 _ (hr0 i)
  have hν : 0≤δ/2-1 := by linarith
  have hentrance : EntranceZeroNaturalInfinity D.a D.b := by
    rw [ha,hb,show δ=2*((δ/2-1)+1) by ring]
    exact entranceZeroNaturalInfinity_bessel hν
  have hRefD : IsReflectedHalfArray P X W L U D.a (levelDrift D.a D.b D.eigenfunction rate) := by
    rw [ha,hb,hψ]
    exact hRef
  obtain ⟨_,hbc,_⟩ := hD.1.localTimeArray_coefficients_of_rates hI rate hr0 hrD
  let M := fun r : Time => wideBesqZeroEntranceMeasure (δ/2-1) μ (s+r)
  have hM (r : Time) : IsProbabilityMeasure (M r) :=
    isProbabilityMeasure_wideBesqZeroEntranceMeasure hν μ hμ (s+r)
      (add_pos_of_pos_of_nonneg hs (show 0≤r from bot_le))
  have hLawD (r : Time) : P.map (X r)=gibbsLaw hn D.a D.b D.eigenfunction rate (M r) := by
    rw [ha,hb,hψ]
    exact hLaw r
  apply hRefD.besq_upper_absolute_push_expectation hn D hI hD.1 (hD.2 0 le_rfl)
    hentrance rate hr hr0 hrD ha hbc M hM hLawD i j hij hNeighbor T C
  intro ε hε r hrT
  rw [hLaw r]
  exact hbound ε hε r hrT

end MatrixBMDrift
