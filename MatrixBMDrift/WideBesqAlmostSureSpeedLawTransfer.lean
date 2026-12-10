module

public import MatrixBMDrift.Section4StrongBesqBottom
public import MatrixBMDrift.WideBesqAlmostSureSpeedSequence
public import MatrixBMDrift.BesqJointFeller
public import MatrixBMDrift.Section5RightEdgePaths

/-! Same-law transfer for continuous-time scalar BESQ speed. The actual
strong reference and arbitrary intrinsic wide-BESQ laws have the same
complete Borel continuous-path law. No speed estimate is assumed or proved
in the law-identification arguments. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
attribute [local instance] constructedScalarMeasure_probability
namespace MatrixBMDrift

/-- The literal Borel continuous-path record of an intrinsic scalar path. -/
def wideBesqContinuousPath (w : RealPath) : C(Time,ℝ) := ⟨w.val,w.property⟩

theorem measurable_wideBesqContinuousPath : Measurable wideBesqContinuousPath :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    (measurable_pi_apply t).comp measurable_subtype_coe

/-- The specified interior density identifies the entire natural Markov
law on every nonnegative start, including its elapsed-time-zero kernel. -/
theorem IsWideBESQ.hasMarkovLaw_canonical {δ rate : ℝ} {L : ℝ → Measure RealPath}
    (h : IsWideBESQ δ rate L) (hδ : 2≤δ) (hr : 0≤rate) {x : ℝ} (hx : 0≤x) :
    HasMarkovLaw (L x) (fun t w => w.val t)
      (wideBesqMarkovSemigroup (δ/2-1) rate (by linarith) hr) := by
  obtain ⟨Q,hQ⟩ := h
  obtain ⟨hStart,hM,_hGenerator,_hDensity⟩ := hQ x hx
  apply hM.congr_kernel_on (I := Ici 0)
  · intro s
    filter_upwards [hStart] with w hw
    by_cases hs : s=0
    · change 0≤w.val s
      simpa only [hs,hw.1] using hx
    · exact (hw.2 s (bot_lt_iff_ne_bot.mpr hs)).le
  · intro t y hy
    rcases eq_or_lt_of_le (show 0≤t from bot_le) with ht | ht
    · subst t
      rw [Q.zero,(wideBesqMarkovSemigroup (δ/2-1) rate (by linarith) hr).zero]
    · rw [((hQ y hy).2.2.2 t ht).2.2,
        (wideBesqMarkovSemigroup_hasDensity (by linarith : 0≤δ/2-1) hr hy t ht).2.2]

/-- Natural Markov law of the actual strong scalar reference. -/
theorem StrongWideBesqBottom.natural_markov
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration Time mΩ} {B : Time → Ω → ℝ} {ζ : Ω → ℝ}
    {ν rate : ℝ} {hν : 0≤ν} {hr : 0≤rate}
    (S : StrongWideBesqBottom P ℱ B ζ hν hr) :
    HasMarkovLaw P S.path (wideBesqMarkovSemigroup ν rate hν hr) :=
  S.markov.mono fun t => iSup_le fun r =>
    ((S.adapted r.val).measurable.mono (ℱ.mono r.property) le_rfl).comap_le

/-- Full Borel continuous-law equality to any deterministic-start strong
reference. Its actual Markov FDDs, rather than one-time marginals, identify
the law. -/
theorem IsWideBESQ.continuousLaw_eq_strongBottom
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration Time mΩ} {B : Time → Ω → ℝ}
    {δ rate x : ℝ} {L : ℝ → Measure RealPath}
    (h : IsWideBESQ δ rate L) (hδ : 2≤δ) (hr : 0≤rate) (hx : 0≤x)
    (S : StrongWideBesqBottom P ℱ B (fun _ => x) (show 0≤δ/2-1 by linarith) hr)
    (F : Ω → C(Time,ℝ)) (hF : Measurable F)
    (hRead : ∀ᵐ ω ∂P, ∀ t, F ω t=S.path t ω) :
    P.map F = (L x).map wideBesqContinuousPath := by
  have hM := h.hasMarkovLaw_canonical hδ hr hx
  letI : IsProbabilityMeasure (L x) := hM.1
  have hStart : ∀ᵐ w ∂L x, w.val 0=x := by
    obtain ⟨Q,hQ⟩ := h
    exact ((hQ x hx).1).mono fun _ hw => hw.1
  have hInit : P.map (S.path 0) = (L x).map (fun w => w.val 0) := by
    rw [S.initial,Measure.map_congr hStart]
    simp
  have hRaw := section5_pathLaw_eq_of_common_markov S.natural_markov hM hInit
  apply section5_continuousPathLaw_eq_of_evaluationLaw hF measurable_wideBesqContinuousPath
  rw [Measure.map_congr (hRead.mono fun _ hw => funext hw)]
  exact hRaw

/-- A checked deterministic-start strong scalar reference on the canonical
Brownian basis. It is available for every strictly positive initial value. -/
def strongWideBesqSpeedReference {ν rate x : ℝ} (hν : 0≤ν) (hr : 0≤rate) (hx : 0<x) :
    StrongWideBesqBottom constructedScalarMeasure constructedScalarFiltration constructedScalarBrownian
      (fun _ => x) hν hr := by
  letI := constructedScalarMeasure_probability
  exact Classical.choice (exists_strongWideBesqBottom constructedScalarBrownian_isBrownianReal
    constructedScalarFiltration constructedScalarBrownian_adapted constructedScalarBrownian_indep_past hν hr
    (fun N _ hN => constructedScalarFiltration_null_initial N hN) (fun _ => x) measurable_const
    (ae_of_all _ fun _ => hx))

/-- The convergence event at all continuous times is Borel in the complete
continuous-path record. Closed evaluation constraints allow every real time. -/
theorem measurableSet_continuous_quadratic_speed (a : ℝ) :
    MeasurableSet {f : C(Time,ℝ) | Tendsto (fun t : Time => f t/(t:ℝ)^2) atTop (𝓝 a)} := by
  have hEq (f : C(Time,ℝ)) :
      Tendsto (fun t : Time => f t/(t:ℝ)^2) atTop (𝓝 a) ↔
        ∀ m : ℕ, ∃ N : ℕ, ∀ t : Time, (N:Time)≤t →
          dist (f t/(t:ℝ)^2) a ≤ 1/((m:ℝ)+1) := by
    rw [Metric.nhds_basis_closedBall_inv_nat_succ.tendsto_right_iff]
    simp only [true_imp_iff,Metric.mem_closedBall]
    constructor
    · intro h m
      obtain ⟨T,hT⟩ := eventually_atTop.mp (h m)
      obtain ⟨N,hN⟩ := exists_nat_ge T
      exact ⟨N,fun t ht => hT t (hN.trans ht)⟩
    · intro h m
      obtain ⟨N,hN⟩ := h m
      exact eventually_atTop.mpr ⟨(N:Time),hN⟩
  simp only [hEq,Set.setOf_forall,Set.setOf_exists]
  apply MeasurableSet.iInter
  intro m
  apply MeasurableSet.iUnion
  intro N
  apply IsClosed.measurableSet
  apply isClosed_iInter
  intro t
  apply isClosed_iInter
  intro _ht
  exact isClosed_le (((continuous_eval_const t).div_const ((t:ℝ)^2)).dist continuous_const) continuous_const

/-- Continuous-time speed transfers from the actual strong reference to
any intrinsic wide-BESQ family with the prescribed generator and densities.
The speed hypothesis here is the sole estimate supplied by the caller. -/
theorem IsWideBESQ.ae_continuous_quadratic_speed_of_strongBottom
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration Time mΩ} {B : Time → Ω → ℝ}
    {δ rate x a : ℝ} {L : ℝ → Measure RealPath}
    (h : IsWideBESQ δ rate L) (hδ : 2≤δ) (hr : 0≤rate) (hx : 0≤x)
    (S : StrongWideBesqBottom P ℱ B (fun _ => x) (show 0≤δ/2-1 by linarith) hr)
    (hSpeed : ∀ᵐ ω ∂P, Tendsto (fun t : Time => S.path t ω/(t:ℝ)^2) atTop (𝓝 a)) :
    ∀ᵐ w ∂L x, Tendsto (fun t : Time => w.val t/(t:ℝ)^2) atTop (𝓝 a) := by
  obtain ⟨F,hF,hRead⟩ := section5_exists_measurable_continuous_version P S.path
    S.natural_markov.2.1 (S.geometry.mono fun _ hw => hw.1)
  have hLaw : IdentDistrib F wideBesqContinuousPath P (L x) :=
    ⟨hF.aemeasurable,measurable_wideBesqContinuousPath.aemeasurable,
      h.continuousLaw_eq_strongBottom hδ hr hx S F hF hRead⟩
  have hFspeed : ∀ᵐ ω ∂P, Tendsto (fun t : Time => F ω t/(t:ℝ)^2) atTop (𝓝 a) := by
    filter_upwards [hSpeed,hRead] with ω hw hr
    simpa only [hr] using hw
  exact hLaw.ae_snd (measurableSet_continuous_quadratic_speed a) hFspeed

/-- The intrinsic integer-time strong law transfers in the reverse
direction to any deterministic-start actual strong reference. -/
theorem StrongWideBesqBottom.ae_integer_quadratic_speed_of_intrinsic
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration Time mΩ} {B : Time → Ω → ℝ}
    {δ rate x : ℝ} {L : ℝ → Measure RealPath}
    (h : IsWideBESQ δ rate L) (hδ : 2≤δ) (hr : 0≤rate) (hx : 0≤x)
    (S : StrongWideBesqBottom P ℱ B (fun _ => x) (show 0≤δ/2-1 by linarith) hr) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => S.path (n:Time) ω/(n:ℝ)^2) atTop (𝓝 (2*rate)) := by
  obtain ⟨F,hF,hRead⟩ := section5_exists_measurable_continuous_version P S.path
    S.natural_markov.2.1 (S.geometry.mono fun _ hw => hw.1)
  have hLaw : IdentDistrib F wideBesqContinuousPath P (L x) :=
    ⟨hF.aemeasurable,measurable_wideBesqContinuousPath.aemeasurable,
      h.continuousLaw_eq_strongBottom hδ hr hx S F hF hRead⟩
  have hMeas : MeasurableSet {f : C(Time,ℝ) |
      Tendsto (fun n : ℕ => f (n:Time)/(n:ℝ)^2) atTop (𝓝 (2*rate))} :=
    measurableSet_tendsto _ (fun n => (ContinuousMap.measurable_eval (n:Time)).div_const _)
  have hSeq := hLaw.symm.ae_snd hMeas (h.ae_tendsto_quadratic_speed_integer hδ hr hx)
  filter_upwards [hSeq,hRead] with ω hw hReadω
  simpa only [hReadω] using hw

open LaguerreGeneral.Internal MatrixBougerol.InitiallyKnownItoReversal MatrixBougerol.CanonicalItoLeftSum

/-- The actual strong scalar satisfies the genuine canonical Ito equation
at every deterministic horizon, by uniqueness of the two in-measure limits
of exactly the same uniform left sums. -/
theorem StrongWideBesqBottom.canonicalIto_fixedTime
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration Time mΩ} {B : Time → Ω → ℝ} {ζ : Ω → ℝ}
    {ν rate : ℝ} {hν : 0≤ν} {hr : 0≤rate}
    (S : StrongWideBesqBottom P ℱ B ζ hν hr)
    (hB : IsBrownianReal B P) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s≤t → Indep
      (MeasurableSpace.comap (fun w => B t w-B s w) inferInstance) (ℱ s) P)
    (T : Time) :
    let K := fun t ω => Real.sqrt (4*S.path t ω)
    let hKa : StronglyAdapted ℱ K := fun t =>
      Real.continuous_sqrt.comp_stronglyMeasurable ((S.adapted t).const_mul 4)
    let hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) :=
      S.geometry.mono fun ω hw => Real.continuous_sqrt.comp (continuous_const.mul hw.1)
    ∀ᵐ ω ∂P, S.path T ω = S.path 0 ω + continuousLocalIto hB ℱ hBa hind K hKa hKc T ω +
      ∫ r in (0:ℝ)..(T:ℝ), wideDrift (fun z => 2*z) (fun _ => 2*(ν+1))
        (besselPhi ν rate) (S.path r.toNNReal ω) := by
  dsimp only
  let K := fun t ω => Real.sqrt (4*S.path t ω)
  have hKa : StronglyAdapted ℱ K := fun t =>
    Real.continuous_sqrt.comp_stronglyMeasurable ((S.adapted t).const_mul 4)
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) :=
    S.geometry.mono fun ω hw => Real.continuous_sqrt.comp (continuous_const.mul hw.1)
  have hSum : TendstoInMeasure P (randomLeftSum B K T) atTop
      (fun ω => S.path T ω-S.path 0 ω-∫ r in (0:ℝ)..(T:ℝ),
        wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν rate) (S.path r.toNNReal ω)) := by
    have h := S.itoSum_tendsto T
    rw [itoSum_eq_randomLeftSum] at h
    convert h using 1
    congr 1
    funext t ω
    dsimp only [K]
    congr 1
    ring
  have hEq := tendstoInMeasure_ae_unique
    (continuousLocalIto_leftSum_tendstoInMeasure hB ℱ hBa hind K hKa hKc T) hSum
  filter_upwards [hEq] with ω hω
  linarith

/-- One common full-measure event carries the actual canonical Ito equation
at every continuous time. This is a law-independent strong-scalar bridge. -/
theorem StrongWideBesqBottom.canonicalIto_allTime
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration Time mΩ} {B : Time → Ω → ℝ} {ζ : Ω → ℝ}
    {ν rate : ℝ} {hν : 0≤ν} {hr : 0≤rate}
    (S : StrongWideBesqBottom P ℱ B ζ hν hr)
    (hB : IsBrownianReal B P) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s≤t → Indep
      (MeasurableSpace.comap (fun w => B t w-B s w) inferInstance) (ℱ s) P) :
    let K := fun t ω => Real.sqrt (4*S.path t ω)
    let hKa : StronglyAdapted ℱ K := fun t =>
      Real.continuous_sqrt.comp_stronglyMeasurable ((S.adapted t).const_mul 4)
    let hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) :=
      S.geometry.mono fun ω hw => Real.continuous_sqrt.comp (continuous_const.mul hw.1)
    ∀ᵐ ω ∂P, ∀ T : Time, S.path T ω = S.path 0 ω + continuousLocalIto hB ℱ hBa hind K hKa hKc T ω +
      ∫ r in (0:ℝ)..(T:ℝ), wideDrift (fun z => 2*z) (fun _ => 2*(ν+1))
        (besselPhi ν rate) (S.path r.toNNReal ω) := by
  dsimp only
  let K := fun t ω => Real.sqrt (4*S.path t ω)
  have hKa : StronglyAdapted ℱ K := fun t =>
    Real.continuous_sqrt.comp_stronglyMeasurable ((S.adapted t).const_mul 4)
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) :=
    S.geometry.mono fun ω hw => Real.continuous_sqrt.comp (continuous_const.mul hw.1)
  have hDense : ∀ n : ℕ, ∀ᵐ ω ∂P, S.path (TopologicalSpace.denseSeq Time n) ω = S.path 0 ω +
      continuousLocalIto hB ℱ hBa hind K hKa hKc (TopologicalSpace.denseSeq Time n) ω +
      ∫ r in (0:ℝ)..(TopologicalSpace.denseSeq Time n:ℝ),
        wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν rate) (S.path r.toNNReal ω) :=
    fun n => S.canonicalIto_fixedTime hB hBa hind _
  filter_upwards [S.geometry,(continuousLocalIto_spec hB ℱ hBa hind K hKa hKc).2.1,
    ae_all_iff.mpr hDense] with ω hGeom hIto hEq
  have hDrift : Continuous (fun r : ℝ => wideDrift (fun z => 2*z) (fun _ => 2*(ν+1))
      (besselPhi ν rate) (S.path r.toNNReal ω)) :=
    (wideBesq_regularOn hν hr).drift.comp_continuous (hGeom.1.comp continuous_real_toNNReal)
      (fun r => hGeom.2 r.toNNReal)
  have hIntegral : Continuous (fun T : Time => ∫ r in (0:ℝ)..(T:ℝ),
      wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν rate) (S.path r.toNNReal ω)) :=
    (intervalIntegral.continuous_primitive (fun a b => hDrift.intervalIntegrable a b) 0).comp continuous_subtype_val
  exact fun T => congrFun ((TopologicalSpace.denseRange_denseSeq Time).equalizer hGeom.1
    ((continuous_const.add hIto).add hIntegral) (funext hEq)) T

/-- An actual canonical strong scalar reference and its full continuous
law, for every positive start. The record map is constructed, rather than
received as an existence premise. -/
theorem IsWideBESQ.exists_strongSpeedReference_continuousLaw
    {δ rate x : ℝ} {L : ℝ → Measure RealPath}
    (h : IsWideBESQ δ rate L) (hδ : 2≤δ) (hr : 0≤rate) (hx : 0<x) :
    let S := strongWideBesqSpeedReference (show 0≤δ/2-1 by linarith) hr hx
    ∃ F : ConstructedScalarSample → C(Time,ℝ), Measurable F ∧
      (∀ᵐ ω ∂constructedScalarMeasure, ∀ t, F ω t=S.path t ω) ∧
      constructedScalarMeasure.map F=(L x).map wideBesqContinuousPath := by
  dsimp only
  let S := strongWideBesqSpeedReference (show 0≤δ/2-1 by linarith) hr hx
  obtain ⟨F,hF,hRead⟩ := section5_exists_measurable_continuous_version constructedScalarMeasure S.path
    S.natural_markov.2.1 (S.geometry.mono fun _ hw => hw.1)
  exact ⟨F,hF,hRead,h.continuousLaw_eq_strongBottom hδ hr hx.le S F hF hRead⟩

end MatrixBMDrift
