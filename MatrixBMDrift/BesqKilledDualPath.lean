module

public import MatrixBMDrift.BesqCanonicalPath
public import InterlacingDiffusions.Analysis.ScalarDiffusionAbsorbedLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualLifetimeRegularDensity

/-! Actual continuous zero-absorbed paths for the BESQ dual coefficients.
The source lifetime construction, endpoint trace, and Feller nonarrival are
reused from the pinned Interlacing Diffusions dependency. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift

/-- The source interior path continued by zero at its true lifetime. -/
def zeroAbsorbedPath {a b : ℝ → ℝ} {x : ℝ}
    {E : ScalarInteriorExhaustion (Ioi 0) x} (X : ConstructedBesqInteriorFamily a b E)
    (t : Time) (ω : ConstructedScalarSample) : ℝ :=
  if (t : WithTop Time) < X.lifetime ω then X.path t ω else 0

lemma zeroAbsorbedPath_measurable {a b : ℝ → ℝ} {x : ℝ}
    {E : ScalarInteriorExhaustion (Ioi 0) x} (X : ConstructedBesqInteriorFamily a b E)
    (t : Time) : Measurable (zeroAbsorbedPath X t) := by
  apply Measurable.ite
  · exact measurableSet_lt measurable_const X.lifetime_isStoppingTime.measurable'
  · exact ((X.path_adapted t).mono (constructedScalarFiltration.le t)).measurable
  · exact measurable_const

/-- Upper Feller nonarrival forces every finite trace on the positive half
line to be exactly zero, rather than the extended-real upper endpoint. -/
theorem finite_lifetime_endpoint_eq_zero_of_upper_nonarrival {a b : ℝ → ℝ} {x : ℝ}
    {E : ScalarInteriorExhaustion (Ioi 0) x} (X : ConstructedBesqInteriorFamily a b E)
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    {c k q : ℝ} (hc : c ∈ Ioi (0 : ℝ)) (hk : 0 < k) (hq : q ∈ Ioi (0 : ℝ))
    (hUpper : scalarFellerUpperSigma a b (Ioi 0) c k q = ⊤) :
    ∀ᵐ ω ∂constructedScalarMeasure, ∀ L : Time,
      X.lifetime ω = (L : WithTop Time) → X.endpoint ω = 0 := by
  have hn := X.upper_endpoint_measure_zero_of_fellerSigma_eq_top
    (fun N _ hN => constructedScalarFiltration_null_initial N hN) R hc hk hq hUpper
  have hna : ∀ᵐ ω ∂constructedScalarMeasure,
      ¬ ∃ L : Time, X.lifetime ω = (L : WithTop Time) ∧ (x : EReal) < X.endpoint ω :=
    ae_iff.mpr (by simpa only [not_not] using hn)
  filter_upwards [hna, X.finite_lifetime_endpoint_boundary
    (fun N _ hN => constructedScalarFiltration_null_initial N hN) R]
    with ω hn hb L hL
  have he0 : (0 : EReal) ≤ X.endpoint ω := by
    have hsub : ((↑) : ℝ → EReal) '' Ioi (0 : ℝ) ⊆ Ici (0 : EReal) := by
      rintro _ ⟨y,hy,rfl⟩
      change (0 : EReal) ≤ (y : EReal)
      exact_mod_cast hy.le
    exact (closure_minimal hsub isClosed_Ici) (hb L hL).1
  have hex : X.endpoint ω ≤ (x : EReal) := not_lt.mp (fun h => hn ⟨L,hL,h⟩)
  have heT : X.endpoint ω ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top x) hex
  have heB : X.endpoint ω ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) he0
  have heq := EReal.coe_toReal heT heB
  have heR : 0 ≤ (X.endpoint ω).toReal := by
    exact_mod_cast (heq ▸ he0)
  have hnot : ¬ 0 < (X.endpoint ω).toReal := by
    intro hp
    exact (hb L hL).2 ⟨(X.endpoint ω).toReal,hp,heq⟩
  have hz : (X.endpoint ω).toReal = 0 := le_antisymm (not_lt.mp hnot) heR
  simpa only [hz,EReal.coe_zero] using heq.symm

/-- Zero continuation is a genuine almost surely continuous real path. -/
theorem zeroAbsorbedPath_continuous_ae {a b : ℝ → ℝ} {x : ℝ}
    {E : ScalarInteriorExhaustion (Ioi 0) x} (X : ConstructedBesqInteriorFamily a b E)
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hEnd : ∀ᵐ ω ∂constructedScalarMeasure, ∀ L : Time,
      X.lifetime ω = (L : WithTop Time) → X.endpoint ω = 0) :
    ∀ᵐ ω ∂constructedScalarMeasure, Continuous (fun t => zeroAbsorbedPath X t ω) := by
  filter_upwards [hEnd, X.absorbedPath_continuous_ae
    (fun N _ hN => constructedScalarFiltration_null_initial N hN) R] with ω he hc
  have hcoe : (fun t => (zeroAbsorbedPath X t ω : EReal)) = fun t => X.absorbedPath t ω := by
    funext t
    by_cases ht : (t : WithTop Time) < X.lifetime ω
    · simp only [zeroAbsorbedPath,ScalarInteriorFamily.absorbedPath,ite_eq_left ht]
    · have hτ := ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) (le_of_not_gt ht)
      obtain ⟨L,hL⟩ := WithTop.ne_top_iff_exists.mp hτ
      simp only [zeroAbsorbedPath,ScalarInteriorFamily.absorbedPath,ite_eq_right ht,
        he L hL.symm,EReal.coe_zero]
  apply continuous_iff_continuousAt.mpr
  intro t
  apply EReal.tendsto_coe.mp
  change ContinuousAt (fun t => (zeroAbsorbedPath X t ω : EReal)) t
  rw [hcoe]
  exact hc.continuousAt


lemma zeroAbsorbedPath_initial {a b : ℝ → ℝ} {x : ℝ}
    {E : ScalarInteriorExhaustion (Ioi 0) x} (X : ConstructedBesqInteriorFamily a b E)
    (ω : ConstructedScalarSample) : zeroAbsorbedPath X 0 ω = x := by
  simp only [zeroAbsorbedPath, WithTop.coe_zero, X.lifetime_pos ω, ite_true, X.path_initial]

/-- Positivity before the actual lifetime and literal absorption afterwards. -/
theorem zeroAbsorbedPath_support {a b : ℝ → ℝ} {x : ℝ}
    {E : ScalarInteriorExhaustion (Ioi 0) x} (X : ConstructedBesqInteriorFamily a b E) :
    ∀ᵐ ω ∂constructedScalarMeasure,
      (∀ t, 0 ≤ zeroAbsorbedPath X t ω) ∧
      ∀ s t, s ≤ t → zeroAbsorbedPath X s ω = 0 → zeroAbsorbedPath X t ω = 0 := by
  filter_upwards [X.path_mem_before_lifetime] with ω hp
  have hpos (t : Time) (ht : (t : WithTop Time) < X.lifetime ω) :
      0 < zeroAbsorbedPath X t ω := by
    simpa only [zeroAbsorbedPath,ite_eq_left ht,mem_Ioi] using hp t ht
  constructor
  · intro t
    by_cases ht : (t : WithTop Time) < X.lifetime ω
    · exact (hpos t ht).le
    · simp only [zeroAbsorbedPath,ite_eq_right ht,le_refl]
  · intro s t hst hs
    have hsn : ¬ (s : WithTop Time) < X.lifetime ω := by
      intro h
      exact (hpos s h).ne' hs
    have htn : ¬ (t : WithTop Time) < X.lifetime ω :=
      not_lt.mpr ((not_lt.mp hsn).trans (WithTop.coe_le_coe.mpr hst))
    exact ite_eq_right htn

/-- The zero-absorbed real marginal has exactly the source strict-survival
law on the interior. In particular, no boundary atom is discarded silently. -/
theorem zeroAbsorbedPath_map_restrict {a b : ℝ → ℝ} {x : ℝ}
    {E : ScalarInteriorExhaustion (Ioi 0) x} (X : ConstructedBesqInteriorFamily a b E)
    (t : Time) :
    (constructedScalarMeasure.map (zeroAbsorbedPath X t)).restrict (Ioi 0) = X.killedLaw t := by
  ext A hA
  have hm := ((X.path_adapted t).mono (constructedScalarFiltration.le t)).measurable
  rw [Measure.restrict_apply hA,Measure.map_apply (zeroAbsorbedPath_measurable X t)
    (hA.inter measurableSet_Ioi),ScalarInteriorFamily.killedLaw,Measure.map_apply hm hA,
    Measure.restrict_apply (hm hA)]
  apply measure_congr
  filter_upwards [X.path_mem_before_lifetime] with ω hp
  by_cases ht : (t : WithTop Time) < X.lifetime ω
  · simp only [mem_preimage,mem_inter_iff,mem_Ioi,zeroAbsorbedPath,
      Set.mem_ofPred_eq,ht,ite_true,and_true]
    exact propext ⟨And.left,fun h => ⟨h,hp t ht⟩⟩
  · simp only [mem_preimage,mem_inter_iff,mem_Ioi,zeroAbsorbedPath,
      Set.mem_ofPred_eq,ht,ite_false,and_false,lt_self_iff_false]

/-- Actual canonical continuous zero-absorbed versions on the constructed
Brownian basis. The common all-time equality retains the true source path. -/
theorem exists_zeroAbsorbed_canonicalPath {a b : ℝ → ℝ} {x : ℝ}
    {E : ScalarInteriorExhaustion (Ioi 0) x} (X : ConstructedBesqInteriorFamily a b E)
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hEnd : ∀ᵐ ω ∂constructedScalarMeasure, ∀ L : Time,
      X.lifetime ω = (L : WithTop Time) → X.endpoint ω = 0) :
    ∃ V : ConstructedScalarSample → RealPath, Measurable V ∧
      (∀ᵐ ω ∂constructedScalarMeasure, ∀ t, (V ω).val t = zeroAbsorbedPath X t ω) ∧
      ∀ t, ((constructedScalarMeasure.map V).map (fun w : RealPath => w.val t)).restrict (Ioi 0) =
        X.killedLaw t := by
  obtain ⟨V,hm,he⟩ := exists_measurable_realPath_version constructedScalarMeasure
    (zeroAbsorbedPath X) (zeroAbsorbedPath_measurable X)
    (zeroAbsorbedPath_continuous_ae X R hEnd) x
  refine ⟨V,hm,he,?_⟩
  intro t
  have hEval : Measurable (fun w : RealPath => w.val t) :=
    (measurable_pi_apply t).comp measurable_subtype_coe
  rw [Measure.map_map hEval hm]
  change (constructedScalarMeasure.map (fun ω => (V ω).val t)).restrict (Ioi 0) = _
  rw [Measure.map_congr (he.mono fun ω hh => hh t)]
  exact zeroAbsorbedPath_map_restrict X t


/-- Absorption at zero is a Borel property of nonnegative continuous paths.
A countable dense set tests whether positivity at a terminal time persists
throughout its compact past. -/
lemma measurableSet_realPath_nonnegative_absorbed :
    MeasurableSet {w : RealPath | (∀ t, 0 ≤ w.val t) ∧
      ∀ s t, s ≤ t → w.val s = 0 → w.val t = 0} := by
  let d := TopologicalSpace.denseSeq Time
  have hNN : MeasurableSet {w : RealPath | ∀ t, 0 ≤ w.val t} := by
    have heq : {w : RealPath | ∀ t, 0 ≤ w.val t} =
        {w : RealPath | ∀ n, 0 ≤ w.val (d n)} := by
      ext w
      constructor
      · exact fun h n => h (d n)
      · intro h t
        have hc : IsClosed {u : Time | 0 ≤ w.val u} := isClosed_le continuous_const w.property
        have hsub : Set.range d ⊆ {u : Time | 0 ≤ w.val u} := by
          rintro _ ⟨n,rfl⟩
          exact h n
        exact (closure_minimal hsub hc) (TopologicalSpace.denseRange_denseSeq Time t)
    rw [heq]
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_le measurable_const
      ((measurable_pi_apply (d n)).comp measurable_subtype_coe)
  have hP (r : Time) : MeasurableSet {w : RealPath | ∀ u : Iic r, 0 < w.val u} := by
    let : CompactSpace (Iic r) := isCompact_iff_compactSpace.mp (by
      convert (isCompact_Icc : IsCompact (Icc (0 : Time) r)) using 1
      ext t; simp)
    exact measurableSet_forall_mem_open_of_continuous_paths
      (fun (u : Iic r) (w : RealPath) => w.val u)
      (fun u => (measurable_pi_apply (u : Time)).comp measurable_subtype_coe)
      (fun w => w.property.comp continuous_subtype_val) isOpen_Ioi
  have hQ : MeasurableSet {w : RealPath | ∀ n, 0 < w.val (d n) →
      ∀ u : Iic (d n), 0 < w.val u} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro n
    have he : MeasurableSet {w : RealPath | 0 < w.val (d n)} :=
      measurableSet_lt measurable_const ((measurable_pi_apply (d n)).comp measurable_subtype_coe)
    convert he.compl.union (hP (d n)) using 1
    ext w
    simp only [mem_union,mem_compl_iff,mem_ofPred_eq]
    exact imp_iff_not_or
  have hEq : {w : RealPath | (∀ t, 0 ≤ w.val t) ∧
      ∀ s t, s ≤ t → w.val s = 0 → w.val t = 0} =
      {w : RealPath | (∀ t, 0 ≤ w.val t) ∧ ∀ n, 0 < w.val (d n) →
        ∀ u : Iic (d n), 0 < w.val u} := by
    ext w
    constructor
    · rintro ⟨hn,ha⟩
      refine ⟨hn,fun n ht u => ?_⟩
      by_contra hh
      have hu : w.val u = 0 := le_antisymm (not_lt.mp hh) (hn u)
      exact ht.ne' (ha u (d n) u.property hu)
    · rintro ⟨hn,hq⟩
      refine ⟨hn,fun s t hst hs => ?_⟩
      by_contra ht
      have htp : 0 < w.val t := lt_of_le_of_ne (hn t) (Ne.symm ht)
      have hst' : s < t := lt_of_le_of_ne hst (fun he => htp.ne' (he ▸ hs))
      obtain ⟨n,hns,hnt⟩ := (TopologicalSpace.denseRange_denseSeq Time).exists_mem_open
        (isOpen_Ioi.inter (w.property.isOpen_preimage _ isOpen_Ioi)) ⟨t,hst',htp⟩
      exact (hq n hnt ⟨s,hns.le⟩).ne' hs
  rw [hEq]
  exact hNN.inter hQ

/-- The canonical law retains the initial point, nonnegativity, and exact
all-time absorption property required in `IsKilledDualDensity`. -/
theorem zeroAbsorbed_canonical_support {a b : ℝ → ℝ} {x : ℝ}
    {E : ScalarInteriorExhaustion (Ioi 0) x} (X : ConstructedBesqInteriorFamily a b E)
    (V : ConstructedScalarSample → RealPath) (hm : Measurable V)
    (he : ∀ᵐ ω ∂constructedScalarMeasure, ∀ t, (V ω).val t = zeroAbsorbedPath X t ω) :
    ∀ᵐ w ∂constructedScalarMeasure.map V,
      w.val 0 = x ∧ (∀ t, 0 ≤ w.val t) ∧
      ∀ s t, s ≤ t → w.val s = 0 → w.val t = 0 := by
  apply (ae_map_iff hm.aemeasurable ?_).mpr
  · filter_upwards [he,zeroAbsorbedPath_support X] with ω he hs
    refine ⟨(he 0).trans (zeroAbsorbedPath_initial X ω),?_,?_⟩
    · intro t
      rw [he t]
      exact hs.1 t
    · intro s t hst hz
      rw [he t]
      exact hs.2 s t hst ((he s).symm.trans hz)
  · exact (measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_subtype_coe)
      measurable_const).inter measurableSet_realPath_nonnegative_absorbed

end MatrixBMDrift
