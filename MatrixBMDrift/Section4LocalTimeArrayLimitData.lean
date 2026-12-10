module
public import MatrixBMDrift.Section4LocalTimeDrivers
public import MatrixBMDrift.ReflectedItoCompatibility
public import MatrixBMDrift.ReflectedRegulatorCompatibility
public import InterlacingDiffusions.Stochastic.LinearTraceOwnPushCurvature
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedDoobCanonicalPrefix
public import InterlacingDiffusions.Stochastic.FiniteIndependentBrownianComplete

/-! # Actual supplied-array data for the checked half-contact Itô limit

Only exceptional paths and values outside the positive state interval are
repaired. The completed original basis makes these repairs adapted.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open MatrixBougerol.CanonicalItoLeftSum
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open InterlacingDiffusions.Stochastic.LinearTraceOccupation
namespace MatrixBMDrift

/-- A measurable extension used only on exceptional nonpositive states. -/
def localTimePositiveExtension (f : ℝ → ℝ) : ℝ → ℝ :=
  (Ioi (0:ℝ)).piecewise f (fun _ => 0)

lemma measurable_localTimePositiveExtension {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) :
    Measurable (localTimePositiveExtension f) :=
  hf.measurable_piecewise continuousOn_const measurableSet_Ioi

lemma localTimePositiveExtension_of_pos (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    localTimePositiveExtension f x = f x := piecewise_eq_of_mem _ _ _ hx

/-- The actual supplied equation produces the pinned diagonal semimartingale
record on the completed original basis. Its regulator paths agree at all times
with the supplied regulators on one probability-one event. -/
theorem IsReflectedHalfArray.exists_localTimeData
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b)
    (ha : ContinuousOn a (Ioi 0)) (hb : ∀ k, ContinuousOn (b k) (Ioi 0)) :
    letI : IsProbabilityMeasure P.completion := completion_probability P
    ∃ S : Data (ι := Particle n) (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) P.completion,
      (∀ t ω i, S.X t ω i = X t ω i.1 i.2) ∧
      (∀ᵐ ω ∂P.completion, ∀ t i,
        S.K t ω i = Real.sqrt (2*a (X t ω i.1 i.2)) ∧
        S.a t ω i = b i.1 (X t ω i.1 i.2) ∧
        S.kL i ω t = L t ω i.1 i.2 ∧ S.kU i ω t = U t ω i.1 i.2) := by
  classical
  obtain ⟨_,hW,hZ,hB,hInd,hFresh,hAdapt,hGeom,hSum⟩ := hRef
  let ℱ := halfArrayDriverFiltration W (X 0) hW hZ
  let ℱc := completedPrefixFiltration ℱ P
  let Pc := P.completion
  letI : IsProbabilityMeasure Pc := completion_probability P
  let B := fun i : Particle n => fun t (ω : NullMeasurableSpace Ω P) => W t ω i.1 i.2
  have hBa (i : Particle n) : StronglyAdapted ℱ (fun t ω => W t ω i.1 i.2) :=
    halfArrayDriverFiltration_driver_adapted W (X 0) hW hZ i
  have hBca (i : Particle n) : StronglyAdapted ℱc (B i) :=
    completedPrefixFiltration_adapted (hBa i)
  have hBc (i : Particle n) : IsBrownianReal (B i) Pc := completedPrefixDriver_isBrownian (hB i) (hBa i)
  have hind (i : Particle n) : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W t ω i.1 i.2-W s ω i.1 i.2) inferInstance) (ℱ s) P :=
    fun s t hst => halfArrayDriverFiltration_increment_indep W (X 0) hW hZ hB hInd hFresh i hst
  have hindc (i : Particle n) : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱc s) Pc :=
    completedPrefixDriver_increment_indep (hind i)
  have hcross : ∀ i j : Particle n, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) Pc := by
    intro i j hij s t _
    have h := (hInd.indepFun hij).comp
      ((measurable_pi_apply t).sub (measurable_pi_apply s))
      ((measurable_pi_apply t).sub (measurable_pi_apply s))
    exact indep_completion P _ _ h
  have hjoint : ∀ i j : Particle n, i ≠ j → ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱc s) Pc := by
    intro i j _ s t hst
    exact indep_nullAugmentation_of_absolutelyContinuous Measure.AbsolutelyContinuous.rfl _ _
      (indep_completion P _ _ (halfArrayDriverFiltration_pair_increment_indep
        W (X 0) hW hZ hB hInd hFresh i j hst))
  let Y := fun t (ω : NullMeasurableSpace Ω P) (i : Particle n) => X t ω i.1 i.2
  have hYa : StronglyAdapted ℱc Y := by
    intro t
    letI : MeasurableSpace (NullMeasurableSpace Ω P) := ℱc t
    apply Measurable.stronglyMeasurable
    apply Measurable.of_eval (f := Y t)
    intro i
    exact (completedPrefixFiltration_adapted (ℱ := ℱ) (P := P) (fun s =>
      ((measurable_pi_apply i.2).comp ((measurable_pi_apply i.1).comp (hAdapt s).1)).stronglyMeasurable) t).measurable
  have hYc : ∀ᵐ ω ∂Pc, Continuous (fun t => Y t ω) :=
    hGeom.mono (fun ω h => continuous_pi (fun i =>
      (continuous_apply i.2).comp ((continuous_apply i.1).comp h.2.1)))
  have hpos : ∀ᵐ ω ∂Pc, ∀ t i, 0 < Y t ω i := hGeom.mono
    (fun ω h t i => (h.1 t).1 i.1 |>.1 i.2)
  obtain ⟨G,hG,hGfull,hGG⟩ := exists_measurable_full_set hGeom
  have hG₀ : MeasurableSet[ℱc 0] G := by
    have hh : MeasurableSet[ℱc 0] Gᶜ := completedPrefixFiltration_null_initial Gᶜ (ae_iff.mp hGfull)
    simpa only [compl_compl] using hh.compl
  let kL (i : Particle n) (ω : NullMeasurableSpace Ω P) : StieltjesFunction Time :=
    if hw : ω ∈ G then ⟨fun t => L t ω i.1 i.2, (hGG ω hw).2.2 i |>.1.2.2.1,
      fun _ => ((hGG ω hw).2.2 i |>.1.2.1).continuousAt.continuousWithinAt⟩ else 0
  let kU (i : Particle n) (ω : NullMeasurableSpace Ω P) : StieltjesFunction Time :=
    if hw : ω ∈ G then ⟨fun t => U t ω i.1 i.2, (hGG ω hw).2.2 i |>.2.2.2.1,
      fun _ => ((hGG ω hw).2.2 i |>.2.2.1).continuousAt.continuousWithinAt⟩ else 0
  have hkLe : ∀ᵐ ω ∂Pc, ∀ i t, kL i ω t = L t ω i.1 i.2 := by
    filter_upwards [hGfull] with ω hω i t
    change ω ∈ G at hω
    dsimp only [kL]
    rw [dite_eq_left hω]
  have hkUe : ∀ᵐ ω ∂Pc, ∀ i t, kU i ω t = U t ω i.1 i.2 := by
    filter_upwards [hGfull] with ω hω i t
    change ω ∈ G at hω
    dsimp only [kU]
    rw [dite_eq_left hω]
  let σ := fun z => Real.sqrt (2*localTimePositiveExtension a z)
  let A := fun t (ω : NullMeasurableSpace Ω P) (i : Particle n) =>
    localTimePositiveExtension (b i.1) (Y t ω i)
  let K := fun t (ω : NullMeasurableSpace Ω P) (i : Particle n) => σ (Y t ω i)
  have hσm : Measurable σ := Real.continuous_sqrt.measurable.comp
    (measurable_const.mul (measurable_localTimePositiveExtension ha))
  have hKa (i : Particle n) : StronglyAdapted ℱc (fun t ω => K t ω i) := fun t =>
    (hσm.comp ((measurable_pi_apply i).comp (hYa t).measurable)).stronglyMeasurable
  have hKc (i : Particle n) : ∀ᵐ ω ∂Pc, Continuous (fun t => K t ω i) := by
    filter_upwards [hYc,hpos] with ω hc hp
    have hac := ha.comp_continuous ((continuous_apply i).comp hc) (fun t => hp t i)
    exact ((continuous_const.mul hac).sqrt).congr (fun t => by
      dsimp only [K,σ]; rw [localTimePositiveExtension_of_pos a (hp t i)]; rfl)
  have hAc (i : Particle n) : ∀ᵐ ω ∂Pc, Continuous (fun t => A t ω i) := by
    filter_upwards [hYc,hpos] with ω hc hp
    exact ((hb i.1).comp_continuous ((continuous_apply i).comp hc) (fun t => hp t i)).congr
      (fun t => by dsimp only [A]; rw [localTimePositiveExtension_of_pos (b i.1) (hp t i)]; rfl)
  have hRa (i : Particle n) : StronglyAdapted ℱc (fun t ω => kL i ω t-kU i ω t) := by
    intro t
    have hLa : StronglyAdapted ℱc (fun t (ω : NullMeasurableSpace Ω P) => L t ω i.1 i.2) :=
      completedPrefixFiltration_adapted (ℱ := ℱ) (P := P) (fun s =>
      ((measurable_pi_apply i.2).comp ((measurable_pi_apply i.1).comp (hAdapt s).2.1)).stronglyMeasurable)
    have hUa : StronglyAdapted ℱc (fun t (ω : NullMeasurableSpace Ω P) => U t ω i.1 i.2) :=
      completedPrefixFiltration_adapted (ℱ := ℱ) (P := P) (fun s =>
      ((measurable_pi_apply i.2).comp ((measurable_pi_apply i.1).comp (hAdapt s).2.2)).stronglyMeasurable)
    have he : (fun ω => kL i ω t-kU i ω t) =
        G.piecewise (fun ω => L t ω i.1 i.2-U t ω i.1 i.2) (fun _ => (0:ℝ)) := by
      funext ω
      by_cases hw : ω ∈ G <;> simp [kL,kU,hw]
    change StronglyMeasurable[ℱc t] (fun ω => kL i ω t-kU i ω t)
    rw [he]
    exact ((hLa t).sub (hUa t)).piecewise (ℱc.mono bot_le G hG₀) stronglyMeasurable_const
  have hXI (i : Particle n) (T : Time) : (fun ω => Y T ω i-Y 0 ω i-
      (∫ r in Ioc (0:ℝ) (T:ℝ), A r.toNNReal ω i)-(kL i ω T-kU i ω T)) =ᵐ[Pc]
      continuousLocalIto (hBc i) ℱc (hBca i) (hindc i) (fun t ω => K t ω i) (hKa i) (hKc i) T := by
    have hSource : TendstoInMeasure Pc (itoSum (fun t ω => K t ω i) (B i) T) atTop
        (fun ω => Y T ω i-Y 0 ω i-(∫ r in Ioc (0:ℝ) (T:ℝ), A r.toNNReal ω i)-(kL i ω T-kU i ω T)) := by
      apply (hSum i T).congr
      · intro m
        filter_upwards [hpos] with ω hp
        simp only [itoSum,K,σ,B,Y]
        congr 1
        funext l
        rw [localTimePositiveExtension_of_pos a (hp _ i)]
      · filter_upwards [hpos,hkLe,hkUe] with ω hp hl hu
        simp only [Y]
        rw [hl i T,hu i T]
        rw [intervalIntegral.integral_of_le T.coe_nonneg]
        have he : (fun r : ℝ => A r.toNNReal ω i) = fun r => b i.1 (X r.toNNReal ω i.1 i.2) := by
          funext r
          exact localTimePositiveExtension_of_pos _ (hp _ i)
        rw [he]
        ring
    have hIto := continuousLocalIto_leftSum_tendstoInMeasure (hBc i) ℱc (hBca i) (hindc i)
      (fun t ω => K t ω i) (hKa i) (hKc i) T
    rw [← itoSum_eq_randomLeftSum] at hIto
    exact tendstoInMeasure_ae_unique hSource hIto
  let S : Data (ι := Particle n) (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) Pc := {
    B := B, hB := hBc, filtration := ℱc, hBa := hBca, hind := hindc,
    hcross := hcross, hjoint := hjoint, X := Y, a := A, K := K, hXa := hYa, hXc := hYc,
    ha := fun i => (hAc i).mono (fun ω hc s t => (hc.comp continuous_real_toNNReal).intervalIntegrable s t),
    hKa := hKa, hKc := hKc, kL := kL, kU := kU,
    hkL := fun i => by filter_upwards [hGeom,hkLe] with ω hg he; exact ((hg.2.2 i).1.2.1).congr (fun t => (he i t).symm),
    hkU := fun i => by filter_upwards [hGeom,hkUe] with ω hg he; exact ((hg.2.2 i).2.2.1).congr (fun t => (he i t).symm),
    hkL0 := fun i => by filter_upwards [hGeom,hkLe] with ω hg he; rw [he i 0]; exact (hg.2.2 i).1.1,
    hkU0 := fun i => by filter_upwards [hGeom,hkUe] with ω hg he; rw [he i 0]; exact (hg.2.2 i).2.1,
    hRa := hRa, hXI := hXI }
  refine ⟨S, fun _ _ _ => rfl, ?_⟩
  filter_upwards [hpos,hkLe,hkUe] with ω hp hl hu t i
  exact ⟨by dsimp [S,K,σ]; rw [localTimePositiveExtension_of_pos a (hp t i)],
    localTimePositiveExtension_of_pos _ (hp t i), hl i t, hu i t⟩

end MatrixBMDrift
