module

public import MatrixBMDrift.ReflectedBrownianPast
public import MatrixBMDrift.ReflectedRegulatorCompatibility
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedDoobInputLaw
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalSDER
public import MatrixBMDrift.MarkovHistory

/-! Transport the supplied reflected paths and their actual uniform Itô
equations to the continuous canonical path space of the pinned theory. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon
open LaguerreGeneral.Internal

namespace MatrixBMDrift

private theorem canonical_driver_contract_of_map
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Time → Ω → E}
    {V : Ω → C(Time, E)} (hV : Measurable V)
    (hZV : ∀ᵐ ω ∂P, ∀ t, V ω t = Z t ω)
    (ℱ : Filtration Time mΩ) (hZa : StronglyAdapted ℱ Z) (p : C(E, ℝ))
    (hB : IsBrownianReal (fun t ω => p (Z t ω)) P)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => p (Z t ω) - p (Z s ω)) inferInstance) (ℱ s) P) :
    IsBrownianReal (fun t (f : C(Time, E)) => p (f t)) (P.map V) ∧
      ∀ s t, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : C(Time, E) => p (f t) - p (f s)) inferInstance)
        (canonicalFiltration s) (P.map V) := by
  let Q := P.map V
  have hQ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  let F (n : ℕ) := restrict n ∘ V
  have hF (n : ℕ) : ∀ᵐ ω ∂P, ∀ t : Iic (n : Time), F n ω t = Z t.val ω := by
    filter_upwards [hZV] with ω hω t
    exact hω t.val
  have hLaw (n : ℕ) : IdentDistrib (F n) (restrict n) P Q := by
    have hm := measurable_restrict (E := E) n
    exact ⟨(hm.comp hV).aemeasurable, hm.aemeasurable, (Measure.map_map hm hV).symm⟩
  exact ⟨isBrownianReal_coordinate_of_windows (fun _ : ℕ => P) Z F hF hLaw p (fun _ => hB),
    fun s t hst => coordinate_increment_indep_canonicalFiltration_of_windows
      (fun _ : ℕ => P) Z F hF hLaw p ℱ hZa (fun _ => hind) s t hst⟩


private theorem canonical_optional_push_of_map
    {Ω E κ : Type*} [mΩ : MeasurableSpace Ω]
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} {Z : Time → Ω → E} {V : Ω → C(Time, E)} (hV : Measurable V)
    (hZV : ∀ᵐ ω ∂P, ∀ t, V ω t = Z t ω)
    (position push : C(E, ℝ)) (wall : κ → C(E, ℝ)) (w : Option κ)
    (hR : ∀ᵐ ω ∂P, IsWallRegulator (fun t => position (Z t ω))
      (w.map fun k t => wall k (Z t ω)) (fun t => push (Z t ω))) :
    ∀ᵐ f ∂P.map V, Monotone (fun t => push (f t)) ∧ push (f 0) = 0 ∧
      ∀ᵐ t ∂(canonicalPathRegulator push f).measure,
        ∃ k, w = some k ∧ position (f t) = wall k (f t) := by
  let F (n : ℕ) := restrict n ∘ V
  have hF (n : ℕ) : ∀ᵐ ω ∂P, ∀ t : Iic (n : Time), F n ω t = Z t.val ω :=
    hZV.mono fun _ h t => h t.val
  have hLaw (n : ℕ) : IdentDistrib (F n) (restrict n) P (P.map V) := by
    have hm := measurable_restrict (E := E) n
    exact ⟨(hm.comp hV).aemeasurable, hm.aemeasurable, (Measure.map_map hm hV).symm⟩
  cases w with
  | none =>
    let gap : C(E, ℝ) := ContinuousMap.const E 1
    have h := ae_regulator_support_of_windows (fun _ : ℕ => P) Z F hF hLaw push gap
      (fun n => hR.mono fun ω h =>
        ⟨h.1, h.2.2.1.monotoneOn _, fun s t _ _ _ => (h.2.2.2.1 rfl s).trans (h.2.2.2.1 rfl t).symm⟩)
    exact h.mono fun f hf => ⟨hf.1, hf.2.1, hf.2.2.mono fun t ht => by
      simp [gap] at ht⟩
  | some k =>
    let gap := position - wall k
    have h := ae_regulator_support_of_windows (fun _ : ℕ => P) Z F hF hLaw push gap
      (fun n => hR.mono fun ω h =>
        ⟨h.1, h.2.2.1.monotoneOn _, fun s t hst _ hAway => by
          symm
          apply h.2.2.2.2 (fun r => wall k (Z r ω)) (by simp) s t hst
          exact fun r hr => sub_ne_zero.mp (hAway r hr)⟩)
    exact h.mono fun f hf => ⟨hf.1, hf.2.1, hf.2.2.mono fun t ht =>
      ⟨k, rfl, sub_eq_zero.mp ht⟩⟩

/-- Produce the canonical record from the actual continuous equations
on any filtration carrying the supplied Brownian drivers. -/
theorem exists_canonicalReflectedSDER_of_adapted
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {m n : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Time → Ω → Row n}
    {Y W Kplus Kminus : Time → Ω → Row m} {a b : ℝ → ℝ}
    (walls : InterlacingWallIndices (Fin m) (Fin n))
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (ℱ : Filtration Time mΩ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y) (hWa : StronglyAdapted ℱ W)
    (hLa : StronglyAdapted ℱ Kplus) (hUa : StronglyAdapted ℱ Kminus)
    (hB : ∀ i, IsBrownianReal (fun t ω => W t ω i) P)
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W t ω i - W s ω i) inferInstance) (ℱ s) P)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hGeom : ∀ᵐ ω ∂P,
      Continuous (fun t => Y t ω) ∧ (∀ t, weakPositiveRow (Y t ω)) ∧
      ∀ i : Fin m,
        (∀ j ∈ walls.lower i, ∀ t, X t ω j ≤ Y t ω i) ∧
        (∀ j ∈ walls.upper i, ∀ t, Y t ω i ≤ X t ω j) ∧
        IsWallRegulator (fun t => Y t ω i) ((walls.lower i).map fun j t => X t ω j)
          (fun t => Kplus t ω i) ∧
        IsWallRegulator (fun t => Y t ω i) ((walls.upper i).map fun j t => X t ω j)
          (fun t => Kminus t ω i))
    (hSum : ∀ (i : Fin m) (t : Time),
      let y := fun s ω => Y s ω i
      TendstoInMeasure P
        (fun r => itoSum (fun s ω => Real.sqrt (2 * a (y s ω)))
          (fun s ω => W s ω i) t r) atTop
        (fun ω => y t ω - y 0 ω -
          (∫ s in (0 : ℝ)..(t : ℝ), b (y (Real.toNNReal s) ω)) -
            Kplus t ω i + Kminus t ω i)) :
    ∃ (V : Ω → C(Time, ReflectedPathValues (Fin m) (Fin n))) (hV : Measurable V),
      (∀ᵐ ω ∂P, ∀ t, V ω t = ((Y t ω, X t ω), Kplus t ω, Kminus t ω, W t ω)) ∧
      @HasCanonicalReflectedSDER (Fin m) (Fin n) _ _ _ (P.map V)
        ((Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance)
        a b (Ioi 0) walls := by
  classical
  let Z (t : Time) (ω : Ω) : ReflectedPathValues (Fin m) (Fin n) :=
    ((Y t ω, X t ω), Kplus t ω, Kminus t ω, W t ω)
  have hZa : StronglyAdapted ℱ Z := by
    intro t
    exact (hYa t).prodMk (hXa t) |>.prodMk
      ((hLa t).prodMk ((hUa t).prodMk (hWa t)))
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) := by
    filter_upwards [hXc, hGeom, ae_all_iff.mpr (fun i => (hB i).cont)] with ω hx hy hw
    have hl : Continuous (fun t => Kplus t ω) := continuous_pi fun i => (hy.2.2 i).2.2.1.2.1
    have hu : Continuous (fun t => Kminus t ω) := continuous_pi fun i => (hy.2.2 i).2.2.2.2.1
    exact (hy.1.prodMk hx).prodMk (hl.prodMk (hu.prodMk (continuous_pi hw)))
  obtain ⟨V, hV, hZV⟩ := exists_measurable_lowerContinuousPath P Z
    (fun t => ((hZa t).mono (ℱ.le t)).measurable) hZc
  let Q := P.map V
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  refine ⟨V, hV, hZV, ?_⟩
  change HasCanonicalReflectedSDER Q a b (Ioi 0) walls
  intro i
  dsimp only []
  let E := ReflectedPathValues (Fin m) (Fin n)
  let position : C(E, ℝ) := ⟨fun e => e.1.1 i,
    ((continuous_apply i).comp continuous_fst).comp continuous_fst⟩
  let wall (j : Fin n) : C(E, ℝ) := ⟨fun e => e.1.2 j,
    ((continuous_apply j).comp continuous_snd).comp continuous_fst⟩
  let driver := canonicalReflectedDriver (κ := Fin n) i
  let L : C(E, ℝ) := ⟨fun e => e.2.1 i,
    (continuous_apply i).comp canonicalReflectedLowerPush.continuous⟩
  let U : C(E, ℝ) := ⟨fun e => e.2.2.1 i,
    (continuous_apply i).comp canonicalReflectedUpperPush.continuous⟩
  let Yc (t : Time) (f : C(Time, E)) := position (f t)
  let D (t : Time) (f : C(Time, E)) := driver (f t)
  let σ (x : ℝ) := Real.sqrt (2 * a x)
  let K (t : Time) (f : C(Time, E)) := interiorCoefficient (Ioi 0) σ (Yc t f)
  let bI := interiorCoefficient (Ioi 0) b
  have hσ : ContinuousOn σ (Ioi 0) := (continuousOn_const.mul R.diffusion.continuousOn).sqrt
  have hσm := measurable_interiorCoefficient R.isOpen.measurableSet hσ
  have hbm := measurable_interiorCoefficient R.isOpen.measurableSet R.drift
  obtain ⟨hD, hDind⟩ := canonical_driver_contract_of_map hV hZV ℱ hZa driver (hB i)
    (fun s t hst => hind i s t hst)
  let F (j : ℕ) := restrict j ∘ V
  have hF (j : ℕ) : ∀ᵐ ω ∂P, ∀ t : Iic (j : Time), F j ω t = Z t.val ω :=
    hZV.mono fun _ h t => h t.val
  have hLaw (j : ℕ) : IdentDistrib (F j) (restrict j) P Q := by
    have hm := measurable_restrict (E := E) j
    exact ⟨(hm.comp hV).aemeasurable, hm.aemeasurable, (Measure.map_map hm hV).symm⟩
  have hIn : ∀ᵐ f ∂Q, ∀ t, Yc t f ∈ Ioi 0 :=
    ae_all_time_in_open_of_windows (fun _ : ℕ => P) Z F hF hLaw position R.isOpen
      (fun _ => hGeom.mono fun _ h t _ => (h.2.1 t).1 i)
  have hKa : StronglyAdapted canonicalFiltration K := fun t =>
    (hσm.comp ((canonicalFiltration_adapted position) t).measurable).stronglyMeasurable
  have hKc : ∀ᵐ f ∂Q, Continuous (fun t => K t f) :=
    hIn.mono fun f hf => (continuousOn_interiorCoefficient hσ).comp_continuous
      (position.continuous.comp f.continuous) hf
  refine ⟨hD, hDind, hKa, hKc,
    hIn.mono (fun _ hf t => ⟨hf t, interiorCoefficient_eq_of_mem σ (hf t)⟩), ?_, ?_, ?_⟩
  · let J (t : Time) (f : C(Time, E)) :=
      Yc t f - Yc 0 f - (∫ r in Ioc (0 : ℝ) (t : ℝ), bI (Yc r.toNNReal f)) -
        (L (f t) - U (f t))
    have hJm (t : Time) : Measurable (J t) := by
      have hEval (u : Time) : Measurable (fun f : C(Time, E) => f u) :=
        ContinuousMap.measurable_eval u
      have hInt : Measurable (fun f : C(Time, E) =>
          ∫ r in Ioc (0 : ℝ) (t : ℝ), bI (Yc r.toNNReal f)) := by
        have he : Continuous (fun z : C(Time, E) × ℝ => z.1 z.2.toNNReal) :=
          continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
        exact ((hbm.comp (position.continuous.comp he).measurable).stronglyMeasurable.integral_prod_right'
          (ν := volume.restrict (Ioc (0 : ℝ) (t : ℝ)))).measurable
      exact (((position.continuous.measurable.comp (hEval t)).sub
        (position.continuous.measurable.comp (hEval 0))).sub hInt).sub
        ((L.continuous.measurable.comp (hEval t)).sub (U.continuous.measurable.comp (hEval t)))
    have hJc : ∀ᵐ f ∂Q, Continuous (fun t => J t f) := by
      filter_upwards [hIn] with f hf
      have hbc : Continuous (fun t => bI (Yc t f)) :=
        (continuousOn_interiorCoefficient R.drift).comp_continuous
          (position.continuous.comp f.continuous) hf
      have hInt : Continuous (fun t : Time => ∫ r in Ioc (0 : ℝ) (t : ℝ), bI (Yc r.toNNReal f)) := by
        simp_rw [← intervalIntegral.integral_of_le (NNReal.zero_le_coe)]
        exact (intervalIntegral.continuous_primitive
          (fun u v => (hbc.comp continuous_real_toNNReal).intervalIntegrable u v) 0).comp
          continuous_subtype_val
      exact (((position.continuous.comp f.continuous).sub continuous_const).sub hInt).sub
        ((L.continuous.comp f.continuous).sub (U.continuous.comp f.continuous))
    have hJ (t : Time) : TendstoInMeasure Q (itoSum K D t) atTop (J t) := by
      have hSm (r : ℕ) : Measurable (itoSum K D t r) := by
        unfold itoSum
        exact Finset.measurable_sum _ fun j _ =>
          ((hKa _).mono (canonicalFiltration.le _)).measurable.mul
            ((driver.continuous.measurable.comp (ContinuousMap.measurable_eval _)).sub
              (driver.continuous.measurable.comp (ContinuousMap.measurable_eval _)))
      apply tendstoInMeasure_map_of_comp hV hSm (hJm t)
      · apply (hSum i t).congr
        · intro r
          filter_upwards [hZV, hGeom] with ω hv hg
          apply Finset.sum_congr rfl
          intro j _
          change _ = interiorCoefficient (Ioi 0) σ (position (V ω (gridTime t r j))) *
            (driver (V ω (gridTime t r (j + 1))) - driver (V ω (gridTime t r j)))
          rw [hv (gridTime t r j), hv (gridTime t r (j + 1))]
          change _ = interiorCoefficient (Ioi 0) σ (Y (gridTime t r j) ω i) * _
          have hc : Y (gridTime t r j) ω i ∈ Ioi (0 : ℝ) := (hg.2.1 _).1 i
          exact congrArg (fun u : ℝ => u * (W (gridTime t r (j + 1)) ω i -
            W (gridTime t r j) ω i)) (interiorCoefficient_eq_of_mem σ hc).symm
        · filter_upwards [hZV, hGeom] with ω hv hg
          have hd : (∫ r in Ioc (0 : ℝ) (t : ℝ), bI (Yc r.toNNReal (V ω))) =
              ∫ r in (0 : ℝ)..(t : ℝ), b (Y r.toNNReal ω i) := by
            rw [intervalIntegral.integral_of_le (NNReal.zero_le_coe)]
            apply setIntegral_congr_fun measurableSet_Ioc
            intro r _
            change interiorCoefficient (Ioi 0) b (position (V ω r.toNNReal)) = _
            rw [hv]
            exact interiorCoefficient_eq_of_mem b ((hg.2.1 _).1 i)
          change _ = Yc t (V ω) - Yc 0 (V ω) - _ - (L (V ω t) - U (V ω t))
          rw [hd]
          change _ = position (V ω t) - position (V ω 0) - _ - (L (V ω t) - U (V ω t))
          rw [hv t, hv 0]
          change _ = Y t ω i - Y 0 ω i - _ - (Kplus t ω i - Kminus t ω i)
          ring
    have hEq := ae_eq_continuousLocalIto_of_itoSum hD canonicalFiltration
      (canonicalFiltration_adapted driver) hDind hKa hKc hJc hJ
    filter_upwards [hEq, hIn] with f hf hi t
    have hd : (∫ r in Ioc (0 : ℝ) (t : ℝ), bI (Yc r.toNNReal f)) =
        ∫ r in Ioc (0 : ℝ) (t : ℝ), b (Yc r.toNNReal f) :=
      setIntegral_congr_fun measurableSet_Ioc fun r _ => interiorCoefficient_eq_of_mem b (hi _)
    change Yc t f - Yc 0 f - (∫ r in Ioc (0 : ℝ) (t : ℝ), b (Yc r.toNNReal f)) -
        (L (f t) - U (f t)) = continuousLocalIto hD canonicalFiltration
          (canonicalFiltration_adapted driver) hDind K hKa hKc t f
    simpa only [J, hd] using hf t
  · exact canonical_optional_push_of_map hV hZV position L wall (walls.lower i)
      (hGeom.mono fun _ h => (h.2.2 i).2.2.1)
  · exact canonical_optional_push_of_map hV hZV position U wall (walls.upper i)
      (hGeom.mono fun _ h => (h.2.2 i).2.2.2)


/-- A supplied reflected system with continuous lower paths determines the
actual canonical reflected SDER, with its full canonical past and the
Stieltjes measures of the same two supplied pushes. -/
theorem IsReflectedAbove.exists_canonicalReflectedSDER
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {m n : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Time → Ω → Row n}
    {Y W Kplus Kminus : Time → Ω → Row m} {a b : ℝ → ℝ}
    (walls : InterlacingWallIndices (Fin m) (Fin n))
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (h : IsReflectedAbove P X Y W Kplus Kminus a b walls.lower walls.upper) :
    ∃ (V : Ω → C(Time, ReflectedPathValues (Fin m) (Fin n))) (hV : Measurable V),
      (∀ᵐ ω ∂P, ∀ t, V ω t = ((Y t ω, X t ω), Kplus t ω, Kminus t ω, W t ω)) ∧
      @HasCanonicalReflectedSDER (Fin m) (Fin n) _ _ _ (P.map V)
        ((Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance)
        a b (Ioi 0) walls := by
  classical
  obtain ⟨hMeas, hY0, hB, hInd, hFresh, hAdapted, hGeom, hSum⟩ := h
  let A (ω : Ω) := ((fun t => X t ω), Y 0 ω)
  have hA : Measurable A := (Measurable.of_eval fun t => (hMeas t).1).prodMk hY0
  let ℱ : Filtration Time mΩ :=
    { seq := fun t => naturalPast W t ⊔ MeasurableSpace.comap A inferInstance
      mono' := by
        intro s t hst
        apply sup_le_sup_right
        exact iSup_le fun u => le_iSup_of_le ⟨u.val, u.property.trans hst⟩ le_rfl
      le' := fun t => sup_le (naturalPast_le W (fun s => (hMeas s).2) t) hA.comap_le }
  have hWa (t : Time) : Measurable[ℱ t] (W t) :=
    (measurable_naturalPast W le_rfl).mono le_sup_left le_rfl
  have hXa (t : Time) : Measurable[ℱ t] (X t) := by
    apply Measurable.of_comap_le
    let read (z : (Time → Row n) × Row m) := z.1 t
    have hm : Measurable read := (measurable_pi_apply t).comp measurable_fst
    exact (MeasurableSpace.comap_le_comap_of_eq_comp read hm
      (show X t = read ∘ A from rfl)).trans le_sup_right
  have hY0a (t : Time) : Measurable[ℱ t] (Y 0) :=
    Measurable.of_comap_le ((MeasurableSpace.comap_le_comap_of_eq_comp _ measurable_snd
      (show Y 0 = Prod.snd ∘ A from rfl)).trans le_sup_right)
  have hOld (t : Time) : naturalPast X t ⊔ naturalPast W t ⊔
      MeasurableSpace.comap (Y 0) inferInstance ≤ ℱ t := by
    refine sup_le (sup_le ?_ le_sup_left) (hY0a t).comap_le
    exact iSup_le fun u => (((hXa u.val).mono (ℱ.mono u.property) le_rfl).comap_le)
  have hIndA : IndepFun A (fun ω j t => W t ω j) P := hFresh.comp measurable_id
    (Measurable.of_eval fun j => Measurable.of_eval fun t => measurable_pi_apply j |>.comp
      (measurable_pi_apply t))
  exact exists_canonicalReflectedSDER_of_adapted walls R ℱ
    (fun t => (hXa t).stronglyMeasurable)
    (fun t => ((hAdapted t).1.mono (hOld t) le_rfl).stronglyMeasurable)
    (fun t => (hWa t).stronglyMeasurable)
    (fun t => ((hAdapted t).2.1.mono (hOld t) le_rfl).stronglyMeasurable)
    (fun t => ((hAdapted t).2.2.mono (hOld t) le_rfl).stronglyMeasurable)
    hB (fun i s t hst => brownianRow_increment_indep_enlarged_past W (fun t => (hMeas t).2)
      hB hInd A hA hIndA i hst) hXc hGeom hSum

end MatrixBMDrift
