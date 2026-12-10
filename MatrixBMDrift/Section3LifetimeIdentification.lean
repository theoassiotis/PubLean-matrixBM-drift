module

public import MatrixBMDrift.Section3CompactKilledLaw
public import MatrixBMDrift.Section3CompactFellerIdentification

/-! Exhaust the supplied scalar paths by the actual compact killed laws. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace MatrixBMDrift

/-- The supplied martingale problem can use a drift equal on the open state
interval, because the supplied paths stay in that interval. -/
theorem SolvesDiffusionMartingaleProblem.congr_drift_on_paths
    {I : Set ℝ} {a b b' : ℝ → ℝ} {P : Measure RealPath}
    (hMP : SolvesDiffusionMartingaleProblem I a b P) (hEq : EqOn b b' I)
    (hPath : ∀ᵐ w ∂P, ∀ t : Time, w.val t ∈ I) : SolvesDiffusionMartingaleProblem I a b' P := by
  intro f hf hComp hSupp
  let M (drift : ℝ → ℝ) (t : Time) (w : RealPath) :=
    f (w.val t) - f (w.val 0) - ∫ r in (0 : ℝ)..(t : ℝ),
      diffusionGenerator a drift f (w.val r.toNNReal)
  change (∀ t, Integrable (M b' t) P) ∧ ∀ (s t : Time) (A : Set RealPath), s ≤ t →
    MeasurableSet[naturalPast (fun u (w : RealPath) => w.val u) s] A →
    (∫ w in A, M b' t w ∂P) = ∫ w in A, M b' s w ∂P
  have he (t : Time) : M b t =ᵐ[P] M b' t := by
    filter_upwards [hPath] with w hw
    unfold M
    congr 1
    apply intervalIntegral.integral_congr
    intro v _
    simp only [diffusionGenerator]
    rw [hEq (hw v.toNNReal)]
  obtain ⟨hInt,hTest⟩ := hMP f hf hComp hSupp
  exact ⟨fun t => (hInt t).congr (he t), fun s t A hst hA =>
    (integral_congr_ae ((he t).symm.filter_mono (ae_mono Measure.restrict_le_self))).trans
      ((hTest s t A hst hA).trans (integral_congr_ae ((he s).filter_mono (ae_mono Measure.restrict_le_self))))⟩

/-- The zero-rate source law solves the literal untransformed generator
martingale problem inside the interval. -/
theorem DiffusionFamily.IsAdmissible.base_martingaleProblem {D : DiffusionFamily}
    (hD : D.IsAdmissible) {x : ℝ} (hx : x ∈ D.interval) :
    SolvesDiffusionMartingaleProblem D.interval D.a D.b (D.paths 0 x) := by
  let h₀ := hD.2 0 le_rfl
  obtain ⟨z,_,hz⟩ := h₀.1 rfl
  have hb : EqOn (wideDrift D.a D.b (D.eigenfunction 0)) D.b D.interval := by
    intro y hy
    have hmem : ∀ᶠ v in 𝓝 y, v ∈ D.interval := D.isOpen_interval.mem_nhds hy
    have he : D.eigenfunction 0 =ᶠ[𝓝 y] fun _ => z := hmem.mono hz
    unfold wideDrift
    rw [he.deriv_eq, deriv_const, mul_zero, zero_div, add_zero]
  exact ((h₀.2.2.2 x hx).2.2.1).congr_drift_on_paths hb
    ((h₀.2.2.2 x hx).1.mono fun _ h => h.2)

/-- An interior path prefix lies in a single open stage of the spatial
exhaustion. The minimum and maximum both occur on the compact prefix. -/
theorem exists_scalarPathCompactSurvival_of_stays {I : Set ℝ} {c : ℝ}
    (E : ScalarInteriorExhaustion I c) (w : RealPath) (t : Time)
    (h : ∀ s ≤ t, w.val s ∈ I) : ∃ n, w ∈ scalarPathCompactSurvival (E.lower n) (E.upper n) t := by
  let S := w.val '' Icc 0 t
  have hS : IsCompact S := isCompact_Icc.image w.property
  have hNe : S.Nonempty := ⟨w.val 0, 0, ⟨le_rfl, bot_le⟩, rfl⟩
  have hIn : S ⊆ I := by
    rintro _ ⟨s, hs, rfl⟩
    exact h s hs.2
  obtain ⟨lo, hlo⟩ := hS.exists_isLeast hNe
  obtain ⟨hi, hhi⟩ := hS.exists_isGreatest hNe
  obtain ⟨m, hm⟩ := E.covers lo (hIn hlo.1)
  obtain ⟨n, hn⟩ := E.covers hi (hIn hhi.1)
  refine ⟨max m n, fun s hs => ?_⟩
  have hWs : w.val s ∈ S := ⟨s, ⟨bot_le, hs⟩, rfl⟩
  exact ⟨((stage_inside (le_max_left _ _) hm).1).trans_le (hlo.2 hWs),
    (hhi.2 hWs).trans_lt ((stage_inside (le_max_right _ _) hn).2)⟩

/-- Padded compact survival and an open terminal event have positive
probability for the actual law supplied by Section 3. -/
theorem DiffusionFamily.IsAdmissible.base_compactSurvival_event_pos {D : DiffusionFamily}
    (hD : D.IsAdmissible) {l u x : ℝ} (hI : Icc l u ⊆ D.interval) (hx : x ∈ Ioo l u)
    {t : Time} (ht : 0 < t) {O : Set ℝ} (hO : IsOpen O) (hON : (O ∩ Ioo l u).Nonempty) :
    0 < (D.paths 0 x) (scalarPathCompactSurvival l u t ∩ (fun w : RealPath => w.val t) ⁻¹' O) := by
  let := constructedScalarMeasure_probability
  let R := hD.scalarRegularOn
  have hxI := hI (Ioo_subset_Icc_self hx)
  let h₀ := hD.2 0 le_rfl
  let : IsProbabilityMeasure (D.paths 0 x) := h₀.isProbabilityMeasure hxI
  obtain ⟨A,d,hAl,hld,hAI⟩ := scalar_open_interval_margin D.isOpen_interval (hI ⟨le_rfl,hx.1.le.trans hx.2.le⟩)
  obtain ⟨e,C,heu,huC,hCI⟩ := scalar_open_interval_margin D.isOpen_interval (hI ⟨hx.1.le.trans hx.2.le,le_rfl⟩)
  have hseg : Icc A C ⊆ D.interval := D.ordConnected_interval.out
    (hAI ⟨le_rfl,(hAl.trans hld).le⟩) (hCI ⟨(heu.trans huC).le,le_rfl⟩)
  obtain ⟨F⟩ := exists_uncappedCompactScalarKernelFamily_of_regular constructedScalarBrownian_isBrownianReal
    constructedScalarFiltration constructedScalarBrownian_adapted constructedScalarBrownian_indep_past
    (fun N _ hN => constructedScalarFiltration_null_initial N hN) R A l u C x hxI hAl
    (hx.1.trans hx.2) huC hseg
  have he := (hD.base_martingaleProblem hxI).compactKilledLaw_eq_kernel F R hI
    hD.1.2.1 hD.1.2.2.1 hAl huC hseg ⟨x,hx⟩ ((h₀.2.2.2 x hxI).1.mono fun _ h => h.1) ht
  have hp := F.kernel_pos_of_isOpen R hI (fun N _ hN => constructedScalarFiltration_null_initial N hN)
    ⟨x,hx⟩ ht hO hON
  have hm : Measurable (fun w : RealPath => w.val t) :=
    (measurable_pi_apply t).comp measurable_subtype_coe
  rw [← he, scalarPathCompactKilledLaw, Measure.map_apply hm hO.measurableSet,
    Measure.restrict_apply (hm hO.measurableSet),
    inter_comm] at hp
  exact hp

/-- The part of a continuous path law surviving throughout the open interval. -/
def scalarPathKilledLaw (Q : Measure RealPath) (I : Set ℝ) (t : Time) : Measure ℝ :=
  (Q.restrict {w | ∀ s ≤ t, w.val s ∈ I}).map (fun w => w.val t)

theorem scalarPathSurvival_eq_iUnion_compact {I : Set ℝ} {c : ℝ}
    (E : ScalarInteriorExhaustion I c) (t : Time) :
    {w : RealPath | ∀ s ≤ t, w.val s ∈ I} =
      ⋃ n, scalarPathCompactSurvival (E.lower n) (E.upper n) t := by
  ext w
  constructor
  · intro hw
    exact mem_iUnion.mpr (exists_scalarPathCompactSurvival_of_stays E w t hw)
  · intro hw
    obtain ⟨n,hn⟩ := mem_iUnion.mp hw
    exact fun s hs => E.inside n (Ioo_subset_Icc_self (hn s hs))

section Lifetime

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Time → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration Time mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun sample => B t sample - B s sample) inferInstance) (ℱ s) P}
  {I : Set ℝ} {a b : ℝ → ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)

/-- Spatial exhaustion identifies the actual killed terminal laws of any
continuous-path compact-test martingale problem. The original paths may
reach the boundary and need no supplied SDE realization. -/
theorem SolvesDiffusionMartingaleProblem.lifetimeKilledLaw_eq_kernel
    {Q : Measure RealPath} [IsProbabilityMeasure Q]
    (hMP : SolvesDiffusionMartingaleProblem I a b Q)
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I) (hc : c ∈ I)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (x : I) (hInit : ∀ᵐ w ∂Q, w.val 0 = x.val) (t : Time) :
    scalarPathKilledLaw Q I t = F.kernel R (x,t) := by
  obtain ⟨U⟩ := exists_uncappedSpatialStages_of_regular hB ℱ hBa hind hNull R hc E
  rcases eq_or_lt_of_le (show (0 : Time) ≤ t from bot_le) with rfl | ht
  · have hSurv : ∀ᵐ w ∂Q, w ∈ {w : RealPath | ∀ s ≤ (0 : Time), w.val s ∈ I} :=
      hInit.mono fun w hw s hs => by
        have he : s = 0 := le_antisymm hs bot_le
        rw [he, hw]
        exact x.prop
    rw [scalarPathKilledLaw, Measure.restrict_eq_self_of_ae_mem hSurv, F.kernel_zero R,
      Measure.map_congr hInit, Measure.map_const, measure_univ, one_smul]
  have hm : Measurable (fun w : RealPath => w.val t) :=
    (measurable_pi_apply t).comp measurable_subtype_coe
  ext O hO
  let A (n : ℕ) := scalarPathCompactSurvival (E.lower n) (E.upper n) t
  have hMono : Monotone A := fun _ _ hnm _ h s hs => stage_inside hnm (h s hs)
  have hFK : F.realStartKernel R (x.val,t) = F.kernel R (x,t) :=
    F.realStartKernel_apply_of_mem R (x.val,t) x.prop
  rw [scalarPathKilledLaw, Measure.map_apply hm hO, Measure.restrict_apply (hm hO),
    scalarPathSurvival_eq_iUnion_compact E t, ← hFK,
    F.realStartKernel_eq_iSup_uncapped R U (x.val,t) hO]
  have hS (n : ℕ) : Q ((fun w : RealPath => w.val t) ⁻¹' O ∩ A n) = U.kernel R n (x.val,t) O := by
    by_cases hx : x.val ∈ Ioo (E.lower n) (E.upper n)
    · obtain ⟨L,C,hL,hC,hseg⟩ := E.outer_margin R.isOpen R.ordConnected n
      have he := hMP.compactKilledLaw_eq_kernel (U n) R (E.inside n)
        ha hb hL hC hseg ⟨x.val,hx⟩ hInit ht
      rw [UncappedSpatialStages.kernel, extendStartKernel_apply_of_mem measurableSet_Ioo _ _ hx,
        ← he, scalarPathCompactKilledLaw, Measure.map_apply hm hO, Measure.restrict_apply (hm hO)]
    · rw [U.kernel_eq_zero_of_notMem R n _ hx, Measure.coe_zero, Pi.zero_apply]
      apply measure_mono_null Set.inter_subset_right
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hInit] with w hw hlive
      have h0 := hlive 0 bot_le
      rw [hw] at h0
      exact hx h0
  rw [inter_iUnion, (show Monotone (fun n => (fun w : RealPath => w.val t) ⁻¹' O ∩ A n) from
    fun _ _ hnm => inter_subset_inter_right _ (hMono hnm)).measure_iUnion]
  exact iSup_congr hS

end Lifetime

section Base

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Time → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration Time mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun sample => B t sample - B s sample) inferInstance) (ℱ s) P}
  {D : DiffusionFamily} {c : ℝ} {E : ScalarInteriorExhaustion D.interval c}
  (F : LifetimeScalarKernelFamily D.a D.b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn D.a D.b D.interval)

/-- The zero-rate original source law is conservative in the interval,
so the lifetime law is its whole transition. -/
theorem DiffusionFamily.IsAdmissible.baseLifetimeKernelIdentification
    (hD : D.IsAdmissible) (hc : c ∈ D.interval)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N) :
    D.BaseLifetimeKernelIdentification F R := by
  intro t x
  let h₀ := hD.2 0 le_rfl
  let := h₀.isProbabilityMeasure x.prop
  have hPaths := (h₀.2.2.2 x.val x.prop).1
  have hInit := hPaths.mono fun _ h => h.1
  have hEq := (hD.base_martingaleProblem x.prop).lifetimeKilledLaw_eq_kernel F R
    hD.1.2.1 hD.1.2.2.1 hc hNull x hInit t
  have hSurv : ∀ᵐ w ∂D.paths 0 x.val, w ∈ {w : RealPath | ∀ s ≤ t, w.val s ∈ D.interval} :=
    hPaths.mono fun _ h s _ => h.2 s
  rw [scalarPathKilledLaw, Measure.restrict_eq_self_of_ae_mem hSurv] at hEq
  exact ((h₀.2.2.2 x.val x.prop).2.1.map_eq_kernel hInit t).symm.trans hEq

end Base
end MatrixBMDrift
