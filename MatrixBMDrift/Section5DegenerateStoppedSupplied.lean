module
public import MatrixBMDrift.Section5DegenerateStoppedPrefix
public import MatrixBMDrift.Section4LocalTimeArrayLimitData
public import MatrixBMDrift.ReflectedRegulatorCompatibility

/-! A supplied global half-array gives actual prefix equations on the
completed ORIGINAL filtration, retaining the same sample points, drivers,
positions, and both separate regulators almost surely at all times. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open LaguerreGeneral.Internal MatrixBougerol.CanonicalItoLeftSum
namespace MatrixBMDrift

/-- The original Brownian/initial-array filtration with only null events
adjoined, as in the checked Section4 local-time semimartingale conversion. -/
abbrev degenerateStoppedOriginalFiltration
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X W L U : Time → Ω → HalfArray n} {a b : ℝ → ℝ}
    (h : IsReflectedHalfArray P X W L U a (degenerateArrayDrift a b)) :=
  completedPrefixFiltration (halfArrayDriverFiltration W (X 0) h.2.1 h.2.2.1) P

/-- Literal completed-original-basis Brownian coordinates. -/
theorem IsReflectedHalfArray.degenerateStopped_brownian
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X W L U : Time → Ω → HalfArray n} {a b : ℝ → ℝ}
    (h : IsReflectedHalfArray P X W L U a (degenerateArrayDrift a b)) (j : Particle n) :
    IsBrownianReal (fun t (ω : NullMeasurableSpace Ω P) => W t ω j.1 j.2) P.completion :=
  completedPrefixDriver_isBrownian (h.2.2.2.1 j)
    (halfArrayDriverFiltration_driver_adapted W (X 0) h.2.1 h.2.2.1 j)

theorem IsReflectedHalfArray.degenerateStopped_driver_adapted
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X W L U : Time → Ω → HalfArray n} {a b : ℝ → ℝ}
    (h : IsReflectedHalfArray P X W L U a (degenerateArrayDrift a b)) (j : Particle n) :
    StronglyAdapted (degenerateStoppedOriginalFiltration h)
      (fun t (ω : NullMeasurableSpace Ω P) => W t ω j.1 j.2) :=
  completedPrefixFiltration_adapted
    (halfArrayDriverFiltration_driver_adapted W (X 0) h.2.1 h.2.2.1 j)

theorem IsReflectedHalfArray.degenerateStopped_driver_independent
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X W L U : Time → Ω → HalfArray n} {a b : ℝ → ℝ}
    (h : IsReflectedHalfArray P X W L U a (degenerateArrayDrift a b)) (j : Particle n) :
    ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω : NullMeasurableSpace Ω P =>
        W t ω j.1 j.2-W s ω j.1 j.2) inferInstance) (degenerateStoppedOriginalFiltration h s) P.completion :=
  completedPrefixDriver_increment_indep (fun s t hst =>
    halfArrayDriverFiltration_increment_indep W (X 0) h.2.1 h.2.2.1 h.2.2.2.1
      h.2.2.2.2.1 h.2.2.2.2.2.1 j hst)

private theorem completedHalfArray_adapted
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {ℱ : Filtration Time mΩ} {Z : Time → Ω → HalfArray n} (hZ : StronglyAdapted ℱ Z) :
    StronglyAdapted (completedPrefixFiltration ℱ P)
      (fun t (ω : NullMeasurableSpace Ω P) => Z t ω) := by
  intro t
  letI : MeasurableSpace (NullMeasurableSpace Ω P) := completedPrefixFiltration ℱ P t
  apply Measurable.stronglyMeasurable
  apply Measurable.of_eval
  intro k
  apply Measurable.of_eval
  intro i
  exact (completedPrefixFiltration_adapted (ℱ := ℱ) (P := P)
    (fun s => (continuous_apply i).comp_stronglyMeasurable
      ((continuous_apply k).comp_stronglyMeasurable (hZ s))) t).measurable

/-- Literal original positions stay adapted when only null events are added. -/
theorem IsReflectedHalfArray.degenerateStopped_positions_adapted
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X W L U : Time → Ω → HalfArray n} {a b : ℝ → ℝ}
    (h : IsReflectedHalfArray P X W L U a (degenerateArrayDrift a b)) :
    StronglyAdapted (degenerateStoppedOriginalFiltration h)
      (fun t (ω : NullMeasurableSpace Ω P) => X t ω) :=
  completedHalfArray_adapted (fun t => (h.2.2.2.2.2.2.1 t).1.stronglyMeasurable)

/-- The global supplied equation yields a genuine prefix certificate on any
cutoff contained in a finite artificial box. The cutoff itself is arbitrary;
no original equation after that cutoff is requested of a later competitor. -/
theorem IsReflectedHalfArray.exists_degenerateStoppedPrefix
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X W L U : Time → Ω → HalfArray n} {a b : ℝ → ℝ}
    (h : IsReflectedHalfArray P X W L U a (degenerateArrayDrift a b))
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (l u : Ω → ℝ) (cutoff : Ω → Time)
    (hBound : ∀ᵐ ω ∂P, ∀ t ≤ cutoff ω, ∀ j : Particle n,
      l ω<X t ω j.1 j.2 ∧ X t ω j.1 j.2<u ω) :
    letI : IsProbabilityMeasure P.completion := completion_probability P
    Nonempty (DegenerateStoppedArrayPrefix P.completion
      (fun t (ω : NullMeasurableSpace Ω P) => W t ω)
      h.degenerateStopped_brownian (degenerateStoppedOriginalFiltration h)
      h.degenerateStopped_driver_adapted h.degenerateStopped_driver_independent
      a b l u cutoff (fun t (ω : NullMeasurableSpace Ω P) => X t ω)
      (fun t (ω : NullMeasurableSpace Ω P) => L t ω) (fun t (ω : NullMeasurableSpace Ω P) => U t ω)) := by
  classical
  letI : IsProbabilityMeasure P.completion := completion_probability P
  let ℱ := halfArrayDriverFiltration W (X 0) h.2.1 h.2.2.1
  let ℱc := degenerateStoppedOriginalFiltration h
  let β := degenerateArrayDrift a b (n := n)
  have ha : ContinuousOn a (Ioi 0) := R.diffusion.continuousOn
  have hb (k : Level n) : ContinuousOn (β k) (Ioi 0) := by
    by_cases he : k.val%2=0
    · have hd : β k=b := by funext z; simp [β,degenerateArrayDrift,he]
      exact hd ▸ R.drift
    · have hd : β k=(fun z => deriv a z-b z) := by funext z; simp [β,degenerateArrayDrift,he]
      exact hd ▸ R.dual.drift
  have hg := h.2.2.2.2.2.2.2.1
  obtain ⟨G,hG,hGfull,hGG⟩ := exists_measurable_full_set hg
  have hG₀ : MeasurableSet[ℱc 0] G := by
    have hh := completedPrefixFiltration_null_initial (ℱ := ℱ) Gᶜ (ae_iff.mp hGfull)
    simpa only [compl_compl] using hh.compl
  let lower (j : Particle n) (ω : NullMeasurableSpace Ω P) : C(Time,ℝ) :=
    if hw : ω∈G then ⟨fun t => degenerateStoppedWall X (lowerNeighbor j) l t ω, by
      cases lowerNeighbor j with
      | none => exact continuous_const
      | some v => exact (continuous_arrayAt v.1 v.2).comp (hGG ω hw).2.1⟩
    else ContinuousMap.const _ (l ω)
  let upper (j : Particle n) (ω : NullMeasurableSpace Ω P) : C(Time,ℝ) :=
    if hw : ω∈G then ⟨fun t => degenerateStoppedWall X (upperNeighbor j) u t ω, by
      cases upperNeighbor j with
      | none => exact continuous_const
      | some v => exact (continuous_arrayAt v.1 v.2).comp (hGG ω hw).2.1⟩
    else ContinuousMap.const _ (u ω)
  let kL (j : Particle n) (ω : NullMeasurableSpace Ω P) : StieltjesFunction Time :=
    if hw : ω∈G then ⟨fun t => L t ω j.1 j.2,(hGG ω hw).2.2 j |>.1.2.2.1,
      fun _ => ((hGG ω hw).2.2 j |>.1.2.1).continuousAt.continuousWithinAt⟩ else 0
  let kU (j : Particle n) (ω : NullMeasurableSpace Ω P) : StieltjesFunction Time :=
    if hw : ω∈G then ⟨fun t => U t ω j.1 j.2,(hGG ω hw).2.2 j |>.2.2.2.1,
      fun _ => ((hGG ω hw).2.2 j |>.2.2.1).continuousAt.continuousWithinAt⟩ else 0
  have hRead : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, ∀ j t,
      lower j ω t=degenerateStoppedWall X (lowerNeighbor j) l t ω ∧
      upper j ω t=degenerateStoppedWall X (upperNeighbor j) u t ω ∧
      kL j ω t=L t ω j.1 j.2 ∧ kU j ω t=U t ω j.1 j.2 := by
    filter_upwards [hGfull] with ω hw j t
    change ω∈G at hw
    simp [lower,upper,kL,kU,hw]
  have hXa : StronglyAdapted ℱc (fun t (ω : NullMeasurableSpace Ω P) => X t ω) :=
    completedHalfArray_adapted (ℱ := ℱ) (P := P) (fun t => (h.2.2.2.2.2.2.1 t).1.stronglyMeasurable)
  have hLa : StronglyAdapted ℱc (fun t (ω : NullMeasurableSpace Ω P) => L t ω) :=
    completedHalfArray_adapted (ℱ := ℱ) (P := P) (fun t => (h.2.2.2.2.2.2.1 t).2.1.stronglyMeasurable)
  have hUa : StronglyAdapted ℱc (fun t (ω : NullMeasurableSpace Ω P) => U t ω) :=
    completedHalfArray_adapted (ℱ := ℱ) (P := P) (fun t => (h.2.2.2.2.2.2.1 t).2.2.stronglyMeasurable)
  let σ := fun z => Real.sqrt (2*localTimePositiveExtension a z)
  let noise (j : Particle n) t (ω : NullMeasurableSpace Ω P) := σ (X t ω j.1 j.2)
  let drift (j : Particle n) t (ω : NullMeasurableSpace Ω P) := localTimePositiveExtension (β j.1) (X t ω j.1 j.2)
  have hNA (j : Particle n) : StronglyAdapted ℱc (noise j) := fun t =>
    ((Real.continuous_sqrt.measurable.comp (measurable_const.mul (measurable_localTimePositiveExtension ha))).comp
      ((measurable_pi_apply j.2).comp ((measurable_pi_apply j.1).comp (hXa t).measurable))).stronglyMeasurable
  have hDA (j : Particle n) : StronglyAdapted ℱc (drift j) := fun t =>
    ((measurable_localTimePositiveExtension (hb j.1)).comp
      ((measurable_pi_apply j.2).comp ((measurable_pi_apply j.1).comp (hXa t).measurable))).stronglyMeasurable
  have hNC (j : Particle n) : ∀ᵐ ω ∂P.completion, Continuous (fun t => noise j t ω) := by
    filter_upwards [hg] with ω hp
    have hx := (continuous_apply j.2).comp ((continuous_apply j.1).comp hp.2.1)
    exact ((continuous_const.mul (ha.comp_continuous hx (fun t => (hp.1 t).1 j.1 |>.1 j.2))).sqrt).congr
      (fun t => by dsimp [noise,σ]; rw [localTimePositiveExtension_of_pos a ((hp.1 t).1 j.1 |>.1 j.2)])
  have hDC (j : Particle n) : ∀ᵐ ω ∂P.completion, Continuous (fun t => drift j t ω) := by
    filter_upwards [hg] with ω hp
    exact ((hb j.1).comp_continuous
      ((continuous_apply j.2).comp ((continuous_apply j.1).comp hp.2.1))
      (fun t => (hp.1 t).1 j.1 |>.1 j.2)).congr
        (fun t => localTimePositiveExtension_of_pos _ ((hp.1 t).1 j.1 |>.1 j.2) |>.symm)
  have hRa (j : Particle n) : StronglyAdapted ℱc (fun t ω => kL j ω t-kU j ω t) := by
    intro t
    have he : (fun ω => kL j ω t-kU j ω t)=G.piecewise
        (fun ω => L t ω j.1 j.2-U t ω j.1 j.2) (fun _ => (0:ℝ)) := by
      funext ω; by_cases hw : ω∈G <;> simp [kL,kU,hw]
    change StronglyMeasurable[ℱc t] (fun ω => kL j ω t-kU j ω t)
    rw [he]
    exact (((continuous_apply j.2).comp_stronglyMeasurable
      ((continuous_apply j.1).comp_stronglyMeasurable (hLa t))).sub
        ((continuous_apply j.2).comp_stronglyMeasurable
          ((continuous_apply j.1).comp_stronglyMeasurable (hUa t)))).piecewise
            (ℱc.mono bot_le G hG₀) stronglyMeasurable_const
  let hEq (j : Particle n) : ReflectedPrefixEquation P.completion
      (fun t (ω : NullMeasurableSpace Ω P) => W t ω j.1 j.2) (h.degenerateStopped_brownian j)
      ℱc (h.degenerateStopped_driver_adapted j) (h.degenerateStopped_driver_independent j)
      (fun z => Real.sqrt (2*a z)) (β j.1) (lower j) (upper j) cutoff := by
    refine {
      path := fun t ω => X t ω j.1 j.2
      noise := noise j
      drift := drift j
      lowerPush := kL j
      upperPush := kU j
      adapted := fun t => (continuous_apply j.2).comp_stronglyMeasurable
        ((continuous_apply j.1).comp_stronglyMeasurable (hXa t))
      continuous_path := hg.mono fun ω hp => (continuous_apply j.2).comp ((continuous_apply j.1).comp hp.2.1)
      continuous_lower := ?_
      continuous_upper := ?_
      lower_zero := ?_
      upper_zero := ?_
      regulator_adapted := hRa j
      lower_bound := ?_
      upper_bound := ?_
      lower_contact := ?_
      upper_contact := ?_
      noise_adapted := hNA j
      noise_continuous := hNC j
      drift_adapted := hDA j
      drift_continuous := hDC j
      drift_integrable := (hDC j).mono fun ω hc s t => (hc.comp continuous_real_toNNReal).intervalIntegrable s t
      noise_prefix := ?_
      drift_prefix := ?_
      integral_equation := ?_ }
    · filter_upwards [hg,hRead] with ω hp hr
      exact (hp.2.2 j).1.2.1.congr (fun t => (hr j t).2.2.1.symm)
    · filter_upwards [hg,hRead] with ω hp hr
      exact (hp.2.2 j).2.2.1.congr (fun t => (hr j t).2.2.2.symm)
    · filter_upwards [hg,hRead] with ω hp hr; rw [(hr j 0).2.2.1]; exact (hp.2.2 j).1.1
    · filter_upwards [hg,hRead] with ω hp hr; rw [(hr j 0).2.2.2]; exact (hp.2.2 j).2.1
    · filter_upwards [hg,hRead,hBound] with ω hp hr hb t ht
      rw [(hr j t).1]
      cases hw : lowerNeighbor j with
      | none => exact (hb t ht j).1.le
      | some v => exact (hp.1 t).2 j |>.1 v (by simp [hw])
    · filter_upwards [hg,hRead,hBound] with ω hp hr hb t ht
      rw [(hr j t).2.1]
      cases hw : upperNeighbor j with
      | none => exact (hb t ht j).2.le
      | some v => exact (hp.1 t).2 j |>.2 v (by simp [hw])
    · filter_upwards [hg,hRead] with ω hp hr
      have hC := (hp.2.2 j).1.stieltjes_ae_wall
        ((continuous_apply j.2).comp ((continuous_apply j.1).comp hp.2.1))
        (fun f hf => by obtain ⟨v,_,rfl⟩ := Option.mem_map.mp hf; exact (continuous_arrayAt v.1 v.2).comp hp.2.1)
        (kL j ω) (fun t => (hr j t).2.2.1)
      filter_upwards [ae_restrict_of_ae hC] with t ht
      obtain ⟨f,hf,he⟩ := ht
      obtain ⟨v,hv,rfl⟩ := Option.mem_map.mp hf
      rw [(hr j t).1]
      simpa [degenerateStoppedWall,Option.mem_def.mp hv] using he
    · filter_upwards [hg,hRead] with ω hp hr
      have hC := (hp.2.2 j).2.stieltjes_ae_wall
        ((continuous_apply j.2).comp ((continuous_apply j.1).comp hp.2.1))
        (fun f hf => by obtain ⟨v,_,rfl⟩ := Option.mem_map.mp hf; exact (continuous_arrayAt v.1 v.2).comp hp.2.1)
        (kU j ω) (fun t => (hr j t).2.2.2)
      filter_upwards [ae_restrict_of_ae hC] with t ht
      obtain ⟨f,hf,he⟩ := ht
      obtain ⟨v,hv,rfl⟩ := Option.mem_map.mp hf
      rw [(hr j t).2.1]
      simpa [degenerateStoppedWall,Option.mem_def.mp hv] using he
    · filter_upwards [hg] with ω hp t ht
      exact localTimePositiveExtension_of_pos a ((hp.1 t).1 j.1 |>.1 j.2) ▸ rfl
    · filter_upwards [hg] with ω hp t ht
      exact localTimePositiveExtension_of_pos _ ((hp.1 t).1 j.1 |>.1 j.2)
    · have hAt (T : Time) : (fun ω => X T ω j.1 j.2-X 0 ω j.1 j.2-
          (∫ r in Ioc (0:ℝ) (T:ℝ),drift j r.toNNReal ω)-(kL j ω T-kU j ω T)) =ᵐ[P.completion]
          continuousLocalIto (h.degenerateStopped_brownian j) ℱc
            (h.degenerateStopped_driver_adapted j) (h.degenerateStopped_driver_independent j)
            (noise j) (hNA j) (hNC j) T := by
        have hS : TendstoInMeasure P.completion
            (itoSum (noise j) (fun t ω => W t ω j.1 j.2) T) atTop
            (fun ω => X T ω j.1 j.2-X 0 ω j.1 j.2-
              (∫ r in Ioc (0:ℝ) (T:ℝ),drift j r.toNNReal ω)-(kL j ω T-kU j ω T)) := by
          apply (h.2.2.2.2.2.2.2.2 j T).congr
          · intro m
            filter_upwards [hg] with ω hp
            simp only [itoSum,noise,σ]
            congr 1; funext k
            rw [localTimePositiveExtension_of_pos a ((hp.1 _).1 j.1 |>.1 j.2)]
          · filter_upwards [hg,hRead] with ω hp hr
            rw [(hr j T).2.2.1,(hr j T).2.2.2,intervalIntegral.integral_of_le T.coe_nonneg]
            have he : (fun r : ℝ => drift j r.toNNReal ω)=fun r => β j.1 (X r.toNNReal ω j.1 j.2) := by
              funext r; exact localTimePositiveExtension_of_pos _ ((hp.1 _).1 j.1 |>.1 j.2)
            rw [he]; ring
        have hI := continuousLocalIto_leftSum_tendstoInMeasure (h.degenerateStopped_brownian j) ℱc
          (h.degenerateStopped_driver_adapted j) (h.degenerateStopped_driver_independent j)
          (noise j) (hNA j) (hNC j) T
        rw [← itoSum_eq_randomLeftSum] at hI
        exact tendstoInMeasure_ae_unique hS hI
      have hc : ∀ᵐ ω ∂P.completion, Continuous (fun T => X T ω j.1 j.2-X 0 ω j.1 j.2-
          (∫ r in Ioc (0:ℝ) (T:ℝ),drift j r.toNNReal ω)-(kL j ω T-kU j ω T)) := by
        filter_upwards [hg,hRead,hDC j] with ω hp hr hd
        have hIntR : Continuous (fun T : ℝ => ∫ r in (0:ℝ)..T, drift j r.toNNReal ω) :=
          intervalIntegral.continuous_primitive
            (fun s t => (hd.comp continuous_real_toNNReal).intervalIntegrable s t) 0
        have hIntegral : Continuous (fun T : Time => ∫ r in (0:ℝ)..(T:ℝ), drift j r.toNNReal ω) :=
          hIntR.comp continuous_subtype_val
        have hi : Continuous (fun T : Time => ∫ r in Ioc (0:ℝ) (T:ℝ),drift j r.toNNReal ω) := by
          apply hIntegral.congr; intro T; exact intervalIntegral.integral_of_le T.coe_nonneg
        exact ((((continuous_apply j.2).comp ((continuous_apply j.1).comp hp.2.1)).sub continuous_const).sub hi).sub
          (((hp.2.2 j).1.2.1.sub (hp.2.2 j).2.2.1).congr (fun t => by rw [(hr j t).2.2.1,(hr j t).2.2.2]; rfl))
      have hIC := (continuousLocalIto_spec (h.degenerateStopped_brownian j) ℱc
        (h.degenerateStopped_driver_adapted j) (h.degenerateStopped_driver_independent j)
        (noise j) (hNA j) (hNC j)).2.1
      exact (continuous_process_indistinguishable (Ω := NullMeasurableSpace Ω P) (P := P.completion) _ _ hc hIC hAt).mono fun ω hh T _ => hh T
  refine ⟨{
    lower := lower
    upper := upper
    equation := hEq
    path_eq := ae_of_all _ fun _ _ _ _ => rfl
    push_eq := ?_
    lower_eq := ?_
    upper_eq := ?_
    positive := hg.mono fun _ hp t _ j => (hp.1 t).1 j.1 |>.1 j.2
    bounds := hBound }⟩
  · exact hRead.mono fun ω hr t _ j => (hr j t).2.2
  · exact hRead.mono fun ω hr t _ j => (hr j t).1
  · exact hRead.mono fun ω hr t _ j => (hr j t).2.1

end MatrixBMDrift
