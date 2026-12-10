module
public import MatrixBMDrift.Section5BesqArrayOriginJointContinuous
public import InterlacingDiffusions.Stochastic.InitialContactCanonicalVectorDrivers

/-! # Brownian increments in the full joint zero-entrance history -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw PositiveTimePathLaw
open ContinuousPathHorizon
namespace MatrixBMDrift

/-- A genuine native reflected array's whole driver increment is independent
of its full joint position/push/driver record through the earlier time. -/
theorem IsReflectedHalfArray.jointRecord_vector_increment_indep
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (h : IsReflectedHalfArray P X W L U a b)
    (R : Ω → C(Time,BesqArrayJointRecord n)) (hRm : Measurable R)
    (hR : ∀ᵐ ω ∂P, ∀ t, R ω t=besqArrayJointValue X W L U t ω)
    (s t : Time) (hst : s≤t) :
    Indep (MeasurableSpace.comap (fun p : C(Time,BesqArrayJointRecord n) =>
      (p t).2.2.2-(p s).2.2.2) inferInstance)
      (canonicalFiltration (E := BesqArrayJointRecord n) s) (P.map R) := by
  let := h.1
  let ℱ := halfArrayDriverFiltration W (X 0) h.2.1 h.2.2.1
  let J := h.filteredArrayEquation
  let flat (v : HalfArray n) (i : Particle n) := v i.1 i.2
  have hflat : Measurable flat := Measurable.of_eval fun i =>
    (measurable_pi_apply i.2).comp (measurable_pi_apply i.1)
  have hBase := halfArrayDriverFiltration_vector_increment_indep_restart W (X 0)
    h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 hst
  have hFlat := indep_of_indep_of_le_left hBase
    (MeasurableSpace.comap_le_comap_of_eq_comp flat hflat
      (show (fun ω i => W t ω i.1 i.2-W s ω i.1 i.2)=flat ∘ (fun ω => W t ω-W s ω) from rfl))
  let H (ω : Ω) (r : Iic s) := besqArrayJointValue X W L U r.val ω
  have hXm (r : Iic s) : Measurable[ℱ s] (X r.val) := ((J.adapted r.val).mono (ℱ.mono r.property)).measurable
  have hLm (r : Iic s) : Measurable[ℱ s] (L r.val) := ((J.lower_adapted r.val).mono (ℱ.mono r.property)).measurable
  have hUm (r : Iic s) : Measurable[ℱ s] (U r.val) := ((J.upper_adapted r.val).mono (ℱ.mono r.property)).measurable
  have hWm (r : Iic s) : Measurable[ℱ s] (W r.val) := ((J.driver_adapted r.val).mono (ℱ.mono r.property)).measurable
  have hHm : Measurable[ℱ s] H := by
    letI : MeasurableSpace Ω := ℱ s
    exact Measurable.of_eval fun r => (hXm r).prodMk
      ((Measurable.of_eval fun i : Particle n => (measurable_pi_apply i.2).comp
        ((measurable_pi_apply i.1).comp (hLm r))).prodMk
      ((Measurable.of_eval fun i : Particle n => (measurable_pi_apply i.2).comp
        ((measurable_pi_apply i.1).comp (hUm r))).prodMk
      (Measurable.of_eval fun i : Particle n => (measurable_pi_apply i.2).comp
        ((measurable_pi_apply i.1).comp (hWm r)))))
  have hNative : IndepFun (fun ω (i : Particle n) => W t ω i.1 i.2-W s ω i.1 i.2) H P :=
    indep_of_indep_of_le_right hFlat hHm.comap_le
  let f (p : C(Time,BesqArrayJointRecord n)) := (p t).2.2.2-(p s).2.2.2
  let g (p : C(Time,BesqArrayJointRecord n)) (r : Iic s) := p r.val
  have hfm : Measurable f := (ContinuousMap.measurable_eval t).snd.snd.snd.sub
    (ContinuousMap.measurable_eval s).snd.snd.snd
  have hgm : Measurable g := Measurable.of_eval fun r => ContinuousMap.measurable_eval r.val
  have hf : (fun ω i => W t ω i.1 i.2-W s ω i.1 i.2)=ᵐ[P] f ∘ R := by
    filter_upwards [hR] with ω hw
    simp only [f,Function.comp_apply,hw,besqArrayJointValue]
    rfl
  have hg : H=ᵐ[P] g ∘ R := hR.mono fun ω hw => funext fun r => (hw r.val).symm
  have hi := hNative.congr hf hg
  rw [canonicalFiltration_eq_comap]
  apply (indepFun_iff_map_prod_eq_prod_map_map hfm.aemeasurable hgm.aemeasurable).2
  rw [Measure.map_map (hfm.prodMk hgm) hRm,Measure.map_map hfm hRm,Measure.map_map hgm hRm]
  exact hi.map_prod_eq_prod_map_map (hfm.comp hRm).aemeasurable (hgm.comp hRm).aemeasurable

/-- Exact native centered tails yield whole-vector independence in the full
canonical joint history, including the anchored initial time. -/
theorem besq_array_origin_joint_vector_increment_indep
    {n : ℕ} {hn : 0<n} {δ : ℝ} {μ : ClosedChamber n}
    (A : ∀ a : PositiveTime, BesqGibbsArrayTail hn δ μ a)
    (R : ∀ a : PositiveTime, BesqGibbsArraySample n → C(Time,BesqArrayJointRecord n))
    (hRm : ∀ a, Measurable (R a))
    (hR : ∀ a, ∀ᵐ ω ∂(A a).measure, ∀ t,
      R a ω t=besqArrayJointValue (A a).position (A a).driver (A a).lowerPush (A a).upperPush t ω)
    (Q : Measure C(Time,BesqArrayJointRecord n)) [IsProbabilityMeasure Q]
    (hInit : ∀ᵐ p ∂Q, p 0=(0,0))
    (hTail : ∀ a : PositiveTime, Q.map (shiftCentered a.val)=(A a).measure.map (R a)) :
    ∀ s t : Time, s≤t → Indep
      (MeasurableSpace.comap (fun p : C(Time,BesqArrayJointRecord n) =>
        (p t).2.2.2-(p s).2.2.2) inferInstance)
      (canonicalFiltration (E := BesqArrayJointRecord n) s) Q := by
  intro s t hst
  let a := InterlacingDiffusions.Reflection.initialContactTime
  have hPos := InterlacingDiffusions.Reflection.initialContactTime_pos
  let D (u : Time) (p : C(Time,BesqArrayJointRecord n)) := (p u).2.2.2
  have hD (u : Time) : Measurable (D u) := (ContinuousMap.measurable_eval u).snd.snd.snd
  apply indep_canonicalFiltration_of_centered_restarts Q (0 : HalfArray n) hInit a
    InterlacingDiffusions.Reflection.initialContactTime_antitone
    InterlacingDiffusions.Reflection.initialContactTime_tendsto s (fun p => D t p-D s p)
    ((hD t).sub (hD s))
  intro k hk
  let T : C(Time,BesqArrayJointRecord n) → C(Time,BesqArrayJointRecord n) := shiftCentered (a k)
  let f (p : C(Time,BesqArrayJointRecord n)) := D (t-a k) p-D (s-a k) p
  let g (p : C(Time,BesqArrayJointRecord n)) (r : Iic (s-a k)) := p r.val
  have hTm : Measurable T := measurable_shiftCentered _
  have hfm : Measurable f := (hD _).sub (hD _)
  have hgm : Measurable g := Measurable.of_eval fun r => ContinuousMap.measurable_eval r.val
  have he (p : C(Time,BesqArrayJointRecord n)) : f (T p)=D t p-D s p := by
    funext i
    dsimp [f,T,D,shiftCentered,recenter,shift]
    simp only [add_zero,add_tsub_cancel_of_le (hk.trans hst),add_tsub_cancel_of_le hk]
    abel
  have hi := (A ⟨a k,hPos k⟩).reflected.jointRecord_vector_increment_indep
    (R _) (hRm _) (hR _) (s-a k) (t-a k) (tsub_le_tsub_right hst _)
  rw [← hTail ⟨a k,hPos k⟩,canonicalFiltration_eq_comap] at hi
  have hi' : IndepFun f g (Q.map T) := hi
  have hm := hi'.map_prod_eq_prod_map_map hfm.aemeasurable hgm.aemeasurable
  rw [Measure.map_map (hfm.prodMk hgm) hTm,Measure.map_map hfm hTm,Measure.map_map hgm hTm] at hm
  have hp := (indepFun_iff_map_prod_eq_prod_map_map (hfm.comp hTm).aemeasurable (hgm.comp hTm).aemeasurable).2 hm
  rw [centeredHistory_eq_comap_restart _ _ hk,canonicalFiltration_eq_comap,MeasurableSpace.comap_comp]
  change IndepFun (fun p => D t p-D s p) (g ∘ T) Q
  exact (funext he : f ∘ T=_).symm ▸ hp

/-- The literal whole driver family has the original constructed independent
Brownian path law; positions and both regulators remain on the sample space. -/
theorem besq_array_origin_joint_driver_family_law {n : ℕ}
    (Q : Measure C(Time,BesqArrayJointRecord n))
    (G : ConstructedBrownianDriverSpace (Particle n) → C(Time,Particle n → ℝ))
    (hGm : Measurable G)
    (hG : ∀ᵐ ω ∂constructedBrownianDriverMeasure (Particle n), ∀ t i,
      G ω t i=constructedBrownianDriver (Particle n) i t ω)
    (hDlaw : Q.map besqArrayDriverRecord=(constructedBrownianDriverMeasure (Particle n)).map G) :
    Q.map (fun p (i : Particle n) (t : Time) => (p t).2.2.2 i)=
      (constructedBrownianDriverMeasure (Particle n)).map
        (fun ω (i : Particle n) (t : Time) => constructedBrownianDriver (Particle n) i t ω) := by
  let read (v : C(Time,Particle n → ℝ)) (i : Particle n) (t : Time) := v t i
  have hm : Measurable read := Measurable.of_eval fun i => Measurable.of_eval fun t =>
    (measurable_pi_apply i).comp (ContinuousMap.measurable_eval t)
  rw [show (fun p (i : Particle n) (t : Time) => (p t).2.2.2 i)=read ∘ besqArrayDriverRecord from rfl,
    ← Measure.map_map hm measurable_besqArrayDriverRecord,hDlaw,Measure.map_map hm hGm]
  apply Measure.map_congr
  filter_upwards [hG] with ω hw
  exact funext fun i => funext fun t => hw t i

/-- The actual joint-record drivers are independent Brownian motions,
strongly adapted to the full joint canonical history. -/
theorem besq_array_origin_joint_brownian {n : ℕ}
    (Q : Measure C(Time,BesqArrayJointRecord n)) [IsProbabilityMeasure Q]
    (G : ConstructedBrownianDriverSpace (Particle n) → C(Time,Particle n → ℝ))
    (hGm : Measurable G)
    (hG : ∀ᵐ ω ∂constructedBrownianDriverMeasure (Particle n), ∀ t i,
      G ω t i=constructedBrownianDriver (Particle n) i t ω)
    (hDlaw : Q.map besqArrayDriverRecord=(constructedBrownianDriverMeasure (Particle n)).map G) :
    (∀ i : Particle n, IsBrownianReal (fun t p => (p t).2.2.2 i) Q) ∧
      iIndepFun (fun (i : Particle n) p (t : Time) => (p t).2.2.2 i) Q ∧
      StronglyAdapted (canonicalFiltration (E := BesqArrayJointRecord n))
        (fun t p => (p t).2.2.2) := by
  let β := constructedBrownianDriverMeasure (Particle n)
  let : IsProbabilityMeasure β := constructedBrownianDriverMeasure_probability _
  let X (i : Particle n) (p : C(Time,BesqArrayJointRecord n)) (t : Time) := (p t).2.2.2 i
  let Y (i : Particle n) (ω : ConstructedBrownianDriverSpace (Particle n)) (t : Time) :=
    constructedBrownianDriver (Particle n) i t ω
  have hXm (i : Particle n) : Measurable (X i) := Measurable.of_eval fun t =>
    (measurable_pi_apply i).comp (ContinuousMap.measurable_eval t).snd.snd.snd
  have hYm (i : Particle n) : Measurable (Y i) := Measurable.of_eval fun t =>
    (((constructedBrownianDrivers_contract (Particle n)).2.1 i t).mono
      ((constructedBrownianDriverFiltration (Particle n)).le t)).measurable
  have hID : IdentDistrib (fun p i => X i p) (fun ω i => Y i ω) Q β :=
    ⟨(Measurable.of_eval hXm).aemeasurable,(Measurable.of_eval hYm).aemeasurable,
      besq_array_origin_joint_driver_family_law Q G hGm hG hDlaw⟩
  have hi (i : Particle n) := hID.comp (measurable_pi_apply i)
  refine ⟨?_,?_,?_⟩
  · intro i
    refine ⟨⟨fun I => ?_⟩,ae_of_all _ fun p =>
      (continuous_apply i).comp (p.continuous.snd.snd.snd)⟩
    have hm : Measurable (fun v : Time → ℝ => I.restrict v) := Measurable.of_eval fun t => measurable_pi_apply t.val
    exact ((hi i).comp hm).symm.hasLaw (((constructedBrownianDrivers_contract (Particle n)).1 i).hasLaw I)
  · apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hXm i).aemeasurable)).2
    rw [hID.map_eq,(constructedBrownianDrivers_iIndepFun_paths (Particle n)).map_fun_eq_pi_map
      (fun i => (hYm i).aemeasurable)]
    congr 1
    funext i
    exact (hi i).map_eq.symm
  · intro t
    have heval : Measurable[canonicalFiltration (E := BesqArrayJointRecord n) t]
        (fun p : C(Time,BesqArrayJointRecord n) => p t) := by
      rw [canonicalFiltration_eq_comap]
      have hm : Measurable (fun v : Iic t → BesqArrayJointRecord n => v ⟨t,le_rfl⟩) := measurable_pi_apply _
      exact hm.comp (Measurable.of_comap_le le_rfl)
    exact heval.snd.snd.snd.stronglyMeasurable

/-- Whole-vector freshness implies freshness of every original driver in
the same full joint history. -/
theorem besq_array_joint_scalar_increment_indep_of_vector {n : ℕ}
    (Q : Measure C(Time,BesqArrayJointRecord n))
    (hV : ∀ s t : Time, s≤t → Indep
      (MeasurableSpace.comap (fun p : C(Time,BesqArrayJointRecord n) =>
        (p t).2.2.2-(p s).2.2.2) inferInstance)
      (canonicalFiltration (E := BesqArrayJointRecord n) s) Q) :
    ∀ (i : Particle n) (s t : Time), s≤t → Indep
      (MeasurableSpace.comap (fun p : C(Time,BesqArrayJointRecord n) =>
        (p t).2.2.2 i-(p s).2.2.2 i) inferInstance)
      (canonicalFiltration (E := BesqArrayJointRecord n) s) Q := by
  intro i s t hst
  apply indep_of_indep_of_le_left (hV s t hst)
  exact MeasurableSpace.comap_le_comap_of_eq_comp (fun v : Particle n → ℝ => v i)
    (measurable_pi_apply i) rfl

end MatrixBMDrift
