module
public import MatrixBMDrift.Section5BesqArrayOriginJointAttachment
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedWindowContacts
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic PositiveTimePathLaw
namespace MatrixBMDrift

private theorem isClosed_joint_wallRegulator {E : Type*} [TopologicalSpace E]
    (x k : C(E,ℝ)) (wall : Option C(E,ℝ)) :
    IsClosed {p : C(Time,E) | IsWallRegulator (fun t => x (p t))
      (wall.map fun b t => b (p t)) (fun t => k (p t))} := by
  have hz : IsClosed {p : C(Time,E) | k (p 0)=0} := isClosed_eq (by fun_prop) continuous_const
  have hm : IsClosed {p : C(Time,E) | Monotone (fun t => k (p t))} := by
    simp only [Monotone,Set.setOf_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)
  cases wall with
  | none =>
    have he : {p : C(Time,E) | IsWallRegulator (fun t => x (p t))
        ((none : Option C(E,ℝ)).map fun b t => b (p t)) (fun t => k (p t))}=
        {p : C(Time,E) | ∀ t, k (p t)=0} := by
      ext p
      constructor
      · exact fun h => h.2.2.2.1 rfl
      · intro h
        refine ⟨h 0,k.continuous.comp p.continuous,?_,fun _ => h,?_⟩
        · intro s t hst
          exact (h s).le.trans (h t).symm.le
        · simp
    rw [he]
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun t => isClosed_eq (by fun_prop) continuous_const
  | some b =>
    let nc (s t : Time) := {p : C(Time,E) | MapsTo p (Icc s t) {z | x z ≠ b z}}
    let eq (s t : Time) := {p : C(Time,E) | k (p t)=k (p s)}
    have hn (s t : Time) : IsOpen (nc s t) := ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc
      (isClosed_eq x.continuous b.continuous).isOpen_compl
    have heq (s t : Time) : IsClosed (eq s t) := isClosed_eq (by fun_prop) (by fun_prop)
    have he : {p : C(Time,E) | IsWallRegulator (fun t => x (p t))
        ((some b).map fun b t => b (p t)) (fun t => k (p t))}=
      {p | k (p 0)=0} ∩ {p | Monotone (fun t => k (p t))} ∩
        ⋂ s : Time, ⋂ t : Time, ⋂ (_ : s≤t), (nc s t)ᶜ ∪ eq s t := by
      ext p
      simp only [mem_inter_iff,mem_iInter,mem_union,mem_compl_iff,IsWallRegulator,
        Option.map_some,Option.mem_some_iff,Option.some.injEq,reduceCtorEq,forall_eq,forall_eq',
        false_implies,forall_const,true_and, and_true,nc,eq,MapsTo,mem_ofPred_eq,
        or_iff_not_imp_left,not_not]
      constructor
      · rintro ⟨h0,hc,hm,h⟩
        exact ⟨⟨h0,hm⟩,h⟩
      · rintro ⟨⟨h0,hm⟩,h⟩
        exact ⟨h0,k.continuous.comp p.continuous,hm,h⟩
    rw [he]
    exact (hz.inter hm).inter (isClosed_iInter fun s => isClosed_iInter fun t =>
      isClosed_iInter fun _ => (hn s t).isClosed_compl.union (heq s t))

def BesqJointRegulators {n : ℕ} (p : C(Time,BesqArrayJointRecord n)) : Prop :=
  ∀ i : Particle n,
    IsRegulator i (lowerNeighbor i) (fun t => (p t).1) (fun t => (p t).2.1 i) ∧
    IsRegulator i (upperNeighbor i) (fun t => (p t).1) (fun t => (p t).2.2.1 i)

theorem isClosed_besqJointRegulators {n : ℕ} :
    IsClosed {p : C(Time,BesqArrayJointRecord n) | BesqJointRegulators p} := by
  simp only [BesqJointRegulators,Set.setOf_forall,Set.setOf_and]
  apply isClosed_iInter
  intro i
  have h (nb : Option (ℕ × ℕ)) (push : C(BesqArrayJointRecord n,ℝ)) :
      IsClosed {p : C(Time,BesqArrayJointRecord n) |
        IsRegulator i nb (fun t => (p t).1) (fun t => push (p t))} := by
    let x : C(BesqArrayJointRecord n,ℝ) := ⟨fun z => z.1 i.1 i.2,by fun_prop⟩
    let wall : Option C(BesqArrayJointRecord n,ℝ) := nb.map fun v =>
      ⟨fun z => arrayAt z.1 v.1 v.2,(continuous_arrayAt v.1 v.2).comp continuous_fst⟩
    simpa only [IsRegulator,wall,x,Option.map_map,Function.comp_def,ContinuousMap.coe_mk] using
      isClosed_joint_wallRegulator x push wall
  exact (h (lowerNeighbor i) ⟨fun z => z.2.1 i,by fun_prop⟩).inter
    (h (upperNeighbor i) ⟨fun z => z.2.2.1 i,by fun_prop⟩)

/-- Centered deterministic shifts converge in the actual continuous-path
space to the zero-start record. -/
theorem besqJoint_shiftCentered_tendsto_zero {n : ℕ}
    (p : C(Time,BesqArrayJointRecord n)) (h0 : (p 0).2=0) :
    Tendsto (fun s : Time => shiftCentered s p) (𝓝 0) (𝓝 p) := by
  have hc : Continuous (fun s : Time => shiftCentered s p) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    simp only [Function.uncurry,shiftCentered,recenter_apply,shift_apply,add_zero]
    fun_prop
  have he : shiftCentered 0 p=p := by
    apply ContinuousMap.ext
    intro t
    simp [shiftCentered,recenter_apply,shift_apply,h0]
  simpa only [he] using (hc.continuousAt (x := 0)).tendsto

/-- Actual native reflected tails supply the original regulator predicate
simultaneously at all times, including the coalesced zero start. -/
theorem besq_array_origin_joint_regulators
    {n : ℕ} {hn : 0<n} {δ : ℝ} {μ : ClosedChamber n}
    (A : ∀ a : PositiveTime, BesqGibbsArrayTail hn δ μ a)
    (R : ∀ a : PositiveTime, BesqGibbsArraySample n → C(Time,BesqArrayJointRecord n))
    (hRm : ∀ a, Measurable (R a))
    (hR : ∀ a, ∀ᵐ ω ∂(A a).measure, ∀ t,
      R a ω t=besqArrayJointValue (A a).position (A a).driver (A a).lowerPush (A a).upperPush t ω)
    (Q : Measure C(Time,BesqArrayJointRecord n))
    (hZero : ∀ᵐ p ∂Q, (p 0).2=0)
    (hTail : ∀ a : PositiveTime, Q.map (shiftCentered a.val)=(A a).measure.map (R a)) :
    ∀ᵐ p ∂Q, BesqJointRegulators p := by
  have hm : MeasurableSet {p : C(Time,BesqArrayJointRecord n) | BesqJointRegulators p} :=
    isClosed_besqJointRegulators.measurableSet
  have hNative (a : PositiveTime) : ∀ᵐ p ∂Q, BesqJointRegulators (shiftCentered a.val p) := by
    have hN : ∀ᵐ p ∂((A a).measure.map (R a)), BesqJointRegulators p := by
      apply (ae_map_iff (hRm a).aemeasurable hm).mpr
      filter_upwards [hR a,(A a).reflected.2.2.2.2.2.2.2.1] with ω hr hg
      unfold BesqJointRegulators
      simpa only [hr,besqArrayJointValue] using hg.2.2
    rw [← hTail a] at hN
    exact (ae_map_iff (measurable_shiftCentered a.val).aemeasurable hm).mp hN
  have hSeq := ae_all_iff.mpr (fun k : ℕ => hNative ⟨besqJointRestartTime k,besqJointRestartTime_pos k⟩)
  filter_upwards [hZero,hSeq] with p h0 hp
  exact isClosed_besqJointRegulators.mem_of_tendsto
    ((besqJoint_shiftCentered_tendsto_zero p h0).comp InterlacingDiffusions.Reflection.initialContactTime_tendsto)
    (Eventually.of_forall hp)

end MatrixBMDrift
