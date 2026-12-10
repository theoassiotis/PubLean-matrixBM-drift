module
public import MatrixBMDrift.Section5BesqArrayOriginJointMonotone
public import MatrixBMDrift.Section5BesqArrayOriginJointNoise
public import MatrixBMDrift.Section5BesqArrayRestartShells

/-! Native linear expected push bounds imply finite separate punctured
push accumulation and measurable attachment of the actual joint record. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions InterlacingDiffusions.Stochastic PositiveTimePathLaw
namespace MatrixBMDrift
local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

abbrev besqJointRestartTime := InterlacingDiffusions.Reflection.initialContactTime
abbrev besqJointRestartTime_pos := InterlacingDiffusions.Reflection.initialContactTime_pos

def besqJointPushValue {n : ℕ} (lower : Bool) (i : Particle n) (z : BesqArrayJointRecord n) : ℝ :=
  if lower then z.2.1 i else z.2.2.1 i

def besqJointShellPayoff {n : ℕ} (lower : Bool) (i : Particle n) (k : ℕ)
    (p : C(PositiveTime,BesqArrayJointRecord n)) : ℝ≥0∞ :=
  ENNReal.ofReal (besqJointPushValue lower i (p ⟨besqJointRestartTime k,besqJointRestartTime_pos k⟩)-
    besqJointPushValue lower i (p ⟨besqJointRestartTime (k+1),besqJointRestartTime_pos (k+1)⟩))

@[fun_prop] theorem measurable_besqJointShellPayoff {n : ℕ} (lower : Bool) (i : Particle n) (k : ℕ) :
    Measurable (besqJointShellPayoff lower i k) := by
  cases lower <;> unfold besqJointShellPayoff besqJointPushValue <;> fun_prop

/-- Exact centered tails transport each literal punctured shell payoff to
its actual native lower/upper push at the elapsed shell length. -/
theorem lintegral_besqJointShellPayoff_eq_native
    {n : ℕ} {hn : 0<n} {δ : ℝ} {μ : ClosedChamber n}
    (A : ∀ a : PositiveTime, BesqGibbsArrayTail hn δ μ a)
    (R : ∀ a : PositiveTime, BesqGibbsArraySample n → C(Time,BesqArrayJointRecord n))
    (hRm : ∀ a, Measurable (R a))
    (hR : ∀ a, ∀ᵐ ω ∂(A a).measure, ∀ t,
      R a ω t=besqArrayJointValue (A a).position (A a).driver (A a).lowerPush (A a).upperPush t ω)
    (ν : Measure C(PositiveTime,BesqArrayJointRecord n))
    (hTail : ∀ a, ν.map (restrictCentered a)=(A a).measure.map (R a))
    (lower : Bool) (i : Particle n) (k : ℕ) :
    let r : PositiveTime := ⟨besqJointRestartTime (k+1),besqJointRestartTime_pos (k+1)⟩
    let d := besqJointRestartTime k-besqJointRestartTime (k+1)
    (∫⁻ p, besqJointShellPayoff lower i k p ∂ν)=
      ∫⁻ ω, ENNReal.ofReal (if lower then (A r).lowerPush d ω i.1 i.2 else (A r).upperPush d ω i.1 i.2) ∂(A r).measure := by
  dsimp only
  let r : PositiveTime := ⟨besqJointRestartTime (k+1),besqJointRestartTime_pos (k+1)⟩
  let d := besqJointRestartTime k-besqJointRestartTime (k+1)
  let obs (p : C(Time,BesqArrayJointRecord n)) := ENNReal.ofReal (besqJointPushValue lower i (p d))
  have hm : Measurable obs := by cases lower <;> unfold obs besqJointPushValue <;> fun_prop
  have he : (fun p => besqJointShellPayoff lower i k p)=obs ∘ restrictCentered r := by
    funext p
    have ht : (⟨r.val+d,r.property.trans_le (show r.val≤r.val+d from le_self_add)⟩ : PositiveTime)=
        ⟨besqJointRestartTime k,besqJointRestartTime_pos k⟩ :=
      Subtype.ext (add_tsub_cancel_of_le (InterlacingDiffusions.Reflection.initialContactTime_antitone (Nat.le_succ k)))
    cases lower <;> simp [besqJointShellPayoff,obs,besqJointPushValue,restrictCentered,recenter_apply,
      PositiveTimePathLaw.restrict_apply,ht,r,d]
  rw [he]
  change (∫⁻ p, obs (restrictCentered r p) ∂ν)=_
  rw [← lintegral_map hm (measurable_restrictCentered r),hTail,
    lintegral_map hm (hRm r)]
  apply lintegral_congr_ae
  filter_upwards [hR r] with ω hr
  cases lower <;> simp [obs,besqJointPushValue,hr,besqArrayJointValue,r,d]

private theorem tsum_linear_shell_bound
    (C : ℝ≥0∞) (hC : C≠∞) (f : ℕ → ℝ≥0∞)
    (hf : ∀ k, f k≤C*(besqJointRestartTime k-besqJointRestartTime (k+1))) :
    (∑' k, f k)<∞ := by
  have hAnti := InterlacingDiffusions.Reflection.initialContactTime_antitone
  have hSum (m : ℕ) : ∑ k ∈ Finset.range m, (besqJointRestartTime k-besqJointRestartTime (k+1))=
      besqJointRestartTime 0-besqJointRestartTime m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,ih]
      exact tsub_add_tsub_cancel (hAnti (Nat.zero_le m)) (hAnti (Nat.le_succ m))
  apply lt_of_le_of_lt (ENNReal.tsum_le_of_sum_range_le (c := C*(besqJointRestartTime 0)) ?_)
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hC) ENNReal.coe_lt_top)
  intro m
  calc
    ∑ k ∈ Finset.range m, f k ≤ ∑ k ∈ Finset.range m, C*(besqJointRestartTime k-besqJointRestartTime (k+1)) :=
      Finset.sum_le_sum fun k _ => hf k
    _ = C*(∑ k ∈ Finset.range m, (besqJointRestartTime k-besqJointRestartTime (k+1)) : ℝ≥0) := by
      rw [← Finset.mul_sum]
      congr 1
      simp
    _ ≤ C*(besqJointRestartTime 0) := by
      rw [hSum]
      gcongr
      exact tsub_le_self

/-- The sole analytic premise is a common finite linear expected bound for
the ACTUAL native lower and upper shell pushes. Exact tail transport and
summable shell telescoping then prove both finite accumulation hypotheses. -/
theorem besq_array_origin_joint_finite_pushes_of_linear_tail_bound
    {n : ℕ} {hn : 0<n} {δ : ℝ} {μ : ClosedChamber n}
    (A : ∀ a : PositiveTime, BesqGibbsArrayTail hn δ μ a)
    (R : ∀ a : PositiveTime, BesqGibbsArraySample n → C(Time,BesqArrayJointRecord n))
    (hRm : ∀ a, Measurable (R a))
    (hR : ∀ a, ∀ᵐ ω ∂(A a).measure, ∀ t,
      R a ω t=besqArrayJointValue (A a).position (A a).driver (A a).lowerPush (A a).upperPush t ω)
    (ν : Measure C(PositiveTime,BesqArrayJointRecord n))
    (hTail : ∀ a, ν.map (restrictCentered a)=(A a).measure.map (R a))
    (C : ℝ≥0∞) (hC : C≠∞)
    (hBound : ∀ (lower : Bool) (i : Particle n) (k : ℕ),
      let r : PositiveTime := ⟨besqJointRestartTime (k+1),besqJointRestartTime_pos (k+1)⟩
      let d := besqJointRestartTime k-besqJointRestartTime (k+1)
      (∫⁻ ω, ENNReal.ofReal (if lower then (A r).lowerPush d ω i.1 i.2 else (A r).upperPush d ω i.1 i.2) ∂(A r).measure)≤C*d) :
    ∀ᵐ p ∂ν, ∀ i : Particle n,
      BddBelow (range (fun k => (p ⟨besqJointRestartTime k,besqJointRestartTime_pos k⟩).2.1 i)) ∧
      BddBelow (range (fun k => (p ⟨besqJointRestartTime k,besqJointRestartTime_pos k⟩).2.2.1 i)) := by
  have hSum (lower : Bool) (i : Particle n) : (∑' k, ∫⁻ p, besqJointShellPayoff lower i k p ∂ν)<∞ := by
    apply tsum_linear_shell_bound C hC
    intro k
    rw [lintegral_besqJointShellPayoff_eq_native A R hRm hR ν hTail lower i k]
    simpa only [ENNReal.coe_sub] using hBound lower i k
  apply besqArrayJointRecord_finite_pushes_of_summable_shells (𝒞 := Unit) ν besqJointRestartTime
    InterlacingDiffusions.Reflection.initialContactTime_antitone besqJointRestartTime_pos
    (besq_array_origin_joint_push_monotone A R hRm hR ν hTail)
    (fun i _ k => besqJointShellPayoff true i k) (fun i _ k => besqJointShellPayoff false i k)
    (fun i _ k => measurable_besqJointShellPayoff true i k)
    (fun i _ k => measurable_besqJointShellPayoff false i k)
    (fun i _ => hSum true i) (fun i _ => hSum false i)
  · intro i
    exact ae_of_all _ fun _ => ⟨(),0,fun _ _ => rfl⟩
  · intro i
    exact ae_of_all _ fun _ => ⟨(),0,fun _ _ => rfl⟩

/-- The analytic input in native-tail form, separated from all algebraic
and measurable attachment arguments. -/
def BesqJointNativeLinearPushBound {n : ℕ} {hn : 0<n} {δ : ℝ} {μ : ClosedChamber n}
    (A : ∀ a : PositiveTime, BesqGibbsArrayTail hn δ μ a) (C : ℝ≥0∞) : Prop :=
  ∀ (lower : Bool) (i : Particle n) (k : ℕ),
    let r : PositiveTime := ⟨besqJointRestartTime (k+1),besqJointRestartTime_pos (k+1)⟩
    let d := besqJointRestartTime k-besqJointRestartTime (k+1)
    (∫⁻ ω, ENNReal.ofReal (if lower then (A r).lowerPush d ω i.1 i.2 else (A r).upperPush d ω i.1 i.2) ∂(A r).measure)≤C*d

private theorem besqJoint_shiftCentered_shift {n : ℕ}
    (d e : Time) (p : C(Time,BesqArrayJointRecord n)) :
    shiftCentered d (shiftCentered e p)=shiftCentered (e+d) p := by
  ext t <;> simp [shiftCentered,recenter_apply,shift_apply,add_assoc,sub_sub_sub_cancel_right]

/-- A finite actual native linear push bound attaches BOTH separate pushes,
positions and the already recovered original driver. Every positive centered
joint law is preserved exactly, not only the countable restart subfamily. -/
theorem besq_array_origin_joint_attach_of_linear_tail_bound
    {n : ℕ} {hn : 0<n} {δ : ℝ} {μ : ClosedChamber n}
    (A : ∀ a : PositiveTime, BesqGibbsArrayTail hn δ μ a)
    (R : ∀ a : PositiveTime, BesqGibbsArraySample n → C(Time,BesqArrayJointRecord n))
    (hRm : ∀ a, Measurable (R a))
    (hR : ∀ a, ∀ᵐ ω ∂(A a).measure, ∀ t,
      R a ω t=besqArrayJointValue (A a).position (A a).driver (A a).lowerPush (A a).upperPush t ω)
    (ν : Measure C(PositiveTime,BesqArrayJointRecord n))
    (hTail : ∀ a, ν.map (restrictCentered a)=(A a).measure.map (R a))
    (hPosLimit : ∀ᵐ p ∂ν, Tendsto (fun t : PositiveTime => (p t).1) zeroGerm (𝓝 (0 : HalfArray n)))
    (D : C(PositiveTime,BesqArrayJointRecord n) → C(Time,Particle n → ℝ)) (hDm : Measurable D)
    (hD0 : ∀ p, D p 0=0)
    (hD : ∀ᵐ p ∂ν, ∀ t : PositiveTime, (p t).2.2.2=D p t.val-D p (besqJointRestartTime 0))
    (C : ℝ≥0∞) (hC : C≠∞) (hBound : BesqJointNativeLinearPushBound A C) :
    ∃ F : C(PositiveTime,BesqArrayJointRecord n) → C(Time,BesqArrayJointRecord n),
      Measurable F ∧
      (∀ᵐ p ∂ν, (F p 0).1=0 ∧ (F p 0).2=0 ∧ BesqJointPushMonotone (F p) ∧
        (∀ t : PositiveTime, (F p t.val).1=(p t).1) ∧
        (∀ a : PositiveTime, shiftCentered a.val (F p)=restrictCentered a p)) ∧
      (∀ a : PositiveTime, (ν.map F).map (shiftCentered a.val)=(A a).measure.map (R a)) ∧
      (∀ p t, (F p t).2.2.2=D p t) := by
  have hFinite := besq_array_origin_joint_finite_pushes_of_linear_tail_bound A R hRm hR ν hTail C hC hBound
  have hMono := besq_array_origin_joint_push_monotone A R hRm hR ν hTail
  have hDa : ∀ᵐ p ∂ν, D p 0=0 ∧ ∀ t : PositiveTime,
      (p t).2.2.2=D p t.val-D p (besqJointRestartTime 0) :=
    hD.mono fun p hp => ⟨hD0 p,hp⟩
  obtain ⟨F,hFm,hAttach,hFLaw,hFDriver⟩ := besqArrayJointRecord_attach_of_finite_pushes ν 0 hPosLimit
    besqJointRestartTime InterlacingDiffusions.Reflection.initialContactTime_antitone besqJointRestartTime_pos
    InterlacingDiffusions.Reflection.initialContactTime_tendsto hMono hFinite D hDm hDa
  have hAll : ∀ᵐ p ∂ν, (F p 0).1=0 ∧ (F p 0).2=0 ∧ BesqJointPushMonotone (F p) ∧
      (∀ t : PositiveTime, (F p t.val).1=(p t).1) ∧
      (∀ a : PositiveTime, shiftCentered a.val (F p)=restrictCentered a p) := by
    filter_upwards [hAttach] with p hp
    refine ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,?_⟩
    intro a
    obtain ⟨k,hk⟩ := exists_restart_lt besqJointRestartTime
      InterlacingDiffusions.Reflection.initialContactTime_tendsto a
    have ht := besqJoint_shiftCentered_shift (a.val-besqJointRestartTime k) (besqJointRestartTime k) (F p)
    rw [add_tsub_cancel_of_le hk.le] at ht
    rw [← ht,hp.2.2.2.2 k]
    exact besqJoint_restrictCentered_shift ⟨besqJointRestartTime k,besqJointRestartTime_pos k⟩ a hk.le p
  refine ⟨F,hFm,hAll,?_,hFDriver⟩
  intro a
  rw [Measure.map_map (measurable_shiftCentered _) hFm,← hTail a]
  exact Measure.map_congr (hAll.mono fun p hp => hp.2.2.2.2 a)

end MatrixBMDrift
