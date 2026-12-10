module

public import MatrixBMDrift.Section4StrongBesqRows
public import MatrixBMDrift.Section4StrongRowReadout
public import MatrixBMDrift.BesqSection4EqualSupplied
public import MatrixBMDrift.BesqSection4UnequalSupplied
import Mathlib.Tactic

/-! The constructed rows enter the actual supplied pair-law theorem
before upper strictness is known. Only positivity and weak ordering are
used to build the reflected input; the pair-law theorem proves strictness. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace MatrixBMDrift

/-- Extract the simultaneous upper strictness which is a conclusion of
the actual two-level projection theorem. -/
theorem HasTwoLevelProjection.ae_upper_positiveChamber
    {Ω : Type*} [MeasurableSpace Ω] {m r : ℕ} {P : Measure Ω}
    {X : Time → Ω → Row r} {Y : Time → Ω → Row m}
    {M : Measure (Row m)} {link : Row m → Measure (Row r)}
    {d : Time → Row m → Row m → ℝ} (h : HasTwoLevelProjection P X Y M link d) :
    ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ positiveChamber m := by
  obtain ⟨_,_,_,_,hStrict,_⟩ := h
  exact hStrict

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration Time mΩ} {a b σ : ℝ → ℝ} {n : ℕ}

/-- Positive scalar domain and equal moving-wall incidence imply the
weak row geometry needed before the stochastic noncollision argument. -/
theorem Section4StrongRow.weakPositive_equal
    {B : Fin (n+1) → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {ξ : Ω → Row (n+1)} {Y : Time → Ω → Row (n+1)}
    (U : Section4StrongRow P B hB ℱ hBa hind σ b (Ioi 0)
      (InterlacingWallIndices.equal (n+1)) ξ Y) :
    ∀ᵐ ω ∂P, ∀ t, weakPositiveRow (U.path t ω) := by
  have hInc := MultilevelOriginalRowPrefix.allTime_ranked_incidence
    (fun T => U.equation (fun _ => T))
  filter_upwards [U.domain,hInc] with ω hDom hi t
  refine ⟨hDom t,Fin.monotone_iff_le_succ.mpr fun i => ?_⟩
  exact ((hi t).2 i.castSucc i.succ
    (InterlacingWallIndices.equal_upper_of_succ (by simp))).trans
      ((hi t).1 i.succ i.succ (InterlacingWallIndices.equal_lower _))

/-- Positive scalar domain and unequal incidence already imply weak
ordering; no upper noncollision conclusion is assumed here. -/
theorem Section4StrongRow.weakPositive_unequal
    {B : Fin (n+2) → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {ξ : Ω → Row (n+2)} {Y : Time → Ω → Row (n+1)}
    (U : Section4StrongRow P B hB ℱ hBa hind σ b (Ioi 0)
      (InterlacingWallIndices.unequal (n+1)) ξ Y) :
    ∀ᵐ ω ∂P, ∀ t, weakPositiveRow (U.path t ω) := by
  have hInc := MultilevelOriginalRowPrefix.allTime_ranked_incidence
    (fun T => U.equation (fun _ => T))
  filter_upwards [U.domain,hInc] with ω hDom hi t
  refine ⟨hDom t,Fin.monotone_iff_le_succ.mpr fun i => ?_⟩
  exact ((hi t).2 i.castSucc i (InterlacingWallIndices.unequal_upper_castSucc i)).trans
    ((hi t).1 i.succ i (InterlacingWallIndices.unequal_lower_succ i))

/-- The actual equal row obtains its projection, full-history posterior
and all-time strictness from Gibbs/autonomous lower input. The upper row
is only weakly ordered in the input to the supplied theorem. -/
theorem Section4StrongRow.equal_besq_projection_and_history
    {ν θ : ℝ} (hν : 0 ≤ ν) (rate : Row (n+1)) (hrate : orderedParametersBelow rate θ)
    {B : Fin (n+1) → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {ξ : Ω → Row (n+1)} {Y : Time → Ω → Row (n+1)}
    (U : Section4StrongRow P B hB ℱ hBa hind (fun z => Real.sqrt (2*(2*z)))
      (wideBesqDualDrift ν θ) (Ioi 0) (InterlacingWallIndices.equal (n+1)) ξ Y)
    (D : DiffusionFamily) (ha : D.a=fun z => 2*z) (hb : D.b=fun _ => 2*(ν+1))
    (hp : D.p=besqDensity ν) (hψ : D.eigenfunction=besselPhi ν)
    (M : Measure (Row (n+1))) [IsProbabilityMeasure M]
    (hM : M (positiveChamber (n+1))ᶜ=0)
    (hYA : StronglyAdapted ℱ Y)
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) ∧ ∀ t, Y t ω ∈ positiveChamber (n+1))
    (hDriverInd : iIndepFun (fun i ω t => B i t ω) P)
    (hFresh : IndepFun (fun ω => ((fun t => Y t ω),U.path 0 ω)) (fun ω t i => B i t ω) P)
    (hRaw : ∀ t,
      let F := naturalPast Y t ⊔ naturalPast (fun t ω i => B i t ω) t ⊔
        MeasurableSpace.comap (U.path 0) inferInstance
      Measurable[F] (U.path t) ∧ Measurable[F] (U.lowerPush t) ∧ Measurable[F] (U.upperPush t))
    (L : MarkovSemigroup (Row (n+1)))
    (hAut : HasAutonomousLowerLaw P Y (U.path 0) L)
    (hDensity : HasInteriorDensity L (generalConditionedDensity D.eigenfunction D.p rate))
    (hInit : P.map (fun ω => (Y 0 ω,U.path 0 ω))=twoLevelLaw M (equalLevelLink D rate θ)) :
    HasTwoLevelProjection P Y U.path M (equalLevelLink D rate θ)
      (dualConditionedDensity D (wideBesqKilledDualDensity hν hrate.1) rate θ) ∧
    HasTwoLevelHistoryLaw P Y U.path (equalLevelLink D rate θ) := by
  have hRef := U.isReflectedAbove hYA hDriverInd hFresh hRaw U.weakPositive_equal
  have hRefD : IsReflectedAbove P Y U.path (fun t ω i => B i t ω) U.lowerPush U.upperPush
      D.a (fun z => deriv D.a z-wideDrift D.a D.b (D.eigenfunction θ) z)
      (InterlacingWallIndices.equal (n+1)).lower (InterlacingWallIndices.equal (n+1)).upper := by
    have hDrift : (fun z => deriv D.a z-wideDrift D.a D.b (D.eigenfunction θ) z)=
        wideBesqDualDrift ν θ := by
      rw [ha,hb,hψ]
      rfl
    rw [hDrift,ha]
    exact hRef
  exact wideBesqEqual_supplied_projection_and_history hν rate hrate D ha hb hp hψ M hM
    P Y U.path (fun t ω i => B i t ω) U.lowerPush U.upperPush L hY hAut hDensity hInit hRefD

/-- The corresponding unequal step concludes strictness of the newly
constructed upper row from the same exact Gibbs/autonomy inputs. -/
theorem Section4StrongRow.unequal_besq_projection_and_history
    {ν θ : ℝ} (hν : 0 ≤ ν) (rate : Row (n+1)) (hrate : orderedParametersBelow rate θ)
    {B : Fin (n+2) → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {ξ : Ω → Row (n+2)} {Y : Time → Ω → Row (n+1)}
    (U : Section4StrongRow P B hB ℱ hBa hind (fun z => Real.sqrt (2*(2*z)))
      (wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν θ))
      (Ioi 0) (InterlacingWallIndices.unequal (n+1)) ξ Y)
    (D : DiffusionFamily) (ha : D.a=fun z => 2*z) (hb : D.b=fun _ => 2*(ν+1))
    (hp : D.p=besqDensity ν) (hψ : D.eigenfunction=besselPhi ν)
    (M : Measure (Row (n+2))) [IsProbabilityMeasure M]
    (hM : M (positiveChamber (n+2))ᶜ=0)
    (hYA : StronglyAdapted ℱ Y)
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) ∧ ∀ t, Y t ω ∈ positiveChamber (n+1))
    (hDriverInd : iIndepFun (fun i ω t => B i t ω) P)
    (hFresh : IndepFun (fun ω => ((fun t => Y t ω),U.path 0 ω)) (fun ω t i => B i t ω) P)
    (hRaw : ∀ t,
      let F := naturalPast Y t ⊔ naturalPast (fun t ω i => B i t ω) t ⊔
        MeasurableSpace.comap (U.path 0) inferInstance
      Measurable[F] (U.path t) ∧ Measurable[F] (U.lowerPush t) ∧ Measurable[F] (U.upperPush t))
    (L : MarkovSemigroup (Row (n+1)))
    (hAut : HasAutonomousLowerLaw P Y (U.path 0) L)
    (hDensity : HasInteriorDensity L
      (dualConditionedDensity D (wideBesqKilledDualDensity hν hrate.1) rate θ))
    (hInit : P.map (fun ω => (Y 0 ω,U.path 0 ω))=twoLevelLaw M (unequalLevelLink D rate θ)) :
    HasTwoLevelProjection P Y U.path M (unequalLevelLink D rate θ)
      (generalConditionedDensity D.eigenfunction D.p (appendParameter rate θ)) ∧
    HasTwoLevelHistoryLaw P Y U.path (unequalLevelLink D rate θ) := by
  have hRef := U.isReflectedAbove hYA hDriverInd hFresh hRaw U.weakPositive_unequal
  have hRefD : IsReflectedAbove P Y U.path (fun t ω i => B i t ω) U.lowerPush U.upperPush
      D.a (wideDrift D.a D.b (D.eigenfunction θ))
      (InterlacingWallIndices.unequal (n+1)).lower (InterlacingWallIndices.unequal (n+1)).upper := by
    simpa only [ha,hb,hψ] using hRef
  exact wideBesqUnequal_supplied_projection_and_history hν rate hrate D ha hb hp hψ M hM
    P Y U.path (fun t ω i => B i t ω) U.lowerPush U.upperPush L hY hAut hDensity hInit hRefD

end MatrixBMDrift
