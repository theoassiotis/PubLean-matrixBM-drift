module

public import MatrixBMDrift.Section4MovingWallCofinality
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelDriverGlueCausal
import Mathlib.Tactic

/-! Original reflected rows on a supplied Brownian basis. The upper index
and wall pattern are arbitrary; equal and unequal adjacent rows use the
same construction. Strict ordering is assumed only for the supplied lower
row. The stochastic pair law can subsequently identify upper noncollision. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace MatrixBMDrift

/-- A global original upper row, with its two original increasing pushes,
on the specified driver basis and above the specified lower physical path. -/
structure Section4StrongRow
    {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (σ b : ℝ → ℝ) (I : Set ℝ) {n : ℕ}
    (w : InterlacingWallIndices ι (Fin (n+1))) (ξ : Ω → ι → ℝ)
    (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ) where
  path : ℝ≥0 → Ω → ι → ℝ
  lowerPush : ℝ≥0 → Ω → ι → ℝ
  upperPush : ℝ≥0 → Ω → ι → ℝ
  adapted : StronglyAdapted ℱ path
  lowerPush_adapted : StronglyAdapted ℱ lowerPush
  upperPush_adapted : StronglyAdapted ℱ upperPush
  continuous : ∀ᵐ ω ∂P, Continuous (fun t => path t ω)
  lowerPush_continuous : ∀ᵐ ω ∂P, Continuous (fun t => lowerPush t ω)
  upperPush_continuous : ∀ᵐ ω ∂P, Continuous (fun t => upperPush t ω)
  initial : path 0 =ᵐ[P] ξ
  domain : ∀ᵐ ω ∂P, ∀ t i, path t ω i ∈ I
  increasing : ∀ᵐ ω ∂P, ∀ i,
    (Monotone (fun t => lowerPush t ω i) ∧ lowerPush 0 ω i = 0) ∧
    (Monotone (fun t => upperPush t ω i) ∧ upperPush 0 ω i = 0)
  originalPrefix : ∀ r : Ω → ℝ≥0,
    ∃ Q : MultilevelOriginalRowPrefix P B hB ℱ hBa hind σ b w none none
      path Y lowerPush upperPush r,
      (∀ i, StronglyAdapted ℱ (fun t ω => (Q.equation i).lowerPush ω t) ∧
        StronglyAdapted ℱ (fun t ω => (Q.equation i).upperPush ω t)) ∧
      ∀ᵐ ω ∂P, ∀ t i, (Q.equation i).lowerPush ω t = lowerPush t ω i ∧
        (Q.equation i).upperPush ω t = upperPush t ω i

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {σ a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {n : ℕ}
  {w : InterlacingWallIndices ι (Fin (n+1))} {ξ : Ω → ι → ℝ}
  {Y : ℝ≥0 → Ω → Fin (n+1) → ℝ}

namespace Section4StrongRow

variable (U : Section4StrongRow P B hB ℱ hBa hind σ b I w ξ Y)

/-- The equation certificate uses the actual global positions and both
named global regulators at every requested cutoff. -/
theorem equation (r : Ω → ℝ≥0) :
    Nonempty (MultilevelOriginalRowPrefix P B hB ℱ hBa hind σ b w none none
      U.path Y U.lowerPush U.upperPush r) := by
  obtain ⟨Q,_⟩ := U.originalPrefix r
  exact ⟨Q⟩

/-- Causal readouts retain the row's own random initial label, its own
drivers, the lower history, and both named pushes. -/
theorem original_readouts
    (E : ScalarInteriorExhaustion I c)
    (hξ : StronglyMeasurable[ℱ 0] ξ) (hYA : StronglyAdapted ℱ Y)
    (hYC : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hLower : ∀ᵐ ω ∂P, ∀ t, StrictMono (Y t ω) ∧ ∀ i, Y t ω i ∈ I)
    (L K : ℝ≥0) (hb : LipschitzOnWith L b I) (hσ : ContinuousOn σ I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → (σ x-σ y)^2 ≤ (K : ℝ)*ρ |x-y|) :
    HasOriginalReflectedRowReadouts P ξ B U.path U.lowerPush U.upperPush Y := by
  exact original_reflected_row_readouts_nonregular ℱ B hB hBa hind w ξ
    U.path U.lowerPush U.upperPush Y hξ U.adapted hYA U.continuous hYC U.initial
    E L K hb hσ hρ hNoise U.domain hLower (fun T => U.equation (fun _ => T))

end Section4StrongRow

/-- Package a cofinal original compact construction without replacing
the supplied lower row or the specified driving Brownian motions. -/
theorem exists_section4StrongRow_of_cofinal_stages
    (S : MultilevelBuildRowStages P B hB ℱ hBa hind σ b I w ξ Y none none)
    (hLife : ∀ᵐ ω ∂P, S.lifetime ω = ⊤)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) :
    Nonempty (Section4StrongRow P B hB ℱ hBa hind σ b I w ξ Y) := by
  have hReg := S.ae_global_regular hLife
  refine ⟨{
    path := S.path
    lowerPush := S.lowerPush
    upperPush := S.upperPush
    adapted := S.path_adapted
    lowerPush_adapted := S.lowerPush_adapted
    upperPush_adapted := S.upperPush_adapted
    continuous := hReg.mono fun _ h => h.1
    lowerPush_continuous := hReg.mono fun _ h => continuous_pi fun i => ((h.2 i).1).1
    upperPush_continuous := hReg.mono fun _ h => continuous_pi fun i => ((h.2 i).2).1
    initial := S.path_initial (hLife.mono fun _ h => h.symm ▸ WithTop.coe_lt_top 0)
    domain := S.ae_global_domain hLife
    increasing := hReg.mono fun _ h i => ⟨((h.2 i).1).2,((h.2 i).2).2⟩
    originalPrefix := fun r => S.exists_originalRowPrefix_with_adaptedPushes hLife hNull hY
      (fun _ h => by cases h) (fun _ h => by cases h) r }⟩

/-- Compact local coefficient bounds and the actual boundary tests give
a global original row. At the left side a moving wall at every coordinate
is an alternative to the scalar lower Feller test. -/
theorem exists_section4StrongRow_with_geometry
    [Nonempty ι]
    (G : MultilevelBuildRowGeometry I I c n none none)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hYA : StronglyAdapted ℱ Y)
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) ∧
      ∀ t, StrictMono (Y t ω) ∧ ∀ i, Y t ω i ∈ I)
    (hξ : StronglyMeasurable[ℱ 0] ξ)
    (hInit : ∀ᵐ ω ∂P, (∀ i, ξ ω i ∈ I) ∧
      (∀ i r, w.lower i=some r → Y 0 ω r ≤ ξ ω i) ∧
      (∀ i r, w.upper i=some r → ξ ω i ≤ Y 0 ω r))
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ) (L : ℝ≥0) (K : ℕ → ℝ≥0)
    (hb : ∀ j, LipschitzOnWith L b (Icc (G.outerLower j) (G.outerUpper j)))
    (hσ : ∀ j, ContinuousOn (fun z => Real.sqrt (2*a z))
      (Icc (G.outerLower j) (G.outerUpper j)))
    (hNoise : ∀ j, ∀ x ∈ Icc (G.outerLower j) (G.outerUpper j),
      ∀ y ∈ Icc (G.outerLower j) (G.outerUpper j), x ≠ y →
        (Real.sqrt (2*a x)-Real.sqrt (2*a y))^2 ≤ (K j : ℝ)*ρ |x-y|)
    (R : ScalarDiffusionRegularOn a b I) {k v : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hRight : scalarFellerUpperSigma a b I c k v = ⊤)
    (hLeft : scalarFellerLowerSigma a b I c k v = ⊤ ∨
      ∀ i, ∃ r, w.lower i=some r) :
    Nonempty (Section4StrongRow P B hB ℱ hBa hind
      (fun z => Real.sqrt (2*a z)) b I w ξ Y) := by
  obtain ⟨F⟩ := exists_multilevelBuildRowCompact (P := P) (B := B) (hB := hB)
    (hBa := hBa) (hind := hind) (w := w) (ξ := ξ) (Y := Y)
    G hNull hYA hY hξ hInit hρ L K hb hσ hNoise
  let S := F.toStages hρ L K hb hNoise
  have hLife : ∀ᵐ ω ∂P, S.lifetime ω=⊤ := by
    rcases hLeft with hFeller | hMoving
    · exact F.ae_lifetime_eq_top_of_feller R hc hk hv
        (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ => hFeller) (fun _ => hRight)
    · exact ae_lifetime_eq_top_of_right_feller_and_all_moving_lower
        F hρ L K hb hNoise R hc hk hv hRight hMoving
  exact exists_section4StrongRow_of_cofinal_stages S hLife hNull (hY.mono fun _ h => h.1)

/-- The scalar interior assumptions supply the compact charts. The caller
provides only literal interval coefficient bounds, weak initial wall
incidence, and the appropriate actual Feller tests. -/
theorem exists_section4StrongRow_of_regular
    [Nonempty ι]
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hYA : StronglyAdapted ℱ Y)
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) ∧
      ∀ t, StrictMono (Y t ω) ∧ ∀ i, Y t ω i ∈ I)
    (hξ : StronglyMeasurable[ℱ 0] ξ)
    (hInit : ∀ᵐ ω ∂P, (∀ i, ξ ω i ∈ I) ∧
      (∀ i r, w.lower i=some r → Y 0 ω r ≤ ξ ω i) ∧
      (∀ i r, w.upper i=some r → ξ ω i ≤ Y 0 ω r))
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ) (L K : ℝ≥0)
    (hb : LipschitzOnWith L b I)
    (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (2*a x)-Real.sqrt (2*a y))^2 ≤ (K : ℝ)*ρ |x-y|)
    {k v : ℝ} (hk : 0 < k) (hv : v ∈ I)
    (hRight : scalarFellerUpperSigma a b I c k v = ⊤)
    (hLeft : scalarFellerLowerSigma a b I c k v = ⊤ ∨
      ∀ i, ∃ r, w.lower i=some r) :
    Nonempty (Section4StrongRow P B hB ℱ hBa hind
      (fun z => Real.sqrt (2*a z)) b I w ξ Y) := by
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected hc
  obtain ⟨G⟩ := MultilevelBuildRowGeometry.exists_of_exhaustion (n := n) E
    (eL := none) (eU := none) (D := I)
    (fun _ h => by cases h) (fun _ h => by cases h)
    (fun l hl u hu _ => by
      simpa only [Option.getD_none] using R.ordConnected.out hl hu)
    (fun _ h => Or.inl h)
  have hσ : ContinuousOn (fun z => Real.sqrt (2*a z)) I :=
    (continuousOn_const.mul R.diffusion.continuousOn).sqrt
  exact exists_section4StrongRow_with_geometry G hNull hYA hY hξ hInit hρ L (fun _ => K)
    (fun j => hb.mono (G.outer_mem j)) (fun j => hσ.mono (G.outer_mem j))
    (fun j x hx y hy hxy => hNoise x (G.outer_mem j hx) y (G.outer_mem j hy) hxy)
    R hc hk hv hRight hLeft

end MatrixBMDrift
