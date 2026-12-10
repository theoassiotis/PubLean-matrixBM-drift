module

public import MatrixBMDrift.Section4StrongBesqArrayStep
public import MatrixBMDrift.Section4StrongBesqBasis
public import MatrixBMDrift.Section4ConstructivePathGlue
public import MatrixBMDrift.Section4BesqSuppliedAdjacent

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Multilevel
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace MatrixBMDrift

/-- Output of the local original-space construction before changing its
finite row coordinate type back to the native array carrier. -/
structure Section4StrongBesqTypedStep
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {m r : ℕ}
    (P : Measure Ω) (F : Filtration Time mΩ)
    (Y : Time → Ω → Row r) (ζ : Ω → Row m) (W : Time → Ω → Row m)
    (β : ℝ → ℝ) (w : InterlacingWallIndices (Fin m) (Fin r))
    (d : Time → Row m → Row m → ℝ) where
  path : Time → Ω → Row m
  lowerPush : Time → Ω → Row m
  upperPush : Time → Ω → Row m
  initial : path 0 = ζ
  raw_path : StronglyAdapted F path
  raw_lowerPush : StronglyAdapted F lowerPush
  raw_upperPush : StronglyAdapted F upperPush
  continuous : ∀ᵐ ω ∂P, Continuous (fun t => path t ω)
  lowerPush_continuous : ∀ᵐ ω ∂P, Continuous (fun t => lowerPush t ω)
  upperPush_continuous : ∀ᵐ ω ∂P, Continuous (fun t => upperPush t ω)
  positive : ∀ᵐ ω ∂P, ∀ t, path t ω ∈ positiveChamber m
  law : ∃ Q : MarkovSemigroup (Row m), HasMarkovLaw P path Q ∧ HasInteriorDensity Q d
  reflected : IsReflectedAbove P Y path W lowerPush upperPush (fun z => 2*z) β w.lower w.upper
  full_factor : ∃ g : (Time → Row r) × (Row m × (Time → Row m)) → Time → Row m,
    Measurable g ∧ (fun ω => g ((fun t => Y t ω),ζ ω,fun t => W t ω)) =ᵐ[P]
      fun ω t => path t ω

theorem naturalPast_le_filtration {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace E] (F : Filtration Time mΩ) (X : Time → Ω → E)
    (hX : ∀ t, Measurable[F t] (X t)) (t : Time) : naturalPast X t ≤ F t :=
  iSup_le fun u => ((hX u.val).mono (F.mono u.property) le_rfl).comap_le

theorem Section4StrongRow.typed_step
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {m r : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration Time mΩ} (F : Filtration Time mΩ)
    {B : Fin m → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {Y : Time → Ω → Row (r+1)} {ζ : Ω → Row m} {β : ℝ → ℝ}
    {w : InterlacingWallIndices (Fin m) (Fin (r+1))}
    (U : Section4StrongRow P B hB ℱ hBa hind (fun z => Real.sqrt (2*(2*z))) β (Ioi 0) w ζ Y)
    (hInit : U.path 0 = ζ) (hY : StronglyAdapted ℱ Y)
    (hYraw : StronglyAdapted F Y)
    (hWraw : StronglyAdapted F (reflectedRowDriver B))
    (hZraw : Measurable[F 0] ζ)
    (hInd : iIndepFun (fun i ω t => B i t ω) P)
    (hFresh : IndepFun (fun ω => ((fun t => Y t ω),ζ ω)) (fun ω t i => B i t ω) P)
    (hRaw : ∀ t,
      let G := naturalPast Y t ⊔ naturalPast (reflectedRowDriver B) t ⊔
        MeasurableSpace.comap (U.path 0) inferInstance
      Measurable[G] (U.path t) ∧ Measurable[G] (U.lowerPush t) ∧ Measurable[G] (U.upperPush t))
    (hReads : HasOriginalReflectedRowReadouts P ζ B U.path U.lowerPush U.upperPush Y)
    {M : Measure (Row m)} {link : Row m → Measure (Row (r+1))}
    {d : Time → Row m → Row m → ℝ}
    (hProjection : HasTwoLevelProjection P Y U.path M link d) :
    Nonempty (Section4StrongBesqTypedStep P F Y ζ (reflectedRowDriver B) β w d) := by
  obtain ⟨Q,hD,hQ,_,hPos,_⟩ := hProjection
  have hRawLE (t : Time) : naturalPast Y t ⊔ naturalPast (reflectedRowDriver B) t ⊔
      MeasurableSpace.comap (U.path 0) inferInstance ≤ F t := by
    rw [hInit]
    exact sup_le (sup_le
      (naturalPast_le_filtration F Y (fun s => (hYraw s).measurable) t)
      (naturalPast_le_filtration F _ (fun s => (hWraw s).measurable) t))
      ((hZraw.mono (F.mono bot_le) le_rfl).comap_le)
  have hWeak : ∀ᵐ ω ∂P, ∀ t, weakPositiveRow (U.path t ω) :=
    hPos.mono fun _ hp t => ⟨(hp t).1,(hp t).2.monotone⟩
  exact ⟨⟨U.path,U.lowerPush,U.upperPush,hInit,
    fun t => ((hRaw t).1.mono (hRawLE t) le_rfl).stronglyMeasurable,
    fun t => ((hRaw t).2.1.mono (hRawLE t) le_rfl).stronglyMeasurable,
    fun t => ((hRaw t).2.2.mono (hRawLE t) le_rfl).stronglyMeasurable,
    U.continuous,U.lowerPush_continuous,U.upperPush_continuous,hPos,⟨Q,hQ,hD⟩,
    U.isReflectedAbove hY hInd (by rw [hInit]; exact hFresh) hRaw hWeak,
    HasOriginalReflectedRowReadouts.full_path_factor hReads⟩⟩

end MatrixBMDrift
