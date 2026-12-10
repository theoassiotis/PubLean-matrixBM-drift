module

public import MatrixBMDrift.Section5BesqArrayRestartEquation
public import MatrixBMDrift.Section4SuppliedCanonicalRow
public import MatrixBMDrift.Section4BesqBottomCausal

/-! Canonical row realization of the actual reflected equations on an
arbitrary named original Brownian filtration, including restarted equations. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic ContinuousPathHorizon
open InterlacingDiffusions.Stochastic.ScalarStartLaw
namespace MatrixBMDrift

/-- Once the arithmetic wall indices and coefficient are identified,
the original supplied array gives the canonical pair record for either
interlacing step. Adaptation here is in the entire array's raw past. -/
theorem section5Restart_row_canonical_of_filtered
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {n k l m r : ℕ}
    {ℱ : Filtration Time mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X W Kplus Kminus : Time → Ω → HalfArray n}
    {a : ℝ → ℝ} {b : Level n → ℝ → ℝ} {β : ℝ → ℝ}
    (hEq : Section5FilteredArrayEquation P ℱ X W Kplus Kminus a b)
    (hk : k < 2*n-1) (hl : l < 2*n-1)
    (hu : (k+2)/2 = m) (hd : (l+2)/2 = r) (hDrift : b ⟨k, hk⟩ = β)
    (walls : InterlacingWallIndices (Fin m) (Fin r))
    (R : ScalarDiffusionRegularOn a β (Ioi 0))
    (hBounds : ∀ᵐ ω ∂P, ∀ t,
      (∀ i j, walls.lower i = some j →
        section4Row X l hd t ω j ≤ section4Row X k hu t ω i) ∧
      (∀ i j, walls.upper i = some j →
        section4Row X k hu t ω i ≤ section4Row X l hd t ω j))
    (hPush : ∀ᵐ ω ∂P, ∀ i,
      IsWallRegulator (fun t => section4Row X k hu t ω i)
        ((walls.lower i).map fun j t => section4Row X l hd t ω j)
        (fun t => section4Row Kplus k hu t ω i) ∧
      IsWallRegulator (fun t => section4Row X k hu t ω i)
        ((walls.upper i).map fun j t => section4Row X l hd t ω j)
        (fun t => section4Row Kminus k hu t ω i)) :
    ∃ (V : Ω → C(Time, ReflectedPathValues (Fin m) (Fin r))) (hV : Measurable V),
      (∀ᵐ ω ∂P, ∀ t, V ω t =
        ((section4Row X k hu t ω, section4Row X l hd t ω),
          section4Row Kplus k hu t ω, section4Row Kminus k hu t ω, section4Row W k hu t ω)) ∧
      @HasCanonicalReflectedSDER (Fin m) (Fin r) _ _ _ (P.map V)
        ((Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance)
        a β (Ioi 0) walls := by
  have hSum (i : Fin m) (t : Time) :
      TendstoInMeasure P
        (itoSum (fun s ω => Real.sqrt (2*a (section4Row X k hu s ω i)))
          (fun s ω => section4Row W k hu s ω i) t) atTop
        (fun ω => section4Row X k hu t ω i-section4Row X k hu 0 ω i-
          (∫ s in (0:ℝ)..(t:ℝ),β (section4Row X k hu s.toNNReal ω i))-
            section4Row Kplus k hu t ω i+section4Row Kminus k hu t ω i) := by
    have hh := hEq.sums (section4Particle hk hu i) t
    rw [show b (section4Particle hk hu i).1=β from hDrift] at hh
    simpa only [section4Row_apply X hk hu,section4Row_apply W hk hu,
      section4Row_apply Kplus hk hu,section4Row_apply Kminus hk hu] using hh
  have hGeom := hEq.geometry
  have hGa := hEq.driver_adapted
  have hC := hGeom.mono fun _ h => h.2.1
  have hGeom' : ∀ᵐ ω ∂P,
      Continuous (fun t => section4Row X k hu t ω) ∧
      (∀ t, weakPositiveRow (section4Row X k hu t ω)) ∧
      ∀ i : Fin m,
        (∀ j ∈ walls.lower i, ∀ t, section4Row X l hd t ω j ≤ section4Row X k hu t ω i) ∧
        (∀ j ∈ walls.upper i, ∀ t, section4Row X k hu t ω i ≤ section4Row X l hd t ω j) ∧
        IsWallRegulator (fun t => section4Row X k hu t ω i)
          ((walls.lower i).map fun j t => section4Row X l hd t ω j)
          (fun t => section4Row Kplus k hu t ω i) ∧
        IsWallRegulator (fun t => section4Row X k hu t ω i)
          ((walls.upper i).map fun j t => section4Row X l hd t ω j)
          (fun t => section4Row Kminus k hu t ω i) := by
    filter_upwards [hGeom, hBounds, hPush] with ω hw hi hK
    refine ⟨continuous_section4Row X hk hu ω hw.2.1, ?_, fun i => ?_⟩
    · intro t
      have hp := section4Row_positiveChamber X hk hu t ω (hw.1 t)
      exact ⟨hp.1, hp.2.monotone⟩
    · exact ⟨fun j hj t => (hi t).1 i j (Option.mem_def.mpr hj),
        fun j hj t => (hi t).2 i j (Option.mem_def.mpr hj), (hK i).1, (hK i).2⟩
  apply exists_canonicalReflectedSDER_of_adapted walls R ℱ
    (fun t => (measurable_section4Row X hd (hEq.adapted t).measurable).stronglyMeasurable)
    (fun t => (measurable_section4Row X hu (hEq.adapted t).measurable).stronglyMeasurable)
    (fun t => (measurable_section4Row W hu (hGa t).measurable).stronglyMeasurable)
    (fun t => (measurable_section4Row Kplus hu (hEq.lower_adapted t).measurable).stronglyMeasurable)
    (fun t => (measurable_section4Row Kminus hu (hEq.upper_adapted t).measurable).stronglyMeasurable)
  · intro i
    simpa only [section4Row_apply W hk hu] using hEq.brownian (section4Particle hk hu i)
  · intro i s t hst
    simpa only [section4Row_apply W hk hu] using
      hEq.increment_indep (section4Particle hk hu i) s t hst
  · exact hC.mono fun ω h => continuous_section4Row X hl hd ω h
  · exact hGeom'
  · exact hSum


/-- The literal bottom equation admits a canonical record with constant
unused lower path and its original Brownian driver and actual pushes. -/
theorem section5Restart_bottom_canonical_of_filtered
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration Time mΩ}
    {X W L U : Time → Ω → HalfArray n}
    {a : ℝ → ℝ} {b : Level n → ℝ → ℝ} {β : ℝ → ℝ}
    (hEq : Section5FilteredArrayEquation P ℱ X W L U a b)
    (hDrift : b ⟨0,by omega⟩=β) (R : ScalarDiffusionRegularOn a β (Ioi 0)) :
    ∃ (V : Ω → Section4CanonicalRowPath 1 0) (hV : Measurable V),
      (∀ᵐ ω ∂P, ∀ t, V ω t =
        ((section4Row X 0 (halfArrayRow_width_even 0) t ω,fun _ => 1),
          section4Row L 0 (halfArrayRow_width_even 0) t ω,
          section4Row U 0 (halfArrayRow_width_even 0) t ω,
          section4Row W 0 (halfArrayRow_width_even 0) t ω)) ∧
      @HasCanonicalReflectedSDER (Fin 1) (Fin 1) _ _ _ (P.map V)
        ((Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance)
        a β (Ioi 0) section4BottomNoWalls := by
  have hk : 0 < 2*n-1 := by omega
  let hw := halfArrayRow_width_even 0
  let Y := section4Row X 0 hw
  let B := section4Row W 0 hw
  let LP := section4Row L 0 hw
  let UP := section4Row U 0 hw
  have hRowAdapt (Z : Time → Ω → HalfArray n) (hZ : StronglyAdapted ℱ Z) :
      StronglyAdapted ℱ (section4Row Z 0 hw) := fun t =>
    (measurable_section4Row Z hw (hZ t).measurable).stronglyMeasurable
  apply exists_canonicalReflectedSDER_of_adapted section4BottomNoWalls R ℱ
    (X := fun _ _ _ => 1) (Y := Y) (W := B) (Kplus := LP) (Kminus := UP)
    (fun _ => stronglyMeasurable_const) (hRowAdapt X hEq.adapted)
    (hRowAdapt W hEq.driver_adapted) (hRowAdapt L hEq.lower_adapted)
    (hRowAdapt U hEq.upper_adapted)
  · intro i
    simpa only [B,section4Row_apply W hk] using hEq.brownian (section4Particle hk hw i)
  · intro i s t hst
    simpa only [B,section4Row_apply W hk] using hEq.increment_indep (section4Particle hk hw i) s t hst
  · exact ae_of_all _ fun _ => continuous_const
  · filter_upwards [hEq.geometry] with ω hg
    refine ⟨continuous_section4Row X hk hw ω hg.2.1,
      fun t => ⟨(section4Row_positiveChamber X hk hw t ω (hg.1 t)).1,
        (section4Row_positiveChamber X hk hw t ω (hg.1 t)).2.monotone⟩,fun i => ?_⟩
    have hz := section4_bottom_regulators_zero X L U hn ω hg.2.2
    have hl : (fun t => LP t ω i)=fun _ => 0 := funext fun t => (hz t i).1
    have hu : (fun t => UP t ω i)=fun _ => 0 := funext fun t => (hz t i).2
    have hReg (x : Time → ℝ) : IsWallRegulator x none (fun _ => 0) :=
      ⟨rfl,continuous_const,monotone_const,fun _ _ => rfl,by simp⟩
    refine ⟨by simp [section4BottomNoWalls],by simp [section4BottomNoWalls],?_,?_⟩
    · simpa only [section4BottomNoWalls,Option.map_none,hl] using hReg (fun t => Y t ω i)
    · simpa only [section4BottomNoWalls,Option.map_none,hu] using hReg (fun t => Y t ω i)
  · intro i t
    have hh := hEq.sums (section4Particle hk hw i) t
    rw [show b (section4Particle hk hw i).1=β from hDrift] at hh
    simpa only [Y,B,LP,UP,section4Row_apply X hk hw,section4Row_apply W hk hw,
      section4Row_apply L hk hw,section4Row_apply U hk hw] using hh

end MatrixBMDrift
