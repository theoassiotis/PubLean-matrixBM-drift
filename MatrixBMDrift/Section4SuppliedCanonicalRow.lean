module

public import MatrixBMDrift.CanonicalReflectedCompatibility
public import MatrixBMDrift.Section4SuppliedFiltration
public import MatrixBMDrift.Section4ArrayRowGeometry

/-! Extract the literal adjacent equations from a supplied half-array
and record them on canonical paths using the original driver filtration. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic ContinuousPathHorizon
open InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace MatrixBMDrift

theorem measurable_section4Row {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {n k r : ℕ} (X : Time → Ω → HalfArray n) (h : (k+2)/2 = r) {t : Time}
    {m₀ : MeasurableSpace Ω} (hX : @Measurable Ω (HalfArray n) m₀ _ (X t)) :
    @Measurable Ω (Row r) m₀ _ (section4Row X k h t) :=
  (halfArrayRowEquiv h).measurable.comp ((measurable_halfArrayRow k).comp hX)

theorem continuous_section4Row {Ω : Type*} {n k r : ℕ}
    (X : Time → Ω → HalfArray n) (hk : k < 2*n-1) (h : (k+2)/2 = r)
    (ω : Ω) (hX : Continuous (fun t => X t ω)) :
    Continuous (fun t => section4Row X k h t ω) := by
  apply continuous_pi
  intro i
  simp only [section4Row_apply X hk h]
  exact (continuous_apply ((section4Particle hk h i).2)).comp
    ((continuous_apply ((section4Particle hk h i).1)).comp hX)

private theorem section4Row_itoSum {Ω : Type*} [MeasurableSpace Ω] {n k m : ℕ}
    {P : Measure Ω} {X W Kplus Kminus : Time → Ω → HalfArray n}
    {a : ℝ → ℝ} {b : Level n → ℝ → ℝ} {β : ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W Kplus Kminus a b)
    (hk : k < 2*n-1) (h : (k+2)/2 = m) (hDrift : b ⟨k, hk⟩ = β)
    (i : Fin m) (t : Time) :
    let y := fun s ω => section4Row X k h s ω i
    TendstoInMeasure P
      (fun r => itoSum (fun s ω => Real.sqrt (2*a (y s ω)))
        (fun s ω => section4Row W k h s ω i) t r) atTop
      (fun ω => y t ω - y 0 ω -
        (∫ s in (0 : ℝ)..(t : ℝ), β (y s.toNNReal ω)) -
          section4Row Kplus k h t ω i + section4Row Kminus k h t ω i) := by
  obtain ⟨_, _, _, _, _, _, _, _, hSum⟩ := hRef
  specialize hSum (section4Particle hk h i) t
  rw [show b (section4Particle hk h i).1 = β from hDrift] at hSum
  simpa only [section4Row_apply X hk h, section4Row_apply W hk h,
    section4Row_apply Kplus hk h, section4Row_apply Kminus hk h] using hSum

/-- Once the arithmetic wall indices and coefficient are identified,
the original supplied array gives the canonical pair record for either
interlacing step. Adaptation here is in the entire array's raw past. -/
theorem section4Row_canonical_of_supplied
    {Ω : Type*} [MeasurableSpace Ω] {n k l m r : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X W Kplus Kminus : Time → Ω → HalfArray n}
    {a : ℝ → ℝ} {b : Level n → ℝ → ℝ} {β : ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W Kplus Kminus a b)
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
  have hSum := section4Row_itoSum hRef hk hu hDrift
  obtain ⟨_, hW, hZ, hB, hInd, hFresh, hAdapt, hGeom, _⟩ := hRef
  let ℱ := halfArrayDriverFiltration W (X 0) hW hZ
  have hGa : StronglyAdapted ℱ W := by
    intro t
    have h : Measurable[naturalPast W t] (W t) := measurable_naturalPast W (le_refl t)
    exact (h.mono (show naturalPast W t ≤ ℱ t from le_sup_left) le_rfl).stronglyMeasurable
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
    (fun t => (measurable_section4Row X hd (hAdapt t).1).stronglyMeasurable)
    (fun t => (measurable_section4Row X hu (hAdapt t).1).stronglyMeasurable)
    (fun t => (measurable_section4Row W hu (hGa t).measurable).stronglyMeasurable)
    (fun t => (measurable_section4Row Kplus hu (hAdapt t).2.1).stronglyMeasurable)
    (fun t => (measurable_section4Row Kminus hu (hAdapt t).2.2).stronglyMeasurable)
  · intro i
    simpa only [section4Row_apply W hk hu] using hB (section4Particle hk hu i)
  · intro i s t hst
    simpa only [section4Row_apply W hk hu, ℱ] using
      halfArrayDriverFiltration_increment_indep W (X 0) hW hZ hB hInd hFresh
        (section4Particle hk hu i) hst
  · exact hC.mono fun ω h => continuous_section4Row X hl hd ω h
  · exact hGeom'
  · exact hSum

end MatrixBMDrift
