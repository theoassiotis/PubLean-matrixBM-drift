module

public import MatrixBMDrift.Section4ArrayRowGeometry
public import MatrixBMDrift.ReflectedItoCompatibility
public import MatrixBMDrift.BesqInteriorConstruction

/-! The supplied bottom row satisfies its actual scalar local Itô equation
on any filtration carrying the original Brownian coordinate. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic

namespace MatrixBMDrift

/-- The scalar bottom coordinate of the supplied array. -/
def section4BesqBottom {Ω : Type*} {n : ℕ} (X : Time → Ω → HalfArray n)
    (t : Time) (ω : Ω) : ℝ :=
  section4Row X 0 (halfArrayRow_width_even 0) t ω 0

theorem section4BesqBottom_apply {Ω : Type*} {n : ℕ}
    (X : Time → Ω → HalfArray n) (hn : 0 < n) (t : Time) (ω : Ω) :
    section4BesqBottom X t ω =
      X t ω (section4Particle (by omega : 0 < 2*n-1) (halfArrayRow_width_even 0) 0).1
        (section4Particle (by omega : 0 < 2*n-1) (halfArrayRow_width_even 0) 0).2 :=
  section4Row_apply X (by omega) _ t ω 0

theorem section4BesqBottom_stronglyAdapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {n : ℕ} (X : Time → Ω → HalfArray n) (hn : 0 < n)
    (ℱ : Filtration Time mΩ) (hXa : StronglyAdapted ℱ X) :
    StronglyAdapted ℱ (section4BesqBottom X) := by
  let j := section4Particle (by omega : 0 < 2*n-1) (halfArrayRow_width_even 0) 0
  have he : section4BesqBottom X = fun t ω => X t ω j.1 j.2 := by
    funext t ω
    exact section4BesqBottom_apply X hn t ω
  rw [he]
  intro t
  exact (continuous_apply j.2).comp_stronglyMeasurable
    ((continuous_apply j.1).comp_stronglyMeasurable (hXa t))

/-- All supplied bottom inputs, including elimination of both actual
regulators, follow directly from the original reflected array statement. -/
theorem section4BesqBottom_source
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (P : Measure Ω) (X W Kplus Kminus : Time → Ω → HalfArray n)
    (ν : ℝ) (parameter : ℕ → ℝ)
    (hReflected : IsReflectedHalfArray P X W Kplus Kminus (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν)
        (gibbsRatePrefix parameter n))) :
    IsBrownianReal (section4BesqBottom W) P ∧
    (∀ᵐ ω ∂P, Continuous (fun t => section4BesqBottom X t ω) ∧
      ∀ t, 0 < section4BesqBottom X t ω) ∧
    ∀ t, TendstoInMeasure P
      (itoSum (fun s ω => Real.sqrt (2*(2*section4BesqBottom X s ω)))
        (section4BesqBottom W) t) atTop
      (fun ω => section4BesqBottom X t ω-section4BesqBottom X 0 ω-
        (∫ r in (0 : ℝ)..(t : ℝ),
          wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν (parameter 0))
            (section4BesqBottom X r.toNNReal ω))) := by
  rcases hReflected with ⟨hP,hW,hX0,hBrown,hInd,hFresh,hAdapt,hGeom,hSum⟩
  let j := section4Particle (by omega : 0 < 2*n-1) (halfArrayRow_width_even 0) 0
  have hRead (Y : Time → Ω → HalfArray n) :
      section4BesqBottom Y = fun t ω => Y t ω j.1 j.2 := by
    funext t ω
    exact section4BesqBottom_apply Y hn t ω
  refine ⟨?_,?_,?_⟩
  · rw [hRead W]
    exact hBrown j
  · filter_upwards [hGeom] with ω hω
    constructor
    · rw [hRead X]
      exact (continuous_apply j.2).comp ((continuous_apply j.1).comp hω.2.1)
    · intro t
      exact (section4Row_positiveChamber X (by omega) _ t ω (hω.1 t)).1 0
  · intro t
    have h := hSum j t
    apply h.congr
    · intro k
      exact ae_of_all _ fun ω => by simp only [hRead X, hRead W]
    · filter_upwards [hGeom] with ω hω
      have hz := section4_bottom_regulators_zero X Kplus Kminus hn ω hω.2.2 t 0
      change section4BesqBottom Kplus t ω = 0 ∧ section4BesqBottom Kminus t ω = 0 at hz
      have hd (z : ℝ) :
          levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν)
            (gibbsRatePrefix parameter n) j.1 z =
          wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν (parameter 0)) z :=
        section4_levelDrift_bottom hn _ _ _ _ z
      simp only [hRead X, hRead Kplus, hRead Kminus] at hz ⊢
      simp only [hd, hz.1, hz.2, sub_zero, add_zero]

/-- Continuity of the original compensator is enough to identify the
uniform-sum equation with the canonical continuous local integral. -/
theorem section4_scalar_localIto_of_itoSum
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X B : Time → Ω → ℝ} {b σ : ℝ → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration Time mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (hσ : Continuous σ)
    (hbc : ∀ᵐ ω ∂P, Continuous (fun t => b (X t ω)))
    (hSum : ∀ t, TendstoInMeasure P (itoSum (fun s ω => σ (X s ω)) B t)
      atTop (fun ω => X t ω-X 0 ω-(∫ r in (0 : ℝ)..(t : ℝ), b (X r.toNNReal ω)))) :
    ∀ᵐ ω ∂P, ∀ t,
      X t ω = X 0 ω + (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω)) +
        continuousLocalIto hB ℱ hBa hind (fun s ω => σ (X s ω))
          (fun s => hσ.comp_stronglyMeasurable (hXa s))
          (hXc.mono fun _ hc => hσ.comp hc) t ω := by
  have hDc : ∀ᵐ ω ∂P, Continuous (fun t =>
      X t ω-X 0 ω-(∫ r in (0 : ℝ)..(t : ℝ), b (X r.toNNReal ω))) := by
    filter_upwards [hXc,hbc] with ω hc hb
    have hi : Continuous (fun t : Time =>
        ∫ r in (0 : ℝ)..(t : ℝ), b (X r.toNNReal ω)) :=
      (intervalIntegral.continuous_primitive
        (fun u v => (hb.comp continuous_real_toNNReal).intervalIntegrable u v) 0).comp
        continuous_subtype_val
    exact (hc.sub continuous_const).sub hi
  have h := ae_eq_continuousLocalIto_of_itoSum hB ℱ hBa hind
    (fun s => hσ.comp_stronglyMeasurable (hXa s))
    (hXc.mono fun _ hc => hσ.comp hc) hDc hSum
  filter_upwards [h] with ω hh t
  have he := hh t
  rw [intervalIntegral.integral_of_le t.coe_nonneg] at he
  linarith only [he]

/-- The wide BESQ drift is continuous along every strictly positive
continuous supplied path, including at spectral rate zero. -/
theorem section4_wideBesq_drift_path_continuous
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν rate : ℝ}
    (hν : 0 ≤ ν) (hr : 0 ≤ rate) {X : Time → Ω → ℝ}
    (hX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) ∧ ∀ t, 0 < X t ω) :
    ∀ᵐ ω ∂P, Continuous (fun t =>
      wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν rate) (X t ω)) := by
  filter_upwards [hX] with ω hω
  exact (wideBesq_regularOn hν hr).drift.comp_continuous hω.1 hω.2

def section4BesqNoise (x : ℝ) : ℝ := Real.sqrt (2*(2*x))

@[fun_prop] theorem continuous_section4BesqNoise : Continuous section4BesqNoise := by
  unfold section4BesqNoise
  fun_prop

/-- Actual supplied scalar wide BESQ, without any deterministic-start or
moment assumption on its initial state. -/
theorem section4_wideBesq_localIto_of_itoSum
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν rate : ℝ} (hν : 0 ≤ ν) (hr : 0 ≤ rate) {X B : Time → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration Time mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (hXa : StronglyAdapted ℱ X)
    (hX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) ∧ ∀ t, 0 < X t ω)
    (hSum : ∀ t, TendstoInMeasure P
      (itoSum (fun s ω => Real.sqrt (2*(2*X s ω))) B t) atTop
      (fun ω => X t ω-X 0 ω-(∫ r in (0 : ℝ)..(t : ℝ),
        wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν rate) (X r.toNNReal ω)))) :
    ∀ᵐ ω ∂P, ∀ t,
      X t ω = X 0 ω + (∫ r in Ioc (0 : ℝ) (t : ℝ),
        wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν rate) (X r.toNNReal ω)) +
        continuousLocalIto hB ℱ hBa hind (fun s ω => section4BesqNoise (X s ω))
          (fun s => continuous_section4BesqNoise.comp_stronglyMeasurable (hXa s))
          ((hX.mono fun _ h => h.1).mono fun _ hc =>
            continuous_section4BesqNoise.comp hc) t ω :=
  section4_scalar_localIto_of_itoSum hB ℱ hBa hind hXa (hX.mono fun _ h => h.1)
    (by fun_prop) (section4_wideBesq_drift_path_continuous hν hr hX) hSum

end MatrixBMDrift
