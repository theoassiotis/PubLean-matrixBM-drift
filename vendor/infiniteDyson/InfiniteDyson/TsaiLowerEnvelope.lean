module

public import InfiniteDyson.TsaiTwoSidedDisplacement






@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- The source's measurable increasing all-system displacement conclusion. -/
def MeasurableUniformGapDisplacementBounds {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (κ : ℝ) (a : ℕ → FiniteRow) (XN : ℕ → Particles Ω) : Prop :=
  ∃ C : Time → Ω → ℝ,
    (∀ T, Measurable (C T)) ∧ (∀ ω, Monotone (fun T => C T ω)) ∧
    (∀ T ω, 0 ≤ C T ω) ∧
    ∀ᵐ ω ∂P, ∀ T N t, t ≤ T → ∀ target : ℤ, target ≠ 0 →
    |(target : ℝ)|^(κ-1)*|finiteGapDisplacement (a N).left (a N).right
      (fun i => realGaps (fun j => XN N j t ω) i-realGaps (a N).positions i) target| ≤ C T ω

/-- A single regular lower initial datum, normalized at zero, and a single
nonnegative upper-gap cap follow from the unchanged approximation predicate.
The lower datum is the primitive of the fixed `infGaps` envelope at its
first regular index. -/
theorem RegularApproximation.exists_regular_lower_initial_data
    {κ ρ p : ℝ} {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    (ha : RegularApproximation κ ρ p a x) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ y : ℤ → ℝ, y 0 = 0 ∧
      RegularGaps κ ρ₀ p (realGaps y) ∧ ∃ Cl : ℝ, 0 ≤ Cl ∧
      (∀ N i, i ∈ Finset.Ico (a N).left (a N).right → realGaps (a N).positions i ≤ Cl) ∧
      ∀ᶠ N in atTop, ∀ i ∈ Finset.Ico (a N).left (a N).right,
        realGaps y i ≤ realGaps (a N).positions i := by
  obtain ⟨C, N₀, density, hden, hdenlim, htail, hupper⟩ := ha.2
  let l := fun i => (infGaps a N₀ i).toReal
  have hreg : RegularGaps κ (density N₀) p l := (htail N₀ le_rfl).2.1
  refine ⟨density N₀, hden N₀, gapPrimitive l, gapPrimitive_zero l,
    hreg.gapPrimitive_regular, max C 0, le_max_right _ _, ?_, ?_⟩
  · intro N i hi
    have hi' := Finset.mem_Ico.mp hi
    have hgap : (a N).HasGap i := by
      simp only [FiniteRow.HasGap, FiniteRow.labels, Finset.mem_Icc]
      omega
    exact (hupper N i hgap).trans (le_max_left _ _)
  · filter_upwards [eventually_ge_atTop N₀] with N hN
    intro i hi
    rw [realGaps_gapPrimitive]
    apply infGaps_toReal_le_realGaps hN
    have hi' := Finset.mem_Ico.mp hi
    simp only [FiniteRow.HasGap, FiniteRow.labels, Finset.mem_Icc]
    omega

/-- All deterministic approximation inputs to Lemma 8.17, and all stochastic
steps after supplying its regular lower solution, are assembled here.
The conclusion deliberately quantifies over an actual supplied lower
solution; it does not assert that such an infinite solution exists. -/
theorem RegularApproximation.exists_regular_lower_displacement_data
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {B : Particles Ω} {XN : ℕ → Particles Ω}
    {a : ℕ → FiniteRow} {x : ℤ → ℝ} {β κ ρ p : ℝ}
    (ha : RegularApproximation κ ρ p a x) (hB : BrownianFamily P F B) (hβ : 1 ≤ β)
    (hκ : 0 < κ) (hκ1 : κ < 1)
    (hXN : ∀ N, FiniteDysonSolution P F B β (a N).labels (a N).positions (XN N)) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ y : ℤ → ℝ, y 0 = 0 ∧ RegularGaps κ ρ₀ p (realGaps y) ∧
      ∀ Y : Particles Ω, RegularDysonSolution P F B β κ ρ₀ p 0 y Y →
        MeasurableUniformGapDisplacementBounds P κ a XN := by
  obtain ⟨ρ₀, hρ₀, y, hy0, hy, Cl, hCl, hinit, hstart⟩ := ha.exists_regular_lower_initial_data
  refine ⟨ρ₀, hρ₀, y, hy0, hy, ?_⟩
  intro Y hY
  exact exists_measurable_increasing_displacement_bounds_of_regular_lower hB hβ hκ hκ1 hρ₀ hCl
    hXN hinit ha.1 hY hstart





theorem RegularApproximation.displacement_bounds_of_regular_existence
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {B : Particles Ω} {XN : ℕ → Particles Ω}
    {a : ℕ → FiniteRow} {x : ℤ → ℝ} {β κ ρ p : ℝ}
    (ha : RegularApproximation κ ρ p a x) (hB : BrownianFamily P F B) (hβ : 1 ≤ β)
    (hκ : 0 < κ) (hκ1 : κ < 1)
    (hXN : ∀ N, FiniteDysonSolution P F B β (a N).labels (a N).positions (XN N))
    (hRegularExistence : ∀ ρ₀ : ℝ, 0 < ρ₀ → ∀ y : ℤ → ℝ,
      RegularGaps κ ρ₀ p (realGaps y) →
      ∃ Y : Particles Ω, RegularDysonSolution P F B β κ ρ₀ p 0 y Y) :
    MeasurableUniformGapDisplacementBounds P κ a XN := by
  obtain ⟨ρ₀, hρ₀, y, hy0, hy, hbound⟩ := ha.exists_regular_lower_displacement_data hB hβ hκ hκ1 hXN
  obtain ⟨Y, hY⟩ := hRegularExistence ρ₀ hρ₀ y hy
  exact hbound Y hY

end
end InfiniteDyson
