module

public import Mathlib.Probability.Process.Adapted
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic

/-! Raw adapted versions obtained from countably many left samples.
No completeness or right continuity of the filtration is required. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option Elab.async false

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace MatrixBMDrift

private def causalGrid (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / (n+1 : ℕ)

private def causalLeftIndex (t : ℝ≥0) (n : ℕ) : ℕ := ⌊(t : ℝ) * (n+1 : ℕ)⌋₊

private theorem causalGrid_left_le (t : ℝ≥0) (n : ℕ) :
    causalGrid n (causalLeftIndex t n) ≤ t := by
  apply NNReal.coe_le_coe.mp
  change (⌊(t : ℝ) * (n+1 : ℕ)⌋₊ : ℝ) / (n+1 : ℕ) ≤ (t : ℝ)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n+1 : ℕ))]
  exact Nat.floor_le (by positivity)

private theorem causalGrid_left_tendsto (t : ℝ≥0) :
    Tendsto (fun n => causalGrid n (causalLeftIndex t n)) atTop (𝓝 t) := by
  apply NNReal.tendsto_coe.mp
  have hn : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop := by
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  exact (tendsto_nat_floor_mul_div_atTop t.coe_nonneg).comp hn

/-- Deterministic-time raw measurable representatives and continuous paths
give one raw strongly adapted process equal to the supplied process at all
times on one event of full measure. Its initial state is retained exactly. -/
theorem exists_raw_stronglyAdapted_indistinguishable
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E] [Nonempty E]
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → E)
    (hContinuous : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hRepresentative : ∀ t, ∃ f : Ω → E, Measurable[ℱ t] f ∧ f =ᵐ[P] X t)
    (hInitial : Measurable[ℱ 0] (X 0)) :
    ∃ Y : ℝ≥0 → Ω → E, StronglyAdapted ℱ Y ∧ Y 0 = X 0 ∧
      (∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω) ∧
      ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) := by
  classical
  choose f hf he using fun n k => hRepresentative (causalGrid n k)
  let Y (t : ℝ≥0) (ω : Ω) : E :=
    if t = 0 then X 0 ω else limUnder atTop (fun n => f n (causalLeftIndex t n) ω)
  have hAdapted : StronglyAdapted ℱ Y := by
    intro t
    by_cases ht : t = 0
    · subst t
      simpa [Y] using hInitial.stronglyMeasurable
    · let : MeasurableSpace Ω := ℱ t
      have hMeas (n : ℕ) : StronglyMeasurable (f n (causalLeftIndex t n)) :=
        ((hf n (causalLeftIndex t n)).mono
          (ℱ.mono (causalGrid_left_le t n)) le_rfl).stronglyMeasurable
      simpa [Y,ht] using StronglyMeasurable.limUnder hMeas
  have hEq : ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω := by
    filter_upwards [hContinuous,ae_all_iff.mpr fun n => ae_all_iff.mpr (he n)] with ω hc he t
    by_cases ht : t = 0
    · subst t
      simp [Y]
    · change (if t = 0 then X 0 ω else _) = _
      rw [ite_eq_right ht]
      apply Tendsto.limUnder_eq
      have hlim := hc.continuousAt.tendsto.comp (causalGrid_left_tendsto t)
      exact hlim.congr' (.of_forall fun n => (he n (causalLeftIndex t n)).symm)
  refine ⟨Y,hAdapted,?_,hEq,?_⟩
  · funext ω
    simp [Y]
  · filter_upwards [hContinuous,hEq] with ω hc he
    exact hc.congr (fun t => (he t).symm)

/-- Without an already raw measurable initial value, the same construction
still gives a raw adapted indistinguishable version. -/
theorem exists_raw_stronglyAdapted_indistinguishable_of_representatives
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E] [Nonempty E]
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → E)
    (hContinuous : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hRepresentative : ∀ t, ∃ f : Ω → E, Measurable[ℱ t] f ∧ f =ᵐ[P] X t) :
    ∃ Y : ℝ≥0 → Ω → E, StronglyAdapted ℱ Y ∧
      (∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω) ∧
      ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) := by
  classical
  obtain ⟨initial,hInitial,hInitialEq⟩ := hRepresentative 0
  let Z (t : ℝ≥0) (ω : Ω) := if t = 0 then initial ω else X t ω
  have hZX : ∀ᵐ ω ∂P, ∀ t, Z t ω = X t ω := by
    filter_upwards [hInitialEq] with ω he t
    by_cases ht : t = 0
    · simpa [Z,ht] using he
    · simp [Z,ht]
  have hZContinuous : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) := by
    filter_upwards [hContinuous,hZX] with ω hc he
    exact hc.congr (fun t => (he t).symm)
  have hZRepresentative (t : ℝ≥0) :
      ∃ f : Ω → E, Measurable[ℱ t] f ∧ f =ᵐ[P] Z t := by
    obtain ⟨f,hf,he⟩ := hRepresentative t
    exact ⟨f,hf,he.trans (hZX.mono fun ω h => (h t).symm)⟩
  have hZInitial : Measurable[ℱ 0] (Z 0) := by simpa [Z] using hInitial
  obtain ⟨Y,hY,_,hYZ,hYC⟩ := exists_raw_stronglyAdapted_indistinguishable
    P ℱ Z hZContinuous hZRepresentative hZInitial
  refine ⟨Y,hY,?_,hYC⟩
  filter_upwards [hYZ,hZX] with ω hy hz t
  exact (hy t).trans (hz t)

end MatrixBMDrift
