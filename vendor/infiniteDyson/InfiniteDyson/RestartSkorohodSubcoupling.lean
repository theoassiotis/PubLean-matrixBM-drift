module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Sub

/-! Completion of a subcoupling by a product of its residual marginals. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace InfiniteDyson
noncomputable section

/-- A finite measure whose marginals are dominated by two probability laws
can be completed to a coupling. Events absent from the subcoupling have
probability at most its missing mass. -/
theorem exists_coupling_of_subcoupling
    {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (ν : Measure F)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ζ : Measure (E × F)) [IsFiniteMeasure ζ]
    (hfst : ζ.fst ≤ μ) (hsnd : ζ.snd ≤ ν) :
    ∃ ρ : Measure (E × F), IsProbabilityMeasure ρ ∧
      ρ.fst = μ ∧ ρ.snd = ν ∧
      ∀ B : Set (E × F), ζ B = 0 → ρ B ≤ 1 - ζ univ := by
  let μr := μ - ζ.fst
  let νr := ν - ζ.snd
  let d : ℝ≥0∞ := 1 - ζ univ
  have hμr : μr univ = d := by
    change (μ - ζ.fst) univ = 1 - ζ univ
    rw [Measure.sub_apply MeasurableSet.univ hfst, measure_univ, Measure.fst_univ]
  have hνr : νr univ = d := by
    change (ν - ζ.snd) univ = 1 - ζ univ
    rw [Measure.sub_apply MeasurableSet.univ hsnd, measure_univ, Measure.snd_univ]
  have hd : d ≠ ⊤ := ne_top_of_le_ne_top (by simp) tsub_le_self
  let τ := d⁻¹ • μr.prod νr
  have hτfst : τ.fst = μr := by
    change (d⁻¹ • μr.prod νr).map Prod.fst = μr
    rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod, hνr, smul_smul]
    by_cases hz : d = 0
    · have hr : μr = 0 := Measure.measure_univ_eq_zero.mp (hμr.trans hz)
      simp [hr]
    · rw [ENNReal.inv_mul_cancel hz hd, one_smul]
  have hτsnd : τ.snd = νr := by
    change (d⁻¹ • μr.prod νr).map Prod.snd = νr
    rw [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod, hμr, smul_smul]
    by_cases hz : d = 0
    · have hr : νr = 0 := Measure.measure_univ_eq_zero.mp (hνr.trans hz)
      simp [hr]
    · rw [ENNReal.inv_mul_cancel hz hd, one_smul]
  have hτuniv : τ univ = d := by rw [← Measure.fst_univ, hτfst, hμr]
  let ρ := ζ + τ
  have hρfst : ρ.fst = μ := by
    change (ζ + τ).fst = μ
    rw [Measure.fst_add, hτfst, add_comm]
    exact Measure.sub_add_cancel_of_le hfst
  have hρsnd : ρ.snd = ν := by
    change (ζ + τ).snd = ν
    rw [Measure.snd_add, hτsnd, add_comm]
    exact Measure.sub_add_cancel_of_le hsnd
  refine ⟨ρ, ⟨by rw [← Measure.fst_univ, hρfst, measure_univ]⟩, hρfst, hρsnd, ?_⟩
  intro B hB
  change (ζ + τ) B ≤ d
  rw [Measure.add_apply, hB, zero_add]
  exact (measure_mono (subset_univ B)).trans_eq hτuniv

end
end InfiniteDyson
