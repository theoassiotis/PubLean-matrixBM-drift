module

public import InfiniteDyson.RestartSkorohodSubcoupling
public import InfiniteDyson.RestartContinuityPartition

/-! Finite continuity partitions give approximate metric couplings. -/

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal

namespace InfiniteDyson
noncomputable section

private theorem matched_cell_fst
    {E : Type*} [MeasurableSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set E} (hA : MeasurableSet A) {a : ℝ≥0∞} (ha : 0 < a)
    (h : a * μ A ≤ ν A) :
    ((a * (ν A)⁻¹) • (μ.restrict A).prod (ν.restrict A)).fst = a • μ.restrict A := by
  by_cases hν : ν A = 0
  · have hμ : μ A = 0 := (mul_eq_zero.mp (le_zero_iff.mp (h.trans_eq hν))).resolve_left ha.ne'
    have hr : μ.restrict A = 0 := Measure.restrict_eq_zero.mpr hμ
    simp [hr, Measure.fst]
  · change (((a * (ν A)⁻¹) • (μ.restrict A).prod (ν.restrict A)).map Prod.fst) = _
    rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod,
      Measure.restrict_apply_univ, smul_smul, mul_assoc,
      ENNReal.inv_mul_cancel hν (measure_ne_top ν A), mul_one]

private theorem matched_cell_snd_le
    {E : Type*} [MeasurableSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set E} (hA : MeasurableSet A) {a : ℝ≥0∞}
    (h : a * μ A ≤ ν A) :
    ((a * (ν A)⁻¹) • (μ.restrict A).prod (ν.restrict A)).snd ≤ ν.restrict A := by
  by_cases hν : ν A = 0
  · have hr : ν.restrict A = 0 := Measure.restrict_eq_zero.mpr hν
    simp [hr, Measure.snd]
  · change (((a * (ν A)⁻¹) • (μ.restrict A).prod (ν.restrict A)).map Prod.snd) ≤ _
    rw [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod,
      Measure.restrict_apply_univ, smul_smul]
    have hc : a * (ν A)⁻¹ * μ A ≤ 1 := by
      rw [mul_right_comm]
      exact (ENNReal.mul_inv_le_iff hν (measure_ne_top ν A)).mpr
        (by simpa only [one_mul] using h)
    calc
      _ ≤ (1 : ℝ≥0∞) • ν.restrict A := by gcongr
      _ = _ := one_smul _ _

/-- Matching a fixed fraction of the limit mass inside every good cell
gives a coupling whose distance error is bounded by the unmatched mass. -/
theorem RestartContinuityPartition.exists_coupling
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {δ : ℝ} (p : RestartContinuityPartition μ δ)
    {a : ℝ≥0∞} (ha : 0 < a) (ha1 : a ≤ 1)
    (hmass : ∀ i, a * μ (p.cell i) ≤ ν (p.cell i)) :
    ∃ ρ : Measure (E × E), IsProbabilityMeasure ρ ∧
      ρ.fst = μ ∧ ρ.snd = ν ∧
      ρ {z | δ < dist z.2 z.1} ≤ 1 - a * μ (⋃ i, p.cell i) := by
  let ζ := Measure.sum (fun i : Fin p.n =>
    (a * (ν (p.cell i))⁻¹) • (μ.restrict (p.cell i)).prod (ν.restrict (p.cell i)))
  have hf : ζ.fst = a • μ.restrict (⋃ i, p.cell i) := by
    rw [show ζ = _ from rfl, Measure.fst_sum]
    simp_rw [matched_cell_fst μ ν (p.measurable_cell _) ha (hmass _)]
    rw [Measure.restrict_iUnion p.disjoint_cell p.measurable_cell]
    ext s hs
    simp only [Measure.sum_apply _ hs, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.tsum_mul_left
  have hfle : ζ.fst ≤ μ := by
    rw [hf]
    calc
      _ ≤ (1 : ℝ≥0∞) • μ.restrict (⋃ i, p.cell i) := by gcongr
      _ ≤ μ := by simpa using Measure.restrict_le_self (μ := μ) (s := ⋃ i, p.cell i)
  have hsle : ζ.snd ≤ ν := by
    rw [show ζ = _ from rfl, Measure.snd_sum]
    calc
      _ ≤ Measure.sum (fun i : Fin p.n => ν.restrict (p.cell i)) :=
        Measure.le_iff.mpr (fun s hs => by
          simp only [Measure.sum_apply _ hs]
          exact ENNReal.tsum_le_tsum (fun i =>
            matched_cell_snd_le μ ν (p.measurable_cell i) (hmass i) s))
      _ = ν.restrict (⋃ i, p.cell i) :=
        (Measure.restrict_iUnion p.disjoint_cell p.measurable_cell).symm
      _ ≤ ν := Measure.restrict_le_self
  have hζmass : ζ univ = a * μ (⋃ i, p.cell i) := by
    rw [← Measure.fst_univ, hf, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  letI : IsFiniteMeasure ζ := ⟨by
    rw [← Measure.fst_univ]
    exact lt_of_le_of_lt (hfle univ) (measure_lt_top μ univ)⟩
  obtain ⟨ρ, hρ, hρf, hρs, hρerr⟩ := exists_coupling_of_subcoupling μ ν ζ hfle hsle
  refine ⟨ρ, hρ, hρf, hρs, ?_⟩
  rw [← hζmass]
  apply hρerr
  rw [show ζ = _ from rfl, Measure.sum_apply_of_countable]
  apply ENNReal.tsum_eq_zero.mpr
  intro i
  rw [Measure.smul_apply]
  suffices ((μ.restrict (p.cell i)).prod (ν.restrict (p.cell i)))
      {z | δ < dist z.2 z.1} = 0 by simp [this]
  apply measure_mono_null (t := (p.cell i ×ˢ p.cell i)ᶜ)
  · intro z hz hzcell
    exact (not_lt_of_ge (p.dist_le i z.2 hzcell.2 z.1 hzcell.1)) hz
  · rw [compl_prod_eq_union]
    apply le_antisymm ((measure_union_le _ _).trans ?_) bot_le
    simp [Measure.restrict_apply (p.measurable_cell i).compl]

end
end InfiniteDyson
