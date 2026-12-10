module

public import InfiniteDyson.InfiniteLinearStatisticMoments

/-! The common initial compact containment and exact vague convergence for
the spatial truncations in Theorem 4.1. -/

@[expose] public section

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory Topology
open scoped BigOperators Classical NNReal ENNReal CompactlySupported Topology

namespace InfiniteDyson

open Configuration

theorem ExtendedInitial.tendsto_rootConfiguration_spatialTruncate {b : ℝ}
    (w : ExtendedInitial b) (hb : 0 < b) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => (w.spatialTruncate (L n)).rootConfiguration) atTop (𝓝 w.rootConfiguration) := by
  have hInd : IsInducing countCoordinates := ⟨vagueTopology_eq_induced_countCoordinates⟩
  apply hInd.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro j
  obtain ⟨φ, hφ⟩ := countCoordinates_has_compactTest j
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : ℝ)
  have hLarge : ∀ᶠ n in atTop, max b R < L n :=
    hL.eventually (eventually_gt_atTop (max b R))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hLarge] with n hn
  change countCoordinates w.rootConfiguration j =
    countCoordinates (w.spatialTruncate (L n)).rootConfiguration j
  rw [hφ, hφ]
  symm
  apply w.vagueTest_spatialTruncate_eq_of_tsupport_subset hb ((le_max_left _ _).trans_lt hn)
  intro x hx
  have hbnd := hR hx
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hbnd
  exact hbnd.trans_lt ((le_max_right _ _).trans_lt hn)

private theorem count_le_gaussianIntegral {ξ : Configuration} (R : ℝ)
    (hG : Integrable (fun x : ℝ => Real.exp (-x ^ 2)) ξ.mass) :
    Real.exp (-R ^ 2) * (ξ.count (Icc (-R) R) : ℝ) ≤
      ∫ x : ℝ, Real.exp (-x ^ 2) ∂ξ.mass := by
  let W := Icc (-R) R
  let A := Real.exp (-R ^ 2)
  let : IsLocallyFiniteMeasure ξ.mass := ξ.locallyFinite
  have hW : IsCompact W := isCompact_Icc
  have hI : Integrable (W.indicator (fun _ : ℝ => A)) ξ.mass :=
    (integrableOn_const (hW.measure_lt_top (μ := ξ.mass)).ne).integrable_indicator measurableSet_Icc
  calc
    _ = ∫ x, W.indicator (fun _ : ℝ => A) x ∂ξ.mass := by
      rw [integral_indicator measurableSet_Icc, integral_const, smul_eq_mul, measureReal_def,
        Measure.restrict_apply_univ, ξ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _),
        ENNReal.toReal_natCast, mul_comm]
    _ ≤ _ := by
      apply integral_mono hI hG
      intro x
      by_cases hx : x ∈ W
      · rw [indicator_of_mem hx]
        apply Real.exp_le_exp.mpr
        have hAbs : |x| ≤ R := abs_le.mpr hx
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
        rw [sq_abs] at hsq
        exact neg_le_neg hsq
      · rw [indicator_of_notMem hx]
        positivity

theorem ExtendedInitial.Converges.uniform_initial_rootWindowCounts {b : ℝ}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (n : ℕ) :
    ∃ M : ℕ, ∀ w : ExtendedInitial b, (w = v ∨ ∃ i, w = u i) →
      w.rootConfiguration.count (countWindow n) ≤ M ∧
      ∀ L : ℝ, (w.spatialTruncate L).rootConfiguration.count (countWindow n) ≤ M := by
  obtain ⟨C, hC, hG⟩ := h.uniform_integral_gaussian_le (c := 1) zero_lt_one
  obtain ⟨M, hM⟩ := exists_nat_ge (C / Real.exp (-((n : ℝ) + 1) ^ 2))
  refine ⟨M, ?_⟩
  intro w hw
  have hdom {μ : Measure ℝ} (hμ : μ ≤ w.rootMeasure) : μ ≤ v.rootMeasure ∨ ∃ i, μ ≤ (u i).rootMeasure := by
    rcases hw with rfl | ⟨i, rfl⟩
    · exact Or.inl hμ
    · exact Or.inr ⟨i, hμ⟩
  have hξ (k : Configuration) (hk : k.mass ≤ w.rootMeasure) : k.count (countWindow n) ≤ M := by
    have hGk := hG k.mass (hdom hk)
    simp only [neg_mul, one_mul] at hGk
    have hp := (count_le_gaussianIntegral (ξ := k) ((n : ℝ) + 1) hGk.1).trans hGk.2
    change Real.exp (-((n : ℝ) + 1)^2) * (k.count (countWindow n) : ℝ) ≤ C at hp
    have hq : (k.count (countWindow n) : ℝ) ≤ C / Real.exp (-((n : ℝ) + 1)^2) :=
      (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using hp)
    exact_mod_cast hq.trans hM
  exact ⟨hξ w.rootConfiguration le_rfl,
    fun L => hξ (w.spatialTruncate L).rootConfiguration (w.rootMeasure_spatialTruncate_le L)⟩

end InfiniteDyson
