module

public import MatrixBMDrift.Section4LocalTimeContactNull

/-! Measurability of genuine regulator contact masses, obtained from continuous
cutoffs and the actual Stieltjes mesh limits. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace MatrixBMDrift

/-- Continuous cutoff decreasing towards the zero face. -/
def contactFaceCutoff (n : ℕ) (z : ℝ) : ℝ := (1/(1+|z|))^n

theorem continuous_contactFaceCutoff (n : ℕ) : Continuous (contactFaceCutoff n) := by
  change Continuous (fun z : ℝ => (1/(1+|z|))^n)
  have hd : Continuous (fun z : ℝ => 1+|z|) := continuous_const.add continuous_abs
  have hn (z : ℝ) : 1+|z| ≠ 0 := ne_of_gt (by linarith [abs_nonneg z])
  exact (continuous_const.div hd hn).pow n

theorem contactFaceCutoff_bounds (n : ℕ) (z : ℝ) :
    0 ≤ contactFaceCutoff n z ∧ contactFaceCutoff n z ≤ 1 := by
  refine ⟨by dsimp [contactFaceCutoff]; positivity,?_⟩
  change (1/(1+|z|))^n ≤ 1
  exact pow_le_one₀ (by positivity) ((div_le_one (by positivity : 0 < 1+|z|)).mpr (by linarith [abs_nonneg z]))

theorem contactFaceCutoff_tendsto (z : ℝ) :
    Tendsto (fun n => contactFaceCutoff n z) atTop (𝓝 (if z=0 then 1 else 0)) := by
  by_cases hz : z=0
  · simp [contactFaceCutoff,hz]
  · simp only [ite_eq_right hz]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one (by positivity : 0 < 1+|z|)).mpr (by linarith [abs_pos.mpr hz]))

/-- The actual zero-face mass of a continuous random regulator has the
measurability required by the contact-null bridge. No density in time is
assumed for the regulator. -/
theorem stieltjes_zero_face_mass_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (k : Ω → StieltjesFunction ℝ≥0) (Z : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hkm : ∀ t, AEStronglyMeasurable (fun ω => k ω t) P)
    (hZm : ∀ t, AEStronglyMeasurable (Z t) P)
    (hkc : ∀ᵐ ω ∂P, Continuous (k ω))
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω)) :
    AEMeasurable (fun ω => ((k ω).measure.restrict (Icc 0 T)) {t | Z t ω=0}) P := by
  let F (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
    ENNReal.ofReal (∫ t in Icc 0 T, contactFaceCutoff n (Z t ω) ∂(k ω).measure)
  have hFm (n : ℕ) : AEMeasurable (F n) P := by
    apply AEMeasurable.ennreal_ofReal
    exact (stieltjesIntegral_aestronglyMeasurable P k
      (fun ω t => contactFaceCutoff n (Z t ω)) T hkm
      (fun t => (continuous_contactFaceCutoff n).comp_aestronglyMeasurable (hZm t)) hkc
      (hZc.mono fun ω hω => ((continuous_contactFaceCutoff n).comp hω).continuousOn)).aemeasurable
  apply aemeasurable_of_tendsto_metrizable_ae atTop hFm
  filter_upwards [hZc] with ω hZ
  let μ := (k ω).measure.restrict (Icc 0 T)
  have hc (n : ℕ) : Continuous (fun t => contactFaceCutoff n (Z t ω)) :=
    (continuous_contactFaceCutoff n).comp hZ
  have hfinite : (∫⁻ _t, (1 : ℝ≥0∞) ∂μ) ≠ ∞ := by
    simp only [lintegral_const,one_mul,μ,Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top.ne
  have hlim := tendsto_lintegral_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ≥0∞))
    (fun n => (hc n).measurable.ennreal_ofReal)
    (fun n => ae_of_all _ fun t => by simpa using ENNReal.ofReal_le_ofReal (contactFaceCutoff_bounds n (Z t ω)).2)
    hfinite
    (ae_of_all _ fun t => ENNReal.continuous_ofReal.continuousAt.tendsto.comp (contactFaceCutoff_tendsto (Z t ω)))
  have hA : MeasurableSet {t | Z t ω=0} := measurableSet_eq_fun hZ.measurable measurable_const
  convert hlim using 1
  · ext n
    exact ofReal_integral_eq_lintegral_ofReal (hc n).continuousOn.integrableOn_Icc
      (ae_of_all _ fun t => (contactFaceCutoff_bounds n (Z t ω)).1)
  · rw [← lintegral_indicator_one hA]
    apply congrArg nhds
    change (∫⁻ t, {s | Z s ω=0}.indicator 1 t ∂μ) = _
    apply lintegral_congr
    intro t
    by_cases hz : Z t ω=0 <;> simp [hz]

end MatrixBMDrift
