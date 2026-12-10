module

public import MatrixBMDrift.Interacting
public import InterlacingDiffusions.Analysis.YWModulus
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace MatrixBMDrift

noncomputable def reciprocalModulusMeasure (ρ : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (1 / ρ x))

theorem reciprocal_integrableOn_Icc {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    (hmono : MonotoneOn ρ (Set.Ioi 0)) (hpos : ∀ x, 0 < x → 0 < ρ x)
    {a b : ℝ} (ha : 0 < a) : IntegrableOn (fun x => 1 / ρ x) (Set.Icc a b) := by
  have hm : Measurable (fun x => 1 / ρ x) := measurable_const.div hρ
  apply IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    hm.aestronglyMeasurable.restrict (1 / ρ a)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hxpos : 0 < x := ha.trans_le hx.1
  rw [Real.norm_eq_abs, abs_of_nonneg (one_div_pos.mpr (hpos x hxpos)).le]
  exact one_div_le_one_div_of_le (hpos a ha) (hmono ha hxpos hx.1)

theorem reciprocalModulusMeasure_Icc_lt_top {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    (hmono : MonotoneOn ρ (Set.Ioi 0)) (hpos : ∀ x, 0 < x → 0 < ρ x)
    {a b : ℝ} (ha : 0 < a) : reciprocalModulusMeasure ρ (Set.Icc a b) < ∞ := by
  have hfi := reciprocal_integrableOn_Icc hρ hmono hpos (b := b) ha
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc a b)] (fun x => 1 / ρ x) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact (one_div_pos.mpr (hpos x (ha.trans_le hx.1))).le
  rw [reciprocalModulusMeasure, withDensity_apply _ measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hfi hnn]
  exact ENNReal.ofReal_lt_top

/-- Reciprocal divergence on (0,1) is already divergence on every positive
neighborhood of zero: the complementary compact positive interval has finite mass. -/
theorem reciprocalModulusMeasure_Ioo_eq_top {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    (hmono : MonotoneOn ρ (Set.Ioi 0)) (hpos : ∀ x, 0 < x → 0 < ρ x)
    (hdiv : (∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((ρ x)⁻¹)) = ∞)
    {b : ℝ} (hb : 0 < b) : reciprocalModulusMeasure ρ (Set.Ioo 0 b) = ∞ := by
  have hone : reciprocalModulusMeasure ρ (Set.Ioo 0 1) = ∞ := by
    rw [reciprocalModulusMeasure, withDensity_apply _ measurableSet_Ioo]
    convert hdiv using 1
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro x hx
    change ENNReal.ofReal (1 / ρ x) = ENNReal.ofReal ((ρ x)⁻¹)
    rw [one_div]
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioo 0 b ∪ Set.Icc b 1 := by
    intro x hx
    by_cases hxb : x < b
    · exact Or.inl ⟨hx.1, hxb⟩
    · exact Or.inr ⟨le_of_not_gt hxb, hx.2.le⟩
  have hle : ∞ ≤ reciprocalModulusMeasure ρ (Set.Ioo 0 b) +
      reciprocalModulusMeasure ρ (Set.Icc b 1) := by
    rw [← hone]
    exact (measure_mono hsub).trans (measure_union_le _ _)
  have hadd := ENNReal.add_eq_top.mp (top_unique hle)
  exact hadd.resolve_right (reciprocalModulusMeasure_Icc_lt_top hρ hmono hpos hb).ne



theorem ywModulusData_of_reciprocal_divergence {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    (hmono : MonotoneOn ρ (Set.Ioi 0)) (hpos : ∀ x, 0 < x → 0 < ρ x)
    (hdiv : (∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((ρ x)⁻¹)) = ∞) :
    InterlacingDiffusions.Analysis.YWModulusData ρ := by
  refine ⟨hpos, hmono, ?_⟩
  intro b hb M
  let cut (j : ℕ) : ℝ := b / ((j : ℝ) + 2)
  have hcutpos (j : ℕ) : 0 < cut j := div_pos hb (by positivity)
  have hcutlt (j : ℕ) : cut j < b := by
    apply (div_lt_iff₀ (by positivity : 0 < (j : ℝ) + 2)).mpr
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    nlinarith
  have hmonoSets : Monotone (fun j : ℕ => Set.Ioo (cut j) b) := by
    intro j k hjk x hx
    have hcut : cut k ≤ cut j := by
      dsimp [cut]
      gcongr
    exact ⟨hcut.trans_lt hx.1, hx.2⟩
  have hunion : (⋃ j : ℕ, Set.Ioo (cut j) b) = Set.Ioo 0 b := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      exact ⟨(hcutpos j).trans hj.1, hj.2⟩
    · intro hx
      obtain ⟨j, hj⟩ := exists_nat_gt (b / x)
      apply Set.mem_iUnion.mpr
      refine ⟨j, ?_, hx.2⟩
      apply (div_lt_iff₀ (by positivity : 0 < (j : ℝ) + 2)).mpr
      have hbx : b < (j : ℝ) * x := (div_lt_iff₀ hx.1).mp hj
      nlinarith [hx.1]
  have hsup : (⨆ j : ℕ, reciprocalModulusMeasure ρ (Set.Ioo (cut j) b)) = ∞ := by
    rw [← hmonoSets.measure_iUnion, hunion]
    exact reciprocalModulusMeasure_Ioo_eq_top hρ hmono hpos hdiv hb
  have hM : ENNReal.ofReal M < ⨆ j : ℕ, reciprocalModulusMeasure ρ (Set.Ioo (cut j) b) := by
    rw [hsup]
    exact ENNReal.ofReal_lt_top
  obtain ⟨j, hj⟩ := lt_iSup_iff.mp hM
  have hfi : IntegrableOn (fun x => 1 / ρ x) (Set.Ioo (cut j) b) :=
    (reciprocal_integrableOn_Icc hρ hmono hpos (b := b) (hcutpos j)).mono_set
      Set.Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (cut j) b)] (fun x => 1 / ρ x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (one_div_pos.mpr (hpos x ((hcutpos j).trans hx.1))).le
  have heq : ENNReal.ofReal (∫ x in cut j..b, 1 / ρ x) =
      reciprocalModulusMeasure ρ (Set.Ioo (cut j) b) := by
    rw [intervalIntegral.integral_of_le (hcutlt j).le, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal hfi hnn,
      reciprocalModulusMeasure, withDensity_apply _ measurableSet_Ioo]
  rw [← heq] at hj
  refine ⟨cut j, hcutpos j, hcutlt j, ?_⟩
  exact lt_of_not_ge fun hle => (not_le_of_gt hj) (ENNReal.ofReal_le_ofReal hle)

/-- Set the unused zero-distance value to zero, without changing the modulus
on positive distances or any of its positive-interval reciprocal integrals. -/
noncomputable def zeroNormalizeModulus (ρ : ℝ → ℝ) (u : ℝ) : ℝ := by
  classical
  exact if u = 0 then 0 else ρ u

theorem measurable_zeroNormalizeModulus {ρ : ℝ → ℝ} (hρ : Measurable ρ) :
    Measurable (zeroNormalizeModulus ρ) := by
  classical
  have heq : zeroNormalizeModulus ρ = ({0} : Set ℝ).piecewise (fun _ => 0) ρ := by
    funext u
    simp only [zeroNormalizeModulus, Set.piecewise, Set.mem_singleton_iff]
  rw [heq]
  exact measurable_const.piecewise (measurableSet_singleton 0) hρ

@[simp] theorem zeroNormalizeModulus_zero (ρ : ℝ → ℝ) : zeroNormalizeModulus ρ 0 = 0 := by
  simp only [zeroNormalizeModulus, ite_true]

theorem ywModulusData_zeroNormalize {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    (hmono : MonotoneOn ρ (Set.Ioi 0)) (hpos : ∀ x, 0 < x → 0 < ρ x)
    (hdiv : (∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((ρ x)⁻¹)) = ∞) :
    InterlacingDiffusions.Analysis.YWModulusData (zeroNormalizeModulus ρ) := by
  have heq (x : ℝ) (hx : 0 < x) : zeroNormalizeModulus ρ x = ρ x := by
    simp only [zeroNormalizeModulus, ite_eq_right (ne_of_gt hx)]
  apply ywModulusData_of_reciprocal_divergence (measurable_zeroNormalizeModulus hρ)
  · intro x hx y hy hxy
    simpa only [heq x hx, heq y hy] using hmono hx hy hxy
  · intro x hx
    rw [heq x hx]
    exact hpos x hx
  · convert hdiv using 1
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro x hx
    simp only [heq x hx.1]

theorem sqrt_two_noise_bound {a ρ : ℝ → ℝ} (s r : ℝ)
    (hbound : |Real.sqrt (a s) - Real.sqrt (a r)| ^ 2 ≤ ρ |s - r|) :
    (Real.sqrt (2 * a s) - Real.sqrt (2 * a r)) ^ 2 ≤ 2 * ρ |s - r| := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (a s),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (a r), ← mul_sub, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (by simpa only [sq_abs] using hbound) (by norm_num)

/-- Exact compatibility with the pinned halfline YW hypotheses. The witness is
normalized at zero so that the noise estimate also includes equal points. -/
theorem YamadaWatanabe.pinnedCompatibility {a b : ℝ → ℝ} (hYW : YamadaWatanabe a b) :
    ∃ ρ : ℝ → ℝ, ∃ L : ℝ≥0,
      Measurable ρ ∧ ρ 0 = 0 ∧ InterlacingDiffusions.Analysis.YWModulusData ρ ∧
      LipschitzOnWith L b (Set.Ioi 0) ∧
      ∀ s ∈ Set.Ioi (0 : ℝ), ∀ r ∈ Set.Ioi (0 : ℝ),
        (Real.sqrt (2 * a s) - Real.sqrt (2 * a r)) ^ 2 ≤ (2 : ℝ) * ρ |s - r| := by
  obtain ⟨ρ, C₁, C₂, hρ, hmono, hpos, hdiv, _hC₁, hC₂, _hgrowth, hcoeff⟩ := hYW
  refine ⟨zeroNormalizeModulus ρ, ⟨C₂, hC₂⟩, measurable_zeroNormalizeModulus hρ,
    zeroNormalizeModulus_zero ρ, ywModulusData_zeroNormalize hρ hmono hpos hdiv, ?_, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq]
    change |b x - b y| ≤ C₂ * |x - y|
    by_cases hxy : x = y
    · subst y
      simp
    · exact (hcoeff x y hx hy hxy).2
  · intro s hs r hr
    by_cases hsr : s = r
    · subst r
      simp
    · have hgap : |s - r| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hsr)
      simpa only [zeroNormalizeModulus, ite_eq_right hgap] using
        sqrt_two_noise_bound s r (hcoeff s r hs hr hsr).1

end MatrixBMDrift
