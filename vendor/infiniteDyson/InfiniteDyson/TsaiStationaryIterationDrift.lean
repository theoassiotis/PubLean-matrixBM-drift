module

public import InfiniteDyson.TsaiStationaryExteriorLimit
public import InfiniteDyson.TsaiDensityPropagationDrift

/-! Summing the ordered, lagged gap equations in Tsai Lemma 5.3.
The repulsive interior is nonnegative, leaving two endpoint errors. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology

namespace InfiniteDyson

noncomputable section

private theorem summable_tsaiExterior_at_anchor {z : Time → ℤ → ℝ} {ρ : ℝ}
    (hD : UniformGapLowerDensity ρ z) (hρ : 0 < ρ)
    (hz : ∀ t j, 0 < z t j) (hzc : ∀ j, Continuous (fun t => z t j))
    (t : Time) (i : ℤ) {v : ℝ} (hv : 0 ≤ v) :
    Summable (fun j => tsaiExteriorTerm |gapPrimitive (z t) j-gapPrimitive (z t) i| v) := by
  obtain ⟨u,hu,hU⟩ := hD.exists_anchor_inv_sq_majorant hρ hz hzc i t
  apply (hu.mul_left v).of_norm_bounded
  intro j
  rw [Real.norm_of_nonneg (tsaiExteriorTerm_nonneg (abs_nonneg _) hv)]
  exact (tsaiExteriorTerm_le_mul_inv_sq (abs_nonneg _) hv).trans
    (mul_le_mul_of_nonneg_left (hU t le_rfl j) hv)

private theorem tsai_iteration_drift_sum_lower {z y : Time → ℤ → ℝ} {ρ : ℝ}
    (hD : UniformGapLowerDensity ρ z) (hρ : 0 < ρ)
    (hz : ∀ t j, 0 < z t j) (hzc : ∀ j, Continuous (fun t => z t j))
    (hy : ∀ t j, 0 < y t j) (hyz : ∀ t j, y t j ≤ z t j)
    (t : Time) (m : ℤ) (hm : m ≠ 0) :
    - (tsaiNormalizedOriginExterior (z t) m +
       tsaiNormalizedOriginExterior (fun j => z t (j+m)) (-m)) ≤
      (∑ j ∈ gapBlock m, ((y t j)⁻¹ - tsaiGapCompression j (y t j) (z t))) / |(m : ℝ)| := by
  let x := gapPrimitive (z t)
  let r := min 0 m
  let s := max 0 m
  have hrs : r < s := by dsimp [r,s]; omega
  have hx : StrictMono x := by
    apply strictMono_int_of_lt_succ
    intro j
    have h := congrFun (realGaps_gapPrimitive (z t)) j
    change x (j+1)-x j = z t j at h
    linarith [hz t j]
  let v := x s - x r
  have hv : 0 ≤ v := sub_nonneg.mpr (hx.monotone hrs.le)
  have hA (i : ℤ) : Summable (fun j => gapCompressionTerm x i j) := by
    simpa only [← tsaiGapCompressionTerm_realGaps hx, x, realGaps_gapPrimitive] using
      summable_tsaiGapCompressionTerm (fun j => (hz t j).le) (hz t i).le
        (hD.summable_tsaiGapCompressionKernel hρ hz hzc i t)
  let ext := tsaiAnchorExterior x r v + tsaiAnchorExterior x s v
  have hLower : ∀ J : Finset ℤ, summedGapLower J x r s ≤ ext :=
    fun J => summedGapLower_le_tsaiAnchorExterior hx hrs J
      (summable_tsaiExterior_at_anchor hD hρ hz hzc t r hv)
      (summable_tsaiExterior_at_anchor hD hρ hz hzc t s hv)
  have hsum := (sum_absoluteAdjacentGapDrift_bounds hx hrs (fun i _ => hA i) (fun K _ => hLower _)).1
  simp only [absoluteAdjacentGapDrift_eq_twice_tsaiGapDrift hx, x, realGaps_gapPrimitive,
    ← Finset.mul_sum] at hsum
  have hDrift : -ext ≤ ∑ j ∈ gapBlock m, ((y t j)⁻¹ - tsaiGapCompression j (y t j) (z t)) := by
    have hdom : (∑ j ∈ gapBlock m, ((z t j)⁻¹ - tsaiGapCompression j (z t j) (z t))) ≤
        ∑ j ∈ gapBlock m, ((y t j)⁻¹ - tsaiGapCompression j (y t j) (z t)) := by
      apply Finset.sum_le_sum
      intro j _
      exact sub_le_sub (inv_anti₀ (hy t j) (hyz t j))
        (tsaiGapCompression_monotoneOn (fun k => (hz t k).le)
          (hD.summable_tsaiGapCompressionKernel hρ hz hzc j t) (hy t j).le (hz t j).le (hyz t j))
    change -2*ext ≤ 2 * ∑ j ∈ gapBlock m, ((z t j)⁻¹ - tsaiGapCompression j (z t j) (z t)) at hsum
    exact (by linarith only [hsum] : -ext ≤ _).trans hdom
  have hext : ext =
      tsaiAnchorExterior x 0 v + tsaiAnchorExterior x m v := by
    by_cases hm' : 0 ≤ m
    · simp [ext,r,s,min_eq_left hm',max_eq_right hm']
    · have hm'' := le_of_not_ge hm'
      simp [ext,r,s,min_eq_right hm'',max_eq_left hm'',add_comm]
  have hV : intervalGapMass (z t) (min 0 m) (max 0 m) = v :=
    intervalGapMass_eq_primitive_sub _ hrs.le
  rw [tsaiNormalizedOriginExterior_shift, tsaiNormalizedOriginExterior, hV, ← add_div, ← neg_div]
  exact div_le_div_of_nonneg_right (hext ▸ hDrift) (abs_nonneg _)

/-- Summing one ordered iterate gives the constant initial mean and
Brownian boundary increment, with only exterior compression as a cost. -/
theorem tsai_gapAverage_lower_of_ordered_iteration
    {z y : Time → ℤ → ℝ} {ρ β γ : ℝ} (hD : UniformGapLowerDensity ρ z) (hρ : 0 < ρ)
    (hβ : 0 ≤ β) (hz : ∀ t j, 0 < z t j) (hzc : ∀ j, Continuous (fun t => z t j))
    (hy : ∀ t j, 0 < y t j) (hyc : ∀ j, Continuous (fun t => y t j))
    (hyz : ∀ t j, y t j ≤ z t j) (W : ℤ → Time → ℝ)
    (he : ∀ i, TsaiForcedGapEquation β γ (fun t => W (i+1) t-W i t)
      (fun t => y t i) (fun u t => tsaiGapCompression i u (z t)))
    (m : ℤ) (hm : m ≠ 0)
    (hShift : UniformGapLowerDensity ρ (fun t j => z t (j+m))) (T : Time) :
    γ + (W (max 0 m) T-W (min 0 m) T) / |(m : ℝ)| -
      β * ((∫ r in (0 : ℝ)..(T : ℝ), tsaiNormalizedOriginExterior (z r.toNNReal) m) +
        ∫ r in (0 : ℝ)..(T : ℝ), tsaiNormalizedOriginExterior (fun j => z r.toNNReal (j+m)) (-m)) ≤
      gapAverage (y T) 1 m := by
  let drift (i : ℤ) (t : Time) := (y t i)⁻¹ - tsaiGapCompression i (y t i) (z t)
  let rightCost (t : Time) := tsaiNormalizedOriginExterior (fun j => z t (j+m)) (-m)
  let leftCost (t : Time) := tsaiNormalizedOriginExterior (z t) m
  have hLc : Continuous leftCost := hD.continuous_tsaiNormalizedOriginExterior hρ hz hzc m
  have hRc : Continuous rightCost :=
    hShift.continuous_tsaiNormalizedOriginExterior hρ (fun t j => hz t (j+m)) (fun j => hzc (j+m)) (-m)
  have hC (i : ℤ) : Continuous (drift i) :=
    ((hyc i).inv₀ (fun t => (hy t i).ne')).sub
      (hD.continuous_tsaiGapCompression hρ hz hzc (fun t => (hy t i).le) (hyc i) i)
  have hsumC : Continuous (fun r : ℝ => (∑ i ∈ gapBlock m, drift i r.toNNReal) / |(m : ℝ)|) :=
    (continuous_finsetSum _ fun i _ => (hC i).comp continuous_real_toNNReal).div_const _
  have hbound : -((∫ r in (0 : ℝ)..(T : ℝ), leftCost r.toNNReal) +
          ∫ r in (0 : ℝ)..(T : ℝ), rightCost r.toNNReal) ≤
        (∫ r in (0 : ℝ)..(T : ℝ), ∑ i ∈ gapBlock m, drift i r.toNNReal) / |(m : ℝ)| := by
    have hli : IntervalIntegrable (fun r : ℝ => leftCost r.toNNReal) volume 0 (T : ℝ) :=
      (hLc.comp continuous_real_toNNReal).intervalIntegrable _ _
    have hri : IntervalIntegrable (fun r : ℝ => rightCost r.toNNReal) volume 0 (T : ℝ) :=
      (hRc.comp continuous_real_toNNReal).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add hli hri, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_div]
    apply intervalIntegral.integral_mono_on T.coe_nonneg (hli.add hri).neg
      (hsumC.intervalIntegrable _ _)
    intro r _
    exact tsai_iteration_drift_sum_lower hD hρ hz hzc hy hyz r.toNNReal m hm
  have hI (i : ℤ) :
      IntervalIntegrable (fun r : ℝ => drift i r.toNNReal) volume 0 (T : ℝ) :=
    ((hC i).comp continuous_real_toNNReal).intervalIntegrable _ _
  have hRi (i : ℤ) :
      y T i = γ + (W (i+1) T-W i T) + β * ∫ r in (0 : ℝ)..(T : ℝ), drift i r.toNNReal :=
    he i T
  have hAvg : gapAverage (y T) 1 m =
      γ + (W (max 0 m) T-W (min 0 m) T) / |(m : ℝ)| +
      β * ((∫ r in (0 : ℝ)..(T : ℝ), ∑ i ∈ gapBlock m, drift i r.toNNReal) / |(m : ℝ)|) := by
    have hcard : |(m : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hm)
    unfold gapAverage
    simp only [Real.rpow_eq_pow,Real.rpow_one,gapBlock_card]
    simp_rw [hRi]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, gapBlock_card, ← Finset.mul_sum,
      intervalIntegral.integral_finsetSum (fun i _ => hI i)]
    have hnoise : (∑ i ∈ gapBlock m, (W (i+1) T-W i T)) = W (max 0 m) T-W (min 0 m) T :=
      sum_realGaps_Ico (fun i => W i T) (min_le_max)
    rw [hnoise]
    field_simp
  rw [hAvg, sub_eq_add_neg, ← mul_neg]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hbound hβ) _

end
end InfiniteDyson
