module

public import InfiniteDyson.DenseSaddleHeight

/-! Close positive roots and vanishing adjacent gaps under the lower
counting assumption of Assiotis–Li v1, Lemmas 5.4–5.5. -/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology

namespace InfiniteDyson

private theorem exists_positive_root_of_positive_mass {ξ : Configuration} {a : ℕ → ℝ}
    {origin : Bool} (ha : PositiveRootSequence a)
    (hξ : ξ.mass = symmetricRootMeasure origin a) {A : Set ℝ}
    (hA : MeasurableSet A) (hpos : A ⊆ Ioi 0) (h : 0 < (ξ.mass A).toReal) :
    ∃ n : ℕ, 1 ≤ n ∧ a n ∈ A := by
  by_contra! hNone
  have hZero : 0 ∉ A := fun hz => (lt_irrefl 0) (hpos hz)
  have hPart (j : ℕ) :
      (Measure.dirac (a (j + 1)) + Measure.dirac (-a (j + 1))) A = 0 := by
    have haPos := ha.1 (j + 1) (by omega)
    have hNeg : -a (j + 1) ∉ A := by
      intro h
      have hPos : 0 < -a (j + 1) := hpos h
      linarith only [hPos, haPos]
    rw [Measure.add_apply, Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA,
      indicator_of_notMem (hNone (j + 1) (by omega)), indicator_of_notMem hNeg, add_zero]
  have hMass : ξ.mass A = 0 := by
    rw [hξ, symmetricRootMeasure, Measure.add_apply, Measure.sum_apply _ hA]
    simp_rw [hPart]
    cases origin <;> simp [Measure.dirac_apply, hZero]
  simp [hMass] at h

/-- Lemma 5.4, with a positive root in the literal closed counting
window and with the exact source scale. -/
theorem eventually_exists_positive_root_near_dense {ξ : Configuration} {a : ℕ → ℝ}
    {origin : Bool} {q C₀ c₀ U₀ : ℝ} (ha : PositiveRootSequence a)
    (hξ : ξ.mass = symmetricRootMeasure origin a) (hq : 1 < q) (hC : 0 < C₀)
    (hc : 0 < c₀)
    (hLower : ∀ u s : ℝ, U₀ ≤ u → C₀ * u ^ (1 - q) ≤ s → s ≤ u / 4 →
      c₀ * s * u ^ (q - 1) ≤ (ξ.mass (Icc (u - s) (u + s) ∩ Ioi 0)).toReal) :
    ∀ᶠ u in atTop, ∃ n : ℕ, 1 ≤ n ∧ |u - a n| ≤ C₀ * u ^ (1 - q) := by
  have hRatio : Tendsto (fun u : ℝ => C₀ * u ^ (-q)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by linarith : 0 < q)).const_mul C₀
  filter_upwards [eventually_ge_atTop U₀, eventually_gt_atTop (0 : ℝ),
    hRatio.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)] with u hu₀ hu hsmall
  let r := C₀ * u ^ (1 - q)
  have hr : 0 < r := mul_pos hC (Real.rpow_pos_of_pos hu _)
  have hru : r ≤ u / 4 := by
    have h := mul_le_mul_of_nonneg_right hsmall.le hu.le
    have he : u ^ (-q) * u = u ^ (1 - q) := by
      calc
        _ = u ^ (-q) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hu]; congr 1; ring
    rw [mul_assoc, he] at h
    dsimp only [r]
    linarith
  have hCount : 0 < (ξ.mass (Icc (u - r) (u + r) ∩ Ioi 0)).toReal :=
    (mul_pos (mul_pos hc hr) (Real.rpow_pos_of_pos hu _)).trans_le (hLower u r hu₀ le_rfl hru)
  obtain ⟨n, hn, hmem⟩ := exists_positive_root_of_positive_mass ha hξ
    (measurableSet_Icc.inter measurableSet_Ioi) (fun _ h => h.2) hCount
  exact ⟨n, hn, abs_le.mpr ⟨by linarith [hmem.1.2], by linarith [hmem.1.1]⟩⟩

/-- The ordered late gaps satisfy (5.10) and converge to zero. -/
theorem eventually_dense_positive_gap_le_and_tendsto_zero {ξ : Configuration} {a : ℕ → ℝ}
    {origin : Bool} {q C₀ c₀ U₀ : ℝ} (ha : PositiveRootSequence a)
    (hξ : ξ.mass = symmetricRootMeasure origin a) (hq : 1 < q) (hC : 0 < C₀)
    (hc : 0 < c₀)
    (hLower : ∀ u s : ℝ, U₀ ≤ u → C₀ * u ^ (1 - q) ≤ s → s ≤ u / 4 →
      c₀ * s * u ^ (q - 1) ≤ (ξ.mass (Icc (u - s) (u + s) ∩ Ioi 0)).toReal) :
    (∀ᶠ n in atTop, a (n + 1) - a n ≤
      (2 * C₀) * ((a n + a (n + 1)) / 2) ^ (1 - q)) ∧
    Tendsto (fun n => a (n + 1) - a n) atTop (𝓝 0) := by
  let u := fun n => (a n + a (n + 1)) / 2
  have hOrd : ∀ n ≥ 1, a n < a (n + 1) := fun n hn =>
    ha.2.1 hn (by omega : 1 ≤ n + 1) (by omega)
  have hU : Tendsto u atTop atTop := by
    apply tendsto_atTop_mono' atTop (f₁ := a) _ ha.2.2
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    dsimp only [u]
    linarith only [hOrd n hn]
  have hNear := hU.eventually (eventually_exists_positive_root_near_dense ha hξ hq hC hc hLower)
  have hBound : ∀ᶠ n in atTop, a (n + 1) - a n ≤ (2 * C₀) * (u n) ^ (1 - q) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hNear] with n hn ⟨k, hk, hNear⟩
    have hHalf : (a (n + 1) - a n) / 2 ≤ |u n - a k| := by
      by_cases hkn : k ≤ n
      · have hz := ha.2.1.monotoneOn hk hn hkn
        exact (by dsimp only [u]; linarith only [hz] : _ ≤ u n - a k).trans (le_abs_self _)
      · have hz := ha.2.1.monotoneOn (by omega : 1 ≤ n + 1) hk (by omega : n + 1 ≤ k)
        exact (by dsimp only [u]; linarith only [hz] : _ ≤ -(u n - a k)).trans (neg_le_abs _)
    nlinarith only [hHalf.trans hNear]
  refine ⟨hBound, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_ ?_ hBound
  · have hPow : Tendsto (fun x : ℝ => x ^ (1 - q)) atTop (𝓝 0) := by
      simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hq)
    simpa only [Function.comp_apply, mul_zero] using (hPow.comp hU).const_mul (2 * C₀)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact sub_nonneg.mpr (hOrd n hn).le

end InfiniteDyson
