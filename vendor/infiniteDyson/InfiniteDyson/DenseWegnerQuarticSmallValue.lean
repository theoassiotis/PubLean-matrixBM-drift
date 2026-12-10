module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A logarithmic-derivative bound for the real rational rotation parameter.
The root covering is the degree-four specialization of Kane, arXiv:1104.1209,
Lemma 9, used here to prove the quadratic Gaussian cone bound of
Aizenman–Peled–Schenker–Shamis–Sodin, arXiv:1509.01799v4, Lemma 2.1. -/

@[expose] public section

open MeasureTheory Polynomial Set
open scoped BigOperators ENNReal

namespace InfiniteDyson

private theorem exists_root_near_large_derivative_ratio
    (P : Polynomial ℝ) (hP : P.natDegree ≤ 4) (r : ℝ) (hr : 0 < r)
    (t : ℝ) (ht : P.eval t ≠ 0)
    (h : r * |P.eval t| ≤ |P.derivative.eval t|) :
    ∃ z ∈ (P.map Complex.ofRealHom).roots, |t - z.re| ≤ 4 / r := by
  let Q := P.map Complex.ofRealHom
  have hcard : Q.roots.card ≤ 4 := (card_roots_map_le_natDegree P).trans hP
  have hEval : Q.eval (t : ℂ) = ↑(P.eval t) := eval_map_apply (p := P) Complex.ofRealHom t
  have hDerivative : Q.derivative.eval (t : ℂ) = ↑(P.derivative.eval t) := by
    rw [show Q.derivative = P.derivative.map Complex.ofRealHom from derivative_map _ _]
    exact eval_map_apply (p := P.derivative) Complex.ofRealHom t
  have hRatio : r ≤ ‖Q.derivative.eval (t : ℂ) / Q.eval (t : ℂ)‖ := by
    rw [hEval, hDerivative, norm_div, Complex.norm_real, Complex.norm_real]
    exact (le_div_iff₀ (abs_pos.mpr ht)).2 h
  have hLog := (IsAlgClosed.splits Q).eval_derivative_div_eval_of_ne_zero
    (hEval ▸ (Complex.ofReal_ne_zero.mpr ht))
  rw [hLog] at hRatio
  by_contra! hfar
  have hRootwise (z : ℂ) (hz : z ∈ Q.roots) : ‖1 / ((t : ℂ) - z)‖ < r / 4 := by
    have hdist : 4 / r < ‖(t : ℂ) - z‖ := (hfar z hz).trans_le (by
      simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm ((t : ℂ) - z))
    rw [norm_div, norm_one]
    calc
      1 / ‖(t : ℂ) - z‖ < 1 / (4 / r) := one_div_lt_one_div_of_lt (by positivity) hdist
      _ = r / 4 := by field_simp
  by_cases hempty : Q.roots = 0
  · simp [hempty] at hRatio
    exact hr.not_ge hRatio
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hempty
  have hSum : (Q.roots.map fun z => ‖1 / ((t : ℂ) - z)‖).sum <
      (Q.roots.card : ℝ) * (r / 4) := by
    simpa only [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] using
      (Multiset.sum_lt_sum (g := fun _ => r / 4) (fun y hy => (hRootwise y hy).le)
        ⟨z, hz, hRootwise z hz⟩)
  have hNorm := norm_multiset_sum_le (Q.roots.map fun z => 1 / ((t : ℂ) - z))
  rw [Multiset.map_map] at hNorm
  have hTotal : (Q.roots.card : ℝ) * (r / 4) ≤ r := by
    have hc : (Q.roots.card : ℝ) ≤ 4 := by exact_mod_cast hcard
    calc
      (Q.roots.card : ℝ) * (r / 4) ≤ 4 * (r / 4) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = r := by ring
  exact (hRatio.trans hNorm).not_gt ((hSum.trans_le hTotal))

/-- The large logarithmic-derivative event of a real quartic has length at most `32/r`.
This bound is uniform in the polynomial coefficients, including for constant polynomials. -/
theorem volume_quartic_large_derivative_ratio
    (P : Polynomial ℝ) (hP : P.natDegree ≤ 4) (r : ℝ) (hr : 0 < r) :
    volume {t : ℝ | t ∈ Icc (-1 : ℝ) 1 ∧ P.eval t ≠ 0 ∧
        r * |P.eval t| ≤ |P.derivative.eval t|} ≤ ENNReal.ofReal (32 / r) := by
  classical
  let roots := (P.map Complex.ofRealHom).roots.toFinset
  let interval (z : ℂ) := Icc (z.re - 4 / r) (z.re + 4 / r)
  have hcard : roots.card ≤ 4 := Multiset.toFinset_card_le _ |>.trans
    ((card_roots_map_le_natDegree P).trans hP)
  have hcover : {t : ℝ | t ∈ Icc (-1 : ℝ) 1 ∧ P.eval t ≠ 0 ∧
        r * |P.eval t| ≤ |P.derivative.eval t|} ⊆ ⋃ z ∈ roots, interval z := by
    rintro t ⟨_, ht, h⟩
    obtain ⟨z, hz, hzt⟩ := exists_root_near_large_derivative_ratio P hP r hr t ht h
    have hz' : z ∈ roots := Multiset.mem_toFinset.mpr hz
    have hI : t ∈ interval z := by
      rcases abs_le.mp hzt with ⟨hl, hu⟩
      exact ⟨by linarith, by linarith⟩
    exact mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hz', hI⟩⟩
  have hlength (z : ℂ) : volume (interval z) = ENNReal.ofReal (8 / r) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  calc
    _ ≤ volume (⋃ z ∈ roots, interval z) := measure_mono hcover
    _ ≤ ∑ z ∈ roots, volume (interval z) := measure_biUnion_finset_le _ _
    _ = (roots.card : ℝ≥0∞) * ENNReal.ofReal (8 / r) := by
      simp only [hlength, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (32 / r) := by
      rw [show 32 / r = 4 * (8 / r) by ring, ENNReal.ofReal_mul (by norm_num)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) bot_le

end InfiniteDyson

end
