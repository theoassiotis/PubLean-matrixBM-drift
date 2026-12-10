module

public import InfiniteDyson.DenseSaddleFixedPhaseGap
public import InfiniteDyson.DenseSaddleInversion
public import InfiniteDyson.RestartSymmetricData

/-! Original UC and saddle-map adapters for the fixed-carrier estimates
of Proposition 5.12. Square summability and genuine root avoidance are
proved from the original row and the specified compact carrier. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace InfiniteDyson
noncomputable section

/-- Literal UC, with q<2, supplies the paired-product square summability. -/
theorem dense_inv_square_summable_of_upper_count
    {ξ : Configuration} {a : ℕ → ℝ} {origin : Bool} {q C : ℝ}
    (ha : PositiveRootSequence a) (hξ : ξ.mass = symmetricRootMeasure origin a)
    (hq : 1 < q) (hq₂ : q < 2) (hC : 0 < C)
    (hUpper : ∀ u r : ℝ, 0 ≤ u → 0 < r → (ξ.mass (Icc (u-r) (u+r))).toReal ≤
      C*(1+r*(1+u)^(q-1)+r^q)) :
    Summable (fun j : ℕ => (a (j+1))⁻¹^2) := by
  have hRadial : ∀ r : ℝ, 1 ≤ r → (ξ.mass (Icc (-r) r)).toReal ≤ (3*C)*r^q := by
    intro r hr
    have hb := hUpper 0 r le_rfl (zero_lt_one.trans_le hr)
    simp only [zero_sub,zero_add,add_zero,Real.one_rpow,mul_one] at hb
    have h1 := Real.one_le_rpow hr (by linarith : 0 ≤ q)
    have h2 : r ≤ r^q := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr hq.le
    nlinarith
  have hfinite1 := squareTail_lt_top_of_radial_count_growth ξ hq₂
    (by positivity : 0 < 3*C) hRadial (b := 1) le_rfl
  have ha1 := ha.1 1 le_rfl
  exact summable_inv_square_of_symmetricRootMeasure ha hξ (half_lt_self ha1)
    (squareTail_lt_top_of_squareTail_one ξ hfinite1 (half_pos ha1))

/-- Excluding the actual positive and negative source roots is precisely
the nonvanishing condition needed for the normalized pair factors. -/
theorem dense_pair_factor_ne_zero_of_root_avoidance
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) {z : ℂ} (j : ℕ)
    (hp : z ≠ (a (j+1):ℂ)) (hm : z ≠ -(a (j+1):ℂ)) :
    1-z^2/(a (j+1):ℂ)^2 ≠ 0 := by
  have haC : (a (j+1):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha.1 _ (by omega)).ne'
  intro h
  have hh : z^2/(a (j+1):ℂ)^2=1 := (sub_eq_zero.mp h).symm
  have hz : z^2=(a (j+1):ℂ)^2 := (div_eq_one_iff_eq (pow_ne_zero 2 haC)).mp hh
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hz).elim hp hm

/-- Original UC and the checked displacement theorem supply the fixed
carrier phase gap for every actual saddle satisfying the source height
comparison and inversion bounds. No phase-growth premise remains. -/
theorem exists_denseSaddleFixed_carrier_gap_of_upper_counts
    {ξ : Configuration} {a : ℕ → ℝ} {origin : Bool} {q C l t : ℝ}
    (ha : PositiveRootSequence a) (hξ : ξ.mass = symmetricRootMeasure origin a)
    (hq : 1 < q) (hq₂ : q < 2) (hC : 0 < C) (hl : 0 < l) (ht : 0 < t)
    (hUpper : ∀ u r : ℝ, 0 ≤ u → 0 < r → (ξ.mass (Icc (u-r) (u+r))).toReal ≤
      C*(1+r*(1+u)^(q-1)+r^q))
    {K : Set ℂ} (hK : IsCompact K)
    (hAvoid : ∀ z ∈ K, ∀ j : ℕ, z ≠ (a (j+1):ℂ) ∧ z ≠ -(a (j+1):ℂ)) :
    ∃ R : ℝ, 0 < R ∧ ∀ N u v x z,
      R ≤ x → 1 ≤ u → 0 < v → v ≤ u → l*u^(q-1) ≤ v →
      x/2 ≤ u → u ≤ 2*x → denseSaddleMap a N t u v = x → z ∈ K →
      x^2/(16*t) ≤ denseSaddleRealPhase a N t x z-denseSaddleVerticalPhase a N t u x v := by
  have hs := dense_inv_square_summable_of_upper_count ha hξ hq hq₂ hC hUpper
  obtain ⟨M,hM,hDisp⟩ := exists_denseSaddleMap_displacement_bound ha hξ hq hq₂ hC hl ht hUpper
  have hroot (z : ℂ) (hz : z ∈ K) (j : ℕ) :=
    dense_pair_factor_ne_zero_of_root_avoidance ha j (hAvoid z hz j).1 (hAvoid z hz j).2
  obtain ⟨R,hR,hGap⟩ := exists_denseSaddleRealPhase_fixed_carrier_gap hs hK hroot ht hq₂ hM
  refine ⟨R,hR,fun N u v x z hx hu hv hvu hlo hlu hhu he hz => ?_⟩
  apply hGap N u v x z hx hlu hhu hv.le hvu _ hz
  rw [← he]
  exact hDisp N u v hu hv hvu hlo

end
end InfiniteDyson
