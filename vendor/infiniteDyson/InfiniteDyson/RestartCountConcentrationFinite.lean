module

public import InfiniteDyson.RestartCountConcentrationMoments

/-! Finite ordered-coordinate concentration input and mean-location
packing in Assiotis–Li, arXiv:2609.26386v1, Lemma 6.11, (6.6)–(6.9).
The source Gaussian coordinate estimate (6.6) is an explicit proposition,
not an axiom. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- Source (6.6), with the variance scale `a=c*t`; both the coordinate
center and the tail event are literal. Measurability and integrability are
retained separately when applying this interface. -/
def FiniteCoordinateSubGaussian {Ω I : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : I → Ω → ℝ) (a : ℝ) : Prop :=
  ∀ (j : I) (r : ℝ), 0 ≤ r →
    μ {ω | r ≤ |X j ω-∫ ω, X j ω ∂μ|} ≤ ENNReal.ofReal (2*Real.exp (-(r^2)/a))

def finiteCumulativeCount {I : Type*} [Fintype I] (x : I → ℝ) (z : ℝ) : ℕ :=
  (Finset.univ.filter (fun i => x i ≤ z)).card

def finiteMeanIntervalCount {I : Type*} [Fintype I] (m : I → ℝ) (u v : ℝ) : ℕ :=
  (Finset.univ.filter (fun i => m i ∈ Icc u v)).card

/-- A sub-Gaussian coordinate remains in a deterministic enlarged mean
interval with probability at least one half. -/
theorem half_le_probability_of_mean_mem
    {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : I → Ω → ℝ} {a R u v : ℝ}
    (hX : ∀ j, Measurable (X j)) (hsg : FiniteCoordinateSubGaussian μ X a)
    (hR : 0 ≤ R) (hsmall : 2*Real.exp (-(R^2)/a) ≤ 1/2)
    {j : I} (hj : (∫ ω, X j ω ∂μ) ∈ Icc u v) :
    (1/2:ℝ) ≤ μ.real {ω | X j ω ∈ Icc (u-R) (v+R)} := by
  let E := {ω | R ≤ |X j ω-∫ ω, X j ω ∂μ|}
  have hE : MeasurableSet E := measurableSet_le measurable_const
    (continuous_abs.measurable.comp ((hX j).sub_const _))
  have hbad : μ.real E ≤ 1/2 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsg j R hR)).trans
      (by rw [ENNReal.toReal_ofReal (by positivity)]; exact hsmall)
  have hgood : (1/2:ℝ) ≤ μ.real Eᶜ := by
    rw [probReal_compl_eq_one_sub hE]
    linarith
  apply hgood.trans (measureReal_mono _)
  intro ω hω
  have hh : |X j ω-∫ ω, X j ω ∂μ| < R := lt_of_not_ge hω
  obtain ⟨hl, hu⟩ := abs_lt.mp hh
  exact ⟨by linarith [hj.1], by linarith [hj.2]⟩

/-- The deterministic mean locations inherit local packing from the actual
expected local particle count, the first step toward (6.7). -/
theorem finite_mean_interval_count_le_expected_enlargement
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : I → Ω → ℝ} {a R u v : ℝ}
    (hX : ∀ j, Measurable (X j)) (hsg : FiniteCoordinateSubGaussian μ X a)
    (hR : 0 ≤ R) (hsmall : 2*Real.exp (-(R^2)/a) ≤ 1/2) :
    (finiteMeanIntervalCount (fun j => ∫ ω, X j ω ∂μ) u v : ℝ) ≤
      2 * ∑ j, μ.real {ω | X j ω ∈ Icc (u-R) (v+R)} := by
  classical
  let S := Finset.univ.filter (fun j => (∫ ω, X j ω ∂μ) ∈ Icc u v)
  have hh : (S.card:ℝ)*(1/2) ≤ ∑ j ∈ S, μ.real {ω | X j ω ∈ Icc (u-R) (v+R)} := by
    calc
      _ = ∑ _j ∈ S, (1/2:ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun j hj => half_le_probability_of_mean_mem hX hsg hR hsmall
      (Finset.mem_filter.mp hj).2)
  have hs : (∑ j ∈ S, μ.real {ω | X j ω ∈ Icc (u-R) (v+R)}) ≤
      ∑ j, μ.real {ω | X j ω ∈ Icc (u-R) (v+R)} :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => measureReal_nonneg)
  change (S.card:ℝ) ≤ _
  linarith

/-- Ordered rank crossing, without any independence assumption. -/
theorem coordinate_le_of_lt_finiteCumulativeCount {n : ℕ} {x : Fin n → ℝ}
    (hx : Monotone x) {z : ℝ} (j : Fin n) (hj : j.val < finiteCumulativeCount x z) :
    x j ≤ z := by
  classical
  by_contra hh
  have hz : z < x j := lt_of_not_ge hh
  have hs : Finset.univ.filter (fun i => x i ≤ z) ⊆ Finset.Iio j := by
    intro i hi
    have hxi := (Finset.mem_filter.mp hi).2
    apply Finset.mem_Iio.mpr
    by_contra hij
    have hxji := hx (le_of_not_gt hij)
    linarith
  have hc := Finset.card_le_card hs
  have hc' : finiteCumulativeCount x z ≤ j.val := by simpa only [finiteCumulativeCount, Fin.card_Iio] using hc
  omega

theorem lt_coordinate_of_finiteCumulativeCount_le {n : ℕ} {x : Fin n → ℝ}
    (hx : Monotone x) {z : ℝ} (j : Fin n) (hj : finiteCumulativeCount x z ≤ j.val) :
    z < x j := by
  classical
  by_contra hh
  have hz : x j ≤ z := le_of_not_gt hh
  have hs : Finset.Iic j ⊆ Finset.univ.filter (fun i => x i ≤ z) := by
    intro i hi
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, (hx (Finset.mem_Iic.mp hi)).trans hz⟩
  have hc := Finset.card_le_card hs
  have hc' : j.val+1 ≤ finiteCumulativeCount x z := by simpa only [finiteCumulativeCount, Fin.card_Iic] using hc
  omega

end
end InfiniteDyson
