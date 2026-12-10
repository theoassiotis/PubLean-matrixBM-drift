module

public import InfiniteDyson.RestartSymmetricData

/-! Uniform radial packing and inverse-square tails for separated finite nodes. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal BigOperators Classical Topology

namespace InfiniteDyson

/-- A finite real node set with minimum spacing at least `d`. -/
def FinsetSpaced (X : Finset ℝ) (d : ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → d ≤ |x - y|

/-- The focal particle is removed before counting distances. -/
theorem FinsetSpaced.radial_card_le {X : Finset ℝ} {d a r : ℝ}
    (hX : FinsetSpaced X d) (hd : 0 < d) (ha : a ∈ X) (hr : 0 ≤ r) :
    (((X.erase a).filter (fun c => |c - a| ≤ r)).card : ℝ) ≤ 2 * r / d := by
  let Y := (X.erase a).filter (fun c => |c - a| ≤ r)
  have haY : a ∉ Y := by simp [Y]
  have hsub : insert a Y ⊆ X := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1
  have hb := finset_card_le_one_add_length_div_spacing (insert a Y) hd
    (a := a - r) (b := a + r) (fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · constructor <;> linarith
      · have hh := (Finset.mem_filter.mp hx).2
        rw [abs_le] at hh
        constructor <;> linarith)
    (fun x hx y hy hxy => hX x (hsub hx) y (hsub hy) hxy) (by linarith)
  rw [Finset.card_insert_of_notMem haY, Nat.cast_add, Nat.cast_one] at hb
  change (Y.card : ℝ) ≤ _
  have he : (a + r - (a - r)) / d = 2 * r / d := by ring
  rw [he] at hb
  linarith

/-- The finite radial counting measure about a node, with the node deleted. -/
def finiteSpacedDistanceMeasure (X : Finset ℝ) (a : ℝ) : Measure ℝ :=
  ∑ c ∈ X.erase a, Measure.dirac |c - a|

private theorem finiteSpacedDistanceMeasure_Ioc {X : Finset ℝ} {a r : ℝ} :
    finiteSpacedDistanceMeasure X a (Ioc 0 r) =
      (((X.erase a).filter (fun c => |c - a| ≤ r)).card : ℝ≥0∞) := by
  unfold finiteSpacedDistanceMeasure
  rw [Measure.finsetSum_apply]
  calc
    _ = ∑ c ∈ X.erase a, if |c - a| ≤ r then (1 : ℝ≥0∞) else 0 := by
      apply Finset.sum_congr rfl
      intro c hc
      have hp : 0 < |c - a| := abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hc))
      by_cases hcr : |c - a| ≤ r <;> simp [hp, hcr]
    _ = _ := by rw [← Finset.sum_filter]; simp

theorem FinsetSpaced.distanceMeasure_Ioc_le {X : Finset ℝ} {d a : ℝ}
    (hX : FinsetSpaced X d) (hd : 0 < d) (ha : a ∈ X) {r : ℝ} (hr : 0 < r) :
    finiteSpacedDistanceMeasure X a (Ioc 0 r) ≤ ENNReal.ofReal ((2 / d) * r) := by
  rw [finiteSpacedDistanceMeasure_Ioc, ← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  convert hX.radial_card_le hd ha hr.le using 1
  ring

/-- The inverse-square mass outside radius `R` is uniformly small. This is
the source head/tail estimate with an explicit, non-sharp dyadic constant. -/
theorem FinsetSpaced.sum_inverseSquare_tail_le {X : Finset ℝ} {d a R : ℝ}
    (hX : FinsetSpaced X d) (hd : 0 < d) (ha : a ∈ X) (hR : 0 < R) :
    (∑ c ∈ (X.erase a).filter (fun c => R ≤ |c - a|), (c - a)⁻¹ ^ 2) ≤ 8 / (d * R) := by
  have htail := lintegral_inverseSquare_tail_le_of_power_count
    (finiteSpacedDistanceMeasure X a) (q := 1) (C := 2 / d) (by norm_num)
    (by positivity) (fun r hr => by
      simpa only [Real.rpow_one] using hX.distanceMeasure_Ioc_le hd ha hr) hR
  have he : (∫⁻ u in Ici R, ENNReal.ofReal (u⁻¹ ^ 2) ∂finiteSpacedDistanceMeasure X a) =
      ENNReal.ofReal (∑ c ∈ (X.erase a).filter (fun c => R ≤ |c - a|), (c - a)⁻¹ ^ 2) := by
    rw [← lintegral_indicator measurableSet_Ici, finiteSpacedDistanceMeasure,
      lintegral_finsetSum_measure]
    simp only [lintegral_dirac]
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c hc
    by_cases hcr : R ≤ |c - a|
    · simp only [mem_Ici, hcr, Set.indicator_of_mem, ite_eq_left]
      congr 1
      simp [inv_pow, sq_abs]
    · simp [hcr]
  rw [he] at htail
  have heR : (((2 / d * (2 : ℝ) ^ (1 : ℝ)) /
      (1 - (2 : ℝ) ^ ((1 : ℝ) - 2))) * R ^ ((1 : ℝ) - 2)) = 8 / (d * R) := by
    norm_num [Real.rpow_neg_one]
    ring
  rw [heR] at htail
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htail

end InfiniteDyson
