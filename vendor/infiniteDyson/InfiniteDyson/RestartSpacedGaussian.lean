module

public import InfiniteDyson.RestartSpacedPacking
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Uniform Gaussian sums from the shifted-center packing bound. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal BigOperators Classical Topology

namespace InfiniteDyson

/-- Unit-interval counting bounds control the Gaussian sum, even when centers
coincide. Integrating intervals of length one avoids choosing a lattice. -/
theorem finite_gaussian_sum_le_of_unit_card_bound {ι : Type*} (S : Finset ι)
    (c : ι → ℝ) {B δ : ℝ} (_hB : 0 ≤ B) (hδ : 0 < δ)
    (hcount : ∀ u : ℝ, ((S.filter (fun i => c i ∈ Ico u (u + 1))).card : ℝ) ≤ B)
    (x : ℝ) :
    (∑ i ∈ S, Real.exp (-δ * (x - c i) ^ 2)) ≤
      B * Real.exp δ * Real.sqrt (Real.pi / (δ / 2)) := by
  let F (i : ι) (y : ℝ) := (Ioc (c i) (c i + 1)).indicator
    (fun _ => Real.exp (-δ * (x - c i) ^ 2)) y
  let G (y : ℝ) := Real.exp δ * Real.exp (-(δ / 2) * (x - y) ^ 2)
  have hFint (i : ι) : Integrable (F i) := by
    exact (integrableOn_const (s := Ioc (c i) (c i + 1))
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Ioc
  have hGint : Integrable G :=
    ((integrable_exp_neg_mul_sq (half_pos hδ)).comp_sub_left x).const_mul _
  have hF (i : ι) (y : ℝ) : F i y ≤
      (Ioc (c i) (c i + 1)).indicator (fun _ => G y) y := by
    by_cases hy : y ∈ Ioc (c i) (c i + 1)
    · simp only [F, Set.indicator_of_mem hy]
      dsimp [G]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have habs : (y - c i) ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
      have he : (x - y) ^ 2 ≤ 2 * (x - c i) ^ 2 + 2 := by
        nlinarith [sq_nonneg (x - c i + (y - c i))]
      nlinarith
    · simp only [F, Set.indicator_of_notMem hy, le_refl]
  have hpoint (y : ℝ) : (∑ i ∈ S, F i y) ≤ B * G y := by
    calc
      _ ≤ ∑ i ∈ S, (Ioc (c i) (c i + 1)).indicator (fun _ => G y) y :=
        Finset.sum_le_sum (fun i _ => hF i y)
      _ = ((S.filter (fun i => c i ∈ Ico (y - 1) y)).card : ℝ) * G y := by
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        have he : y ∈ Ioc (c i) (c i + 1) ↔ c i ∈ Ico (y - 1) y := by
          constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
        by_cases hy : y ∈ Ioc (c i) (c i + 1)
        · simp [hy, he.mp hy]
        · have hy' : c i ∉ Ico (y - 1) y := fun h => hy (he.mpr h)
          simp [hy, hy']
      _ ≤ B * G y := by
        apply mul_le_mul_of_nonneg_right ?_ (by dsimp [G]; positivity)
        simpa only [sub_add_cancel] using hcount (y - 1)
  have hInt := integral_mono_ae (integrable_finsetSum S (fun i _ => hFint i))
    (hGint.const_mul B) (Eventually.of_forall hpoint)
  rw [integral_finsetSum S (fun i _ => hFint i)] at hInt
  have heF (i : ι) : (∫ y, F i y) = Real.exp (-δ * (x - c i) ^ 2) := by
    dsimp only [F]
    rw [integral_indicator_const _ measurableSet_Ioc]
    simp [Measure.real_def, Real.volume_Ioc]
  simp_rw [heF] at hInt
  dsimp only [G] at hInt
  rw [integral_const_mul, integral_const_mul] at hInt
  have hshift := integral_sub_left_eq_self (fun y : ℝ => Real.exp (-(δ / 2) * y ^ 2)) volume x
  rw [hshift, integral_gaussian] at hInt
  simpa only [mul_assoc] using hInt

/-- The Gaussian sums over shifted separated centers are uniformly bounded
in the original finite node set and in the spatial point. -/
theorem exists_spacedShiftedCenter_gaussian_sum_bound {d t δ : ℝ}
    (hd : 0 < d) (ht : 0 < t) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : Finset ℝ, FinsetSpaced X d → ∀ x : ℝ,
      (∑ a ∈ X, Real.exp (-δ * (x - spacedShiftedCenter X t a) ^ 2)) ≤ C := by
  obtain ⟨B, hB, hcount⟩ := exists_spacedShiftedCenter_unit_card_bound hd ht
  refine ⟨B * Real.exp δ * Real.sqrt (Real.pi / (δ / 2)), by positivity, ?_⟩
  intro X hX x
  exact finite_gaussian_sum_le_of_unit_card_bound X (spacedShiftedCenter X t) hB.le hδ
    (hcount X hX) x

end InfiniteDyson
