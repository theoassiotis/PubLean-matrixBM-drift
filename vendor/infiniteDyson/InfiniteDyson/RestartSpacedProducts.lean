module

public import InfiniteDyson.RestartSpacedMeasure
public import InfiniteDyson.ContourFactorBounds

/-! The regularized finite products of source Definition 6.19 have arbitrarily
small Gaussian type, uniformly over separated finite configurations. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal BigOperators Classical Topology

namespace InfiniteDyson

/-- Definition 6.19, in a finite set of distinct real particles. -/
def spacedRegularizedProduct (X : Finset ℝ) (a : ℝ) (z : ℂ) : ℂ :=
  ∏ c ∈ X.erase a, genusFactor (z / ((c - a : ℝ) : ℂ))

private theorem norm_genusFactor_le_linear (w : ℂ) :
    ‖genusFactor w‖ ≤ Real.exp (2 * ‖w‖) := by
  have hp : ‖1 - w‖ ≤ Real.exp ‖w‖ := by
    calc
      _ ≤ 1 + ‖w‖ := by simpa using norm_sub_le (1 : ℂ) w
      _ ≤ _ := by linarith [Real.add_one_le_exp ‖w‖]
  calc
    _ = ‖Complex.exp w‖ * ‖1 - w‖ := norm_mul _ _
    _ ≤ Real.exp ‖w‖ * Real.exp ‖w‖ :=
      mul_le_mul (Complex.norm_exp_le_exp_norm w) hp (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- A uniform head/tail product bound. Its tail coefficient tends to zero
with the splitting radius; constants are deliberately non-sharp. -/
theorem FinsetSpaced.regularizedProduct_head_tail_le {X : Finset ℝ} {d a R : ℝ}
    (hX : FinsetSpaced X d) (hd : 0 < d) (ha : a ∈ X) (hR : 0 < R) (z : ℂ) :
    ‖spacedRegularizedProduct X a z‖ ≤
      Real.exp ((4 * R / d ^ 2) * ‖z‖ + (4 / (d * R)) * ‖z‖ ^ 2) := by
  let r := ‖z‖
  let S := X.erase a
  have hD (c : ℝ) (hc : c ∈ S) : d ≤ |c - a| :=
    hX c (Finset.mem_of_mem_erase hc) a ha (Finset.ne_of_mem_erase hc)
  have hnorm (c : ℝ) : ‖z / ((c - a : ℝ) : ℂ)‖ = r / |c - a| := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  have hterm (c : ℝ) (hc : c ∈ S) :
      ‖genusFactor (z / ((c - a : ℝ) : ℂ))‖ ≤
        Real.exp (if |c - a| ≤ R then 2 * r / d else (r ^ 2 / 2) * (c - a)⁻¹ ^ 2) := by
    split_ifs with hcR
    · apply (norm_genusFactor_le_linear _).trans
      apply Real.exp_le_exp.mpr
      rw [hnorm]
      have hi : r / |c - a| ≤ r / d :=
        div_le_div_of_nonneg_left (norm_nonneg _) hd (hD c hc)
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2)
    · apply (norm_genusFactor_le_exp _).trans
      apply Real.exp_le_exp.mpr
      rw [hnorm]
      simp only [r, div_pow, inv_pow, sq_abs]
      ring_nf
      exact le_rfl
  have hhead := hX.radial_card_le hd ha hR.le
  have htail : (∑ c ∈ S.filter (fun c => ¬ |c - a| ≤ R), (c - a)⁻¹ ^ 2) ≤ 8 / (d * R) := by
    apply le_trans ?_ (hX.sum_inverseSquare_tail_le hd ha hR)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro c hc
      simp only [Finset.mem_filter] at hc ⊢
      exact ⟨hc.1, (lt_of_not_ge hc.2).le⟩
    · intro c _ _; positivity
  calc
    _ ≤ ∏ c ∈ S, Real.exp
        (if |c - a| ≤ R then 2 * r / d else (r ^ 2 / 2) * (c - a)⁻¹ ^ 2) := by
      rw [spacedRegularizedProduct, norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hterm
    _ = Real.exp (∑ c ∈ S,
        if |c - a| ≤ R then 2 * r / d else (r ^ 2 / 2) * (c - a)⁻¹ ^ 2) :=
      (Real.exp_sum _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      have hh := mul_le_mul_of_nonneg_right hhead (show 0 ≤ 2 * r / d by positivity)
      have ht := mul_le_mul_of_nonneg_left htail (show 0 ≤ r ^ 2 / 2 by positivity)
      change (((S.filter fun c => |c - a| ≤ R).card : ℝ) * (2 * r / d)) +
        (r ^ 2 / 2) * (∑ c ∈ S.filter (fun c => ¬ |c - a| ≤ R), (c - a)⁻¹ ^ 2) ≤ _
      calc
        _ ≤ (2 * R / d) * (2 * r / d) + (r ^ 2 / 2) * (8 / (d * R)) := add_le_add hh ht
        _ = _ := by dsimp [r]; ring

/-- The uniform product hypothesis (6.18) for every separated finite set.
This weaker quantitative form of (6.21) is sufficient for Proposition 6.23. -/
theorem exists_spacedRegularizedProduct_gaussian_bound {d θ : ℝ}
    (hd : 0 < d) (hθ : 0 < θ) :
    ∃ A : ℝ, 0 < A ∧ ∀ X : Finset ℝ, FinsetSpaced X d → ∀ a ∈ X, ∀ z : ℂ,
      ‖spacedRegularizedProduct X a z‖ ≤ A * Real.exp (θ * ‖z‖ ^ 2) := by
  let R := 8 / (d * θ)
  have hR : 0 < R := by dsimp [R]; positivity
  let B := 4 * R / d ^ 2
  let C := B ^ 2 / (2 * θ)
  refine ⟨Real.exp C, Real.exp_pos _, ?_⟩
  intro X hX a ha z
  apply (hX.regularizedProduct_head_tail_le hd ha hR z).trans
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have he : 4 / (d * R) = θ / 2 := by dsimp [R]; field_simp; ring
  rw [he]
  change B * ‖z‖ + θ / 2 * ‖z‖ ^ 2 ≤ C + θ * ‖z‖ ^ 2
  have heC : C * (2 * θ) = B ^ 2 := div_mul_cancel₀ _ (by positivity)
  nlinarith [sq_nonneg (θ * ‖z‖ - B)]

end InfiniteDyson
