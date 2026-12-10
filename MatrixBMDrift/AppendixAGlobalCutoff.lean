module
public import MatrixBMDrift.AppendixAGlobalRegularity
public import LaguerreEvolution.Internal.BoundedLipschitzVectorGlobalWellposedness

/-! # Genuine bounded Lipschitz extensions on compact Appendix-A charts -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace MatrixBMDrift

/-- A smooth finite-dimensional coefficient on a convex compact chart admits
a bounded globally Lipschitz extension which agrees exactly on that chart. -/
theorem exists_bounded_lipschitz_extension_on_compact {n : ℕ}
    (f : Row n → Row n) (K : Set (Row n)) (hK : IsCompact K) (hconv : Convex ℝ K)
    (hf : ContDiffOn ℝ 1 f K) :
    ∃ L C : ℝ≥0, ∃ g : Row n → Row n,
      (∀ i, LipschitzWith L (fun x => g x i)) ∧
      (∀ x i, ‖g x i‖ ≤ (C : ℝ)) ∧ Set.EqOn g f K := by
  obtain ⟨L, hL⟩ := hf.exists_lipschitzOnWith (by norm_num) hconv hK
  obtain ⟨g, hg, heq⟩ := hL.extend_pi
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  let C : ℝ≥0 := ⟨max C₀ 0, le_max_right _ _⟩
  let G : Row n → Row n := fun x i => max (-(C : ℝ)) (min (g x i) C)
  refine ⟨L, C, G, ?_, ?_, ?_⟩
  · intro i
    have hi : LipschitzWith L (fun x => g x i) := by
      exact LipschitzWith.of_dist_le_mul fun x y =>
        (dist_le_pi_dist (g x) (g y) i).trans (hg.dist_le_mul x y)
    exact (hi.min_const C).const_max (-(C : ℝ))
  · intro x i
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_max_left _ _,
      max_le ((neg_nonpos.mpr C.property).trans C.property) (min_le_right _ _)⟩
  · intro x hx
    funext i
    have hnorm : ‖f x i‖ ≤ (C : ℝ) :=
      (norm_le_pi_norm (f x) i).trans ((hC₀ x hx).trans (le_max_left _ _))
    have hb := abs_le.mp (show |f x i| ≤ (C : ℝ) by simpa only [Real.norm_eq_abs] using hnorm)
    change max (-(C : ℝ)) (min (g x i) C) = f x i
    rw [← congrFun (heq hx) i, min_eq_left hb.2, max_eq_right hb.1]

/-- Both exact equation-(50) coefficients have bounded globally Lipschitz
extensions on every convex compact subset of their regular domain. -/
theorem DiffusionFamily.IsAdmissible.appendix_compact_coefficient_extensions
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ} (rate : Row n)
    (hr : ∀ i, 0 ≤ rate i) (K : Set (Row n)) (hK : IsCompact K) (hconv : Convex ℝ K)
    (hinside : K ⊆ appendixRegularDomain D rate) :
    ∃ Lb Lσ Cb Cσ : ℝ≥0, ∃ b σ : Row n → Row n,
      (∀ i, LipschitzWith Lb (fun x => b x i)) ∧
      (∀ i, LipschitzWith Lσ (fun x => σ x i)) ∧
      (∀ x i, ‖b x i‖ ≤ (Cb : ℝ)) ∧ (∀ x i, ‖σ x i‖ ≤ (Cσ : ℝ)) ∧
      Set.EqOn b (appendixSingularDrift D rate) K ∧
      Set.EqOn σ (@appendixDiffusionCoefficient D n) K := by
  have hcoeff := hD.appendix_coefficients_contDiffOn rate hr
  obtain ⟨Lb, Cb, b, hbL, hbB, hbEq⟩ := exists_bounded_lipschitz_extension_on_compact
    _ K hK hconv ((hcoeff.1.mono hinside).of_le (by simp))
  obtain ⟨Lσ, Cσ, σ, hσL, hσB, hσEq⟩ := exists_bounded_lipschitz_extension_on_compact
    _ K hK hconv ((hcoeff.2.mono hinside).of_le (by simp))
  exact ⟨Lb, Lσ, Cb, Cσ, b, σ, hbL, hσL, hbB, hσB, hbEq, hσEq⟩

end MatrixBMDrift
