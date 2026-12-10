module

public import InfiniteDyson.RestartDysonCoordinateConcentrationSemigroup
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pi

/-! Dimension-free squared-gradient control from Euclidean Lipschitz
contraction, for the exponential backward-test proof of (6.6). -/

@[expose] public section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators CompactlySupported
namespace InfiniteDyson
noncomputable section

private theorem finiteRowEuclideanDistance_line {ι : Type*} [Fintype ι]
    (x v : ι → ℝ) (r : ℝ) :
    finiteRowEuclideanDistance (x + r • v) x = |r| * Real.sqrt (∑ i, v i ^ 2) := by
  unfold finiteRowEuclideanDistance
  have he : (∑ i, ((x + r • v) i - x i) ^ 2) = r ^ 2 * ∑ i, v i ^ 2 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, mul_pow,
      Finset.mul_sum]
  rw [he, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

/-- A differentiable Euclidean one-Lipschitz function has a derivative
bounded in every direction, with no dimension factor. -/
theorem hasFDerivAt_euclidean_direction_bound {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → ℝ} {L : (ι → ℝ) →L[ℝ] ℝ} {x : ι → ℝ}
    (hL : HasFDerivAt f L x)
    (hf : ∀ᶠ y in 𝓝 x, |f y - f x| ≤ finiteRowEuclideanDistance y x) (v : ι → ℝ) :
    |L v| ≤ Real.sqrt (∑ i, v i ^ 2) := by
  have hline : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const v |>.const_add x
  have hL' : HasFDerivAt f L (x + (0:ℝ) • v) := by simpa using hL
  have hd := hL'.comp_hasDerivAt 0 hline
  have hb := hd.le_of_lip' (Real.sqrt_nonneg (∑ i, v i ^ 2)) ?_
  · simpa only [Real.norm_eq_abs] using hb
  · have hcont : Continuous (fun r : ℝ => x + r • v) := continuous_const.add (continuous_id.smul continuous_const)
    have he0 : (fun r : ℝ => x + r • v) 0 = x := by ext i; simp
    have ht : Tendsto (fun r : ℝ => x + r • v) (𝓝 0) (𝓝 x) :=
      hcont.tendsto' 0 x he0
    have hev := ht.eventually hf
    filter_upwards [hev] with r hr
    simpa only [Function.comp_apply, he0, zero_smul, add_zero, sub_zero, Real.norm_eq_abs,
      finiteRowEuclideanDistance_line, mul_comm] using hr

/-- The sum of squared coordinate derivatives is at most one. This is the
exact carré-du-champ bound needed with unit independent Brownian noise. -/
theorem hasFDerivAt_sum_partial_sq_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {L : (ι → ℝ) →L[ℝ] ℝ} {x : ι → ℝ}
    (hL : HasFDerivAt f L x)
    (hf : ∀ᶠ y in 𝓝 x, |f y - f x| ≤ finiteRowEuclideanDistance y x) :
    (∑ i, (L (Pi.single i 1)) ^ 2) ≤ 1 := by
  let v : ι → ℝ := fun i => L (Pi.single i 1)
  let A : ℝ := ∑ i, v i ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hvec : v = ∑ i, v i • Pi.single i (1:ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have he : L v = A := by
    conv_lhs => rw [hvec]
    simp only [map_sum, map_smul, smul_eq_mul]
    change (∑ i, v i * v i) = ∑ i, v i ^ 2
    simp only [pow_two]
  have hb := hasFDerivAt_euclidean_direction_bound hL hf v
  rw [he, abs_of_nonneg hA] at hb
  have hs := Real.sq_sqrt hA
  have hn := Real.sqrt_nonneg A
  change A ≤ 1
  nlinarith

/-- The actual positive-time Gaussian Dyson backward test has unit
squared-gradient bound, independent of the row size and initial state. -/
theorem finiteGaussianBackwardJets_sum_partial_sq_le_one {n : ℕ}
    (f : C_c((Fin n → ℝ), ℝ))
    (hf : ∀ x y, |f x - f y| ≤ finiteRowEuclideanDistance x y)
    {t : ℝ} (ht : 0 < t) {x : Fin n → ℝ} (hx : StrictMono x) :
    (∑ i, ((finiteGaussianBackwardJets f).partial i t x) ^ 2) ≤ 1 := by
  apply hasFDerivAt_sum_partial_sq_le_one
    ((finiteGaussianBackwardJets f).hasFDerivAt_space t x ⟨ht,hx⟩)
  have ht0 : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  filter_upwards [(InterlacingDiffusions.isOpen_strictChamber n).mem_nhds hx] with y hy
  have he₁ := finiteGaussianBackward_eq_integral_gaussianDyson f ht0
    (⟨y,hy⟩ : InterlacingDiffusions.StrictY n)
  have he₂ := finiteGaussianBackward_eq_integral_gaussianDyson f ht0
    (⟨x,hx⟩ : InterlacingDiffusions.StrictY n)
  rw [Real.coe_toNNReal t ht.le] at he₁ he₂
  rw [he₁,he₂]
  exact gaussianDyson_integral_euclidean_lipschitz f.toBoundedContinuousFunction hf
    t.toNNReal ⟨y,hy⟩ ⟨x,hx⟩

end
end InfiniteDyson
