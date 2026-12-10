module

public import InfiniteDyson.CanonicalContinuity
public import InfiniteDyson.ParameterBounds
public import InfiniteDyson.ContourFactorBounds
public import InfiniteDyson.Kernels
public import Mathlib.Topology.Algebra.InfiniteSum.Field
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Assiotis–Li, arXiv:2609.26386v1, Proposition 3.3 (3.2).
Canonical tails satisfy square-mass bounds. A finite-head linear type,
separation and absorption into a small quadratic exponential give compact
horizontal reciprocal bounds. `canonical_growth_bounds` combines these
with Lemmas 3.4 and 3.5. 







-/

@[expose] public section

open Filter Finset Set
open scoped BigOperators Topology

namespace InfiniteDyson

noncomputable section

/-- Absolute convergence of the genus-factor deviations at every point. -/
theorem summable_norm_genusFactor_sub_one {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i) ^ 2)) (z : ℂ) :
    Summable (fun i => ‖genusFactor (z * (a i : ℂ)) - 1‖) := by
  by_cases hz : z = 0
  · simp [hz, genusFactor]
  have hp : 0 < ‖z‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hz)
  have hs := (tendsto_abs_of_summable_sq ha).eventually_le_const hp
  have hb : ∀ᶠ i in atTop,
      ‖genusFactor (z * (a i : ℂ)) - 1‖ ≤ (3 * ‖z‖ ^ 2) * (a i) ^ 2 := by
    filter_upwards [hs] with i hi
    have hn : ‖z * (a i : ℂ)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans_eq
        (mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz))
    calc
      ‖genusFactor (z * (a i : ℂ)) - 1‖ ≤ 3 * ‖z * (a i : ℂ)‖ ^ 2 :=
        norm_genusFactor_sub_one_le hn
      _ = (3 * ‖z‖ ^ 2) * (a i) ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
  exact (ha.mul_left (3 * ‖z‖ ^ 2)).of_norm_bounded_eventually
    (by simpa only [norm_norm, Nat.cofinite_eq_atTop] using hb)

@[simp] theorem genusFactor_eq_zero_iff (w : ℂ) : genusFactor w = 0 ↔ w = 1 := by
  simp only [genusFactor, mul_eq_zero, Complex.exp_ne_zero, false_or, sub_eq_zero]
  exact eq_comm

/-- The product convention introduces no zeros in addition to its factors. -/
theorem genusOneProduct_eq_zero_iff {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i) ^ 2)) (z : ℂ) :
    genusOneProduct a z = 0 ↔ ∃ i, z * (a i : ℂ) = 1 := by
  constructor
  · intro hz
    by_contra hn
    have hf : ∀ i, 1 + (genusFactor (z * (a i : ℂ)) - 1) ≠ 0 := by
      intro i
      rw [add_sub_cancel]
      exact mt (genusFactor_eq_zero_iff _).mp (not_exists.mp hn i)
    have ht := tprod_one_add_ne_zero_of_summable hf (summable_norm_genusFactor_sub_one ha z)
    apply ht
    simpa only [add_sub_cancel, genusOneProduct] using hz
  · rintro ⟨i, hi⟩
    exact tprod_of_exists_eq_zero ⟨i, (genusFactor_eq_zero_iff _).mpr hi⟩

/-- A real reciprocal coordinate cannot create a nonreal zero. -/
theorem genusOneProduct_ne_zero_of_im_ne_zero {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i) ^ 2)) {z : ℂ} (hz : z.im ≠ 0) :
    genusOneProduct a z ≠ 0 := by
  rw [ne_eq, genusOneProduct_eq_zero_iff ha]
  rintro ⟨i, hi⟩
  have him : z.im * a i = 0 := by
    simpa using congrArg Complex.im hi
  have hai : a i = 0 := (mul_eq_zero.mp him).resolve_left hz
  simp [hai] at hi

/-- Every zero of the full canonical function is real. -/
theorem ExtendedInitial.canonical_ne_zero_of_im_ne_zero {b : ℝ}
    (v : ExtendedInitial b) {z : ℂ} (hz : z.im ≠ 0) : v.canonical z ≠ 0 := by
  have hz0 : z ≠ 0 := by intro h; exact hz (by simp [h])
  have hp (i : ℕ) : z - (v.posInner.value i : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at this
    exact hz this
  have hn (i : ℕ) : z + (v.negInner.value i : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.zero_im] at this
    exact hz this
  have hneg : Summable (fun i => (-v.negTail.value i) ^ 2) := by
    simpa only [neg_sq] using v.negTail.squareSummable
  have hP := genusOneProduct_ne_zero_of_im_ne_zero v.posTail.squareSummable hz
  have hN := genusOneProduct_ne_zero_of_im_ne_zero hneg hz
  unfold genusOneProduct at hP hN
  simp only [Complex.ofReal_neg, mul_neg] at hN
  unfold ExtendedInitial.canonical
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ hz0))
    (Finset.prod_ne_zero_iff.mpr fun i _ => hp i))
    (Finset.prod_ne_zero_iff.mpr fun i _ => hn i)) hP) (by simpa only [neg_mul] using hN)

/-- Exact finite-head/infinite-tail decomposition, allowing zeros in the head. -/
theorem genusOneProduct_eq_head_mul_tail {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i) ^ 2)) (m : ℕ) (z : ℂ) :
    genusOneProduct a z =
      (∏ i ∈ range m, genusFactor (z * (a i : ℂ))) *
        genusOneProduct (fun i => a (i + m)) z := by
  have ht : Summable (fun i => a (i + m) ^ 2) :=
    (summable_nat_add_iff (f := fun i => (a i) ^ 2) m).mpr ha
  exact ((genusOneProduct_hasProdLocallyUniformlyOn ht).hasProd
    (Set.mem_univ z)).prod_range_mul
      (f := fun i => genusFactor (z * (a i : ℂ))) |>.tprod_eq

/-- The exact Gaussian square-mass bound for a complete genus-one product. -/
theorem norm_genusOneProduct_le_exp {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i) ^ 2)) (z : ℂ) :
    ‖genusOneProduct a z‖ ≤ Real.exp (‖z‖ ^ 2 / 2 * ∑' i, (a i) ^ 2) := by
  have hp := ((genusOneProduct_hasProdLocallyUniformlyOn ha).hasProd
    (Set.mem_univ z)).tendsto_prod_nat.norm
  have hs := (ha.hasSum.tendsto_sum_nat.const_mul (‖z‖ ^ 2 / 2)).rexp
  apply le_of_tendsto_of_tendsto hp hs
  apply Eventually.of_forall
  intro n
  dsimp only at ⊢
  rw [norm_prod, Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  calc
    _ ≤ Real.exp (‖z * (a i : ℂ)‖ ^ 2 / 2) := norm_genusFactor_le_exp _
    _ = _ := by
      congr 1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      ring

/-- The exact tail bound in the proof of Proposition 3.3. -/
theorem norm_genusOneProduct_tail_le_exp {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i) ^ 2)) (m : ℕ) (z : ℂ) :
    ‖genusOneProduct (fun i => a (i + m)) z‖ ≤
      Real.exp (‖z‖ ^ 2 / 2 * ∑' i, a (i + m) ^ 2) :=
  norm_genusOneProduct_le_exp ((summable_nat_add_iff (f := fun i => (a i) ^ 2) m).mpr ha) z

/-- Multiplication by a real coordinate preserves the squared ray equation. -/
theorem ray_sq_mul_real {z : ℂ} (hz : z.re ^ 2 = 3 * z.im ^ 2) (a : ℝ) :
    (z * (a : ℂ)).re ^ 2 = 3 * (z * (a : ℂ)).im ^ 2 := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, zero_add, mul_pow]
  rw [hz]
  ring

/-- The product is nonzero everywhere on the four sloped rays, including their vertex. -/
theorem genusOneProduct_ne_zero_on_ray_sq {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i) ^ 2)) {z : ℂ}
    (hz : z.re ^ 2 = 3 * z.im ^ 2) : genusOneProduct a z ≠ 0 := by
  rw [ne_eq, genusOneProduct_eq_zero_iff ha]
  rintro ⟨i, hi⟩
  have h := ray_sq_mul_real hz (a i)
  rw [hi] at h
  norm_num at h

/-- Lemma 3.5 passed to the complete infinite product, with exact square mass. -/
theorem inv_norm_genusOneProduct_le_exp_on_ray_sq {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i) ^ 2)) {z : ℂ}
    (hz : z.re ^ 2 = 3 * z.im ^ 2) :
    ‖genusOneProduct a z‖⁻¹ ≤ Real.exp ((z ^ 2).re / 2 * ∑' i, (a i) ^ 2) := by
  have hp := (((genusOneProduct_hasProdLocallyUniformlyOn ha).hasProd
    (Set.mem_univ z)).tendsto_prod_nat.norm).inv₀
      (norm_ne_zero_iff.mpr (genusOneProduct_ne_zero_on_ray_sq ha hz))
  have hs := (ha.hasSum.tendsto_sum_nat.const_mul ((z ^ 2).re / 2)).rexp
  apply le_of_tendsto_of_tendsto hp hs
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [norm_prod, ← Finset.prod_inv_distrib, Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun _ _ => inv_nonneg.mpr (norm_nonneg _))
  intro i _
  calc
    _ ≤ Real.exp (((z * (a i : ℂ)) ^ 2).re / 2) :=
      inv_norm_genusFactor_le_exp_on_ray_sq (ray_sq_mul_real hz (a i))
    _ = _ := by
      congr 1
      simp only [mul_pow, Complex.mul_re, ← Complex.ofReal_pow,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      ring

/-- The exact inverse bound for the removed tail on all four rays. -/
theorem inv_norm_genusOneProduct_tail_le_exp_on_ray_sq {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i) ^ 2)) (m : ℕ) {z : ℂ}
    (hz : z.re ^ 2 = 3 * z.im ^ 2) :
    ‖genusOneProduct (fun i => a (i + m)) z‖⁻¹ ≤
      Real.exp ((z ^ 2).re / 2 * ∑' i, a (i + m) ^ 2) :=
  inv_norm_genusOneProduct_le_exp_on_ray_sq ((summable_nat_add_iff (f := fun i => (a i) ^ 2) m).mpr ha) hz

/-- Gaussian and the two tails denoted by U in the proof of Proposition 3.3. -/
def ExtendedInitial.canonicalTail {b : ℝ} (v : ExtendedInitial b) (m : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (-(v.gamma2 : ℂ) * z ^ 2 / 2) *
    genusOneProduct (fun i => v.posTail.value (i + m)) z *
    genusOneProduct (fun i => -v.negTail.value (i + m)) z

/-- The finite head left after removing the Gaussian and the two infinite tails. -/
def ExtendedInitial.canonicalHead {b : ℝ} (v : ExtendedInitial b) (m : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (-(v.gamma1 : ℂ) * z) *
    z ^ (v.posInner.zeroCount + v.negInner.zeroCount) *
    (∏ j ∈ v.posInner.indices, (z - (v.posInner.value j : ℂ))) *
    (∏ j ∈ v.negInner.indices, (z + (v.negInner.value j : ℂ))) *
    (∏ j ∈ range m, genusFactor (z * (v.posTail.value j : ℂ))) *
    (∏ j ∈ range m, genusFactor (-z * (v.negTail.value j : ℂ)))

/-- Exact head-tail factorisation used in (3.4)–(3.5). No division at zeros is needed. -/
theorem ExtendedInitial.canonical_eq_head_mul_tail {b : ℝ}
    (v : ExtendedInitial b) (m : ℕ) (z : ℂ) :
    v.canonical z = v.canonicalHead m z * v.canonicalTail m z := by
  have hn : Summable (fun i => (-v.negTail.value i) ^ 2) := by
    simpa only [neg_sq] using v.negTail.squareSummable
  have hpos := genusOneProduct_eq_head_mul_tail v.posTail.squareSummable m z
  have hneg := genusOneProduct_eq_head_mul_tail hn m z
  unfold genusOneProduct at hneg
  simp only [Complex.ofReal_neg, mul_neg, ← neg_mul] at hneg
  have he : Complex.exp (-(v.gamma1 : ℂ) * z - (v.gamma2 : ℂ) * z ^ 2 / 2) =
      Complex.exp (-(v.gamma1 : ℂ) * z) * Complex.exp (-(v.gamma2 : ℂ) * z ^ 2 / 2) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  unfold ExtendedInitial.canonical canonicalHead canonicalTail
  unfold genusOneProduct at hpos ⊢
  dsimp only
  simp only [Complex.ofReal_neg, mul_neg, ← neg_mul]
  rw [hpos, hneg, he]
  ring

private theorem gaussian_norm_eq (g : ℝ) (z : ℂ) :
    ‖Complex.exp (-(g : ℂ) * z ^ 2 / 2)‖ = Real.exp (-g * (z ^ 2).re / 2) := by
  rw [Complex.norm_exp]
  congr 1
  simp

private theorem gaussian_inv_norm_eq (g : ℝ) (z : ℂ) :
    ‖Complex.exp (-(g : ℂ) * z ^ 2 / 2)‖⁻¹ = Real.exp (g * (z ^ 2).re / 2) := by
  rw [gaussian_norm_eq, ← Real.exp_neg]
  congr 1
  ring

/-- Exact tail estimate in the first half of the display following (3.3). -/
theorem ExtendedInitial.norm_canonicalTail_le_exp {b : ℝ}
    (v : ExtendedInitial b) (m : ℕ) (z : ℂ) :
    ‖v.canonicalTail m z‖ ≤
      Real.exp ((v.tailSquaresFrom m + v.gamma2) / 2 * ‖z‖ ^ 2) := by
  have hp : Summable (fun i => v.posTail.value (i + m) ^ 2) :=
    (summable_nat_add_iff (f := fun i => v.posTail.value i ^ 2) m).mpr
      v.posTail.squareSummable
  have hn : Summable (fun i => (-v.negTail.value (i + m)) ^ 2) := by
    simpa only [neg_sq] using
      (summable_nat_add_iff (f := fun i => v.negTail.value i ^ 2) m).mpr
        v.negTail.squareSummable
  have hg : ‖Complex.exp (-(v.gamma2 : ℂ) * z ^ 2 / 2)‖ ≤
      Real.exp (v.gamma2 / 2 * ‖z‖ ^ 2) := by
    rw [gaussian_norm_eq]
    apply Real.exp_le_exp.mpr
    have hr : -(z ^ 2).re ≤ ‖z‖ ^ 2 := by
      calc
        -(z ^ 2).re = (-(z ^ 2)).re := by simp
        _ ≤ ‖-(z ^ 2)‖ := Complex.re_le_norm _
        _ = ‖z‖ ^ 2 := by rw [norm_neg, norm_pow]
    nlinarith [mul_le_mul_of_nonneg_left hr v.gamma2_nonneg]
  unfold canonicalTail
  rw [norm_mul, norm_mul]
  calc
    _ ≤ Real.exp (v.gamma2 / 2 * ‖z‖ ^ 2) *
        Real.exp (‖z‖ ^ 2 / 2 * ∑' i, v.posTail.value (i + m) ^ 2) *
        Real.exp (‖z‖ ^ 2 / 2 * ∑' i, (-v.negTail.value (i + m)) ^ 2) := by
      exact mul_le_mul (mul_le_mul hg (norm_genusOneProduct_le_exp hp z)
        (norm_nonneg _) (Real.exp_pos _).le) (norm_genusOneProduct_le_exp hn z)
        (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      simp only [neg_sq, tailSquaresFrom]
      congr 1
      ring

/-- Exact inverse tail estimate on the sloped rays in Proposition 3.3. -/
theorem ExtendedInitial.inv_norm_canonicalTail_le_exp_on_ray_sq {b : ℝ}
    (v : ExtendedInitial b) (m : ℕ) {z : ℂ} (hz : z.re ^ 2 = 3 * z.im ^ 2) :
    ‖v.canonicalTail m z‖⁻¹ ≤
      Real.exp ((v.tailSquaresFrom m + v.gamma2) / 2 * (z ^ 2).re) := by
  have hp : Summable (fun i => v.posTail.value (i + m) ^ 2) :=
    (summable_nat_add_iff (f := fun i => v.posTail.value i ^ 2) m).mpr
      v.posTail.squareSummable
  have hn : Summable (fun i => (-v.negTail.value (i + m)) ^ 2) := by
    simpa only [neg_sq] using
      (summable_nat_add_iff (f := fun i => v.negTail.value i ^ 2) m).mpr
        v.negTail.squareSummable
  unfold canonicalTail
  rw [norm_mul, norm_mul, mul_inv_rev, mul_inv_rev, gaussian_inv_norm_eq]
  calc
    _ ≤ Real.exp ((z ^ 2).re / 2 * ∑' i, (-v.negTail.value (i + m)) ^ 2) *
        (Real.exp ((z ^ 2).re / 2 * ∑' i, v.posTail.value (i + m) ^ 2) *
        Real.exp (v.gamma2 * (z ^ 2).re / 2)) := by
      gcongr
      · exact inv_norm_genusOneProduct_le_exp_on_ray_sq hn hz
      · exact inv_norm_genusOneProduct_le_exp_on_ray_sq hp hz
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      simp only [neg_sq, tailSquaresFrom]
      congr 1
      ring

/-- The combined tail and Gaussian mass gives uniform Gaussian bounds after convergence. -/
theorem ExtendedInitial.Converges.eventually_canonicalTail_bounds {b : ℝ}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ᶠ n in atTop,
      (∀ z : ℂ, ‖(u n).canonicalTail m z‖ ≤
        Real.exp ((v.gamma2 + ε) / 2 * ‖z‖ ^ 2)) ∧
      (∀ z : ℂ, z.re ^ 2 = 3 * z.im ^ 2 → ‖(u n).canonicalTail m z‖⁻¹ ≤
        Real.exp ((v.gamma2 + ε) / 2 * (z ^ 2).re)) := by
  obtain ⟨m, hm⟩ := h.eventually_tailSquaresFrom_add_gamma2_le he
  refine ⟨m, hm.mono ?_⟩
  intro n hn
  constructor
  · intro z
    apply ((u n).norm_canonicalTail_le_exp m z).trans
    exact Real.exp_le_exp.mpr (by gcongr)
  · intro z hz
    apply ((u n).inv_norm_canonicalTail_le_exp_on_ray_sq m hz).trans
    apply Real.exp_le_exp.mpr
    have hz0 : 0 ≤ (z ^ 2).re := by
      simp only [pow_two, Complex.mul_re]
      nlinarith [sq_nonneg z.im]
    gcongr

/-- A fixed linear exponential is absorbed into any positive Gaussian error. -/
theorem exp_linear_le_const_mul_exp_sq {ε L r : ℝ} (he : 0 < ε) :
    Real.exp (L * r) ≤ Real.exp (L ^ 2 / (4 * ε)) * Real.exp (ε * r ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hs : 0 ≤ (2 * ε * r - L) ^ 2 := sq_nonneg _
  have hd : 0 < 4 * ε := by positivity
  have hm : L * r * (4 * ε) ≤ (L ^ 2 / (4 * ε) + ε * r ^ 2) * (4 * ε) := by
    rw [add_mul, div_mul_cancel₀ _ hd.ne']
    nlinarith
  exact (mul_le_mul_iff_of_pos_right hd).mp hm

private theorem norm_sub_real_le_linear_exp {a b : ℝ} (ha : |a| ≤ b)
    (hb : 0 ≤ b) (z : ℂ) :
    ‖z - (a : ℂ)‖ ≤ (1 + b) * Real.exp ‖z‖ := by
  have h1 : 1 ≤ Real.exp ‖z‖ := Real.one_le_exp (norm_nonneg _)
  have hr : ‖z‖ ≤ Real.exp ‖z‖ := by linarith [Real.add_one_le_exp ‖z‖]
  calc
    _ ≤ ‖z‖ + |a| := by simpa using norm_sub_le z (a : ℂ)
    _ ≤ ‖z‖ + b := by linarith
    _ ≤ (1 + b) * Real.exp ‖z‖ := by nlinarith

private theorem norm_genusFactor_mul_real_le_linear_exp {a A : ℝ}
    (ha : |a| ≤ A) (hA : 0 ≤ A) (z : ℂ) :
    ‖genusFactor (z * (a : ℂ))‖ ≤
      (1 + A) * Real.exp ((A + 1) * ‖z‖) := by
  have hnorm : ‖z * (a : ℂ)‖ ≤ A * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [norm_nonneg z]
  have hexp : ‖Complex.exp (z * (a : ℂ))‖ ≤ Real.exp (A * ‖z‖) :=
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hnorm)
  have hpoly : ‖1 - z * (a : ℂ)‖ ≤ (1 + A) * Real.exp ‖z‖ := by
    have h1 := Real.one_le_exp (norm_nonneg z)
    have hr : ‖z‖ ≤ Real.exp ‖z‖ := by linarith [Real.add_one_le_exp ‖z‖]
    calc
      _ ≤ 1 + ‖z * (a : ℂ)‖ := by simpa using norm_sub_le (1 : ℂ) (z * (a : ℂ))
      _ ≤ 1 + A * ‖z‖ := by linarith
      _ ≤ (1 + A) * Real.exp ‖z‖ := by nlinarith
  calc
    _ = ‖Complex.exp (z * (a : ℂ))‖ * ‖1 - z * (a : ℂ)‖ := norm_mul _ _
    _ ≤ Real.exp (A * ‖z‖) * ((1 + A) * Real.exp ‖z‖) :=
      mul_le_mul hexp hpoly (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

private theorem norm_inner_polynomial_le {b : ℝ} (a : InnerRoots b) (z : ℂ) :
    ‖z ^ a.zeroCount * ∏ j ∈ a.indices, (z - (a.value j : ℂ))‖ ≤
      ((1 + b) * Real.exp ‖z‖) ^ a.degree := by
  have hb : 0 ≤ b := (a.nonneg 0).trans a.belowCutoff.le
  have hbase : 0 ≤ (1 + b) * Real.exp ‖z‖ := by positivity
  have hz : ‖z‖ ≤ (1 + b) * Real.exp ‖z‖ := by
    have h1 := Real.one_le_exp (norm_nonneg z)
    have hr : ‖z‖ ≤ Real.exp ‖z‖ := by linarith [Real.add_one_le_exp ‖z‖]
    nlinarith
  rw [norm_mul, norm_pow, norm_prod, InnerRoots.degree, pow_add]
  have hprod : (∏ j ∈ a.indices, ‖z - (a.value j : ℂ)‖) ≤
      ((1 + b) * Real.exp ‖z‖) ^ a.indices.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro j _
    apply norm_sub_real_le_linear_exp _ hb z
    rw [abs_of_nonneg (a.nonneg j)]
    exact (a.ordered (Nat.zero_le _)).trans a.belowCutoff.le
  calc
    _ ≤ ((1 + b) * Real.exp ‖z‖) ^ a.zeroCount *
        ((1 + b) * Real.exp ‖z‖) ^ a.indices.card :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _) hprod
        (Finset.prod_nonneg fun _ _ => norm_nonneg _) (pow_nonneg hbase _)
    _ = _ := mul_comm _ _

/-- Bounded degree and bounded finite parameters give uniformly bounded linear type. -/
theorem ExtendedInitial.norm_canonicalHead_le_linear_exp {b : ℝ}
    (hb : 0 < b) (v : ExtendedInitial b) (m : ℕ) {G : ℝ}
    (hG : |v.gamma1| ≤ G) (z : ℂ) :
    ‖v.canonicalHead m z‖ ≤
      ((1 + b) ^ (v.posInner.degree + v.negInner.degree) * (1 + b⁻¹) ^ (2 * m)) *
        Real.exp ((G + (v.posInner.degree + v.negInner.degree : ℕ) +
          (2 * m : ℕ) * (b⁻¹ + 1)) * ‖z‖) := by
  let B := (1 + b) * Real.exp ‖z‖
  let T := (1 + b⁻¹) * Real.exp ((b⁻¹ + 1) * ‖z‖)
  let P := z ^ v.posInner.zeroCount *
    ∏ j ∈ v.posInner.indices, (z - (v.posInner.value j : ℂ))
  let N := z ^ v.negInner.zeroCount *
    ∏ j ∈ v.negInner.indices, (z + (v.negInner.value j : ℂ))
  have hp : ‖P‖ ≤ B ^ v.posInner.degree := norm_inner_polynomial_le _ _
  have hn : ‖N‖ ≤ B ^ v.negInner.degree := by
    have hn := norm_inner_polynomial_le v.negInner (-z)
    have he (j : ℕ) : ‖-z - (v.negInner.value j : ℂ)‖ =
        ‖z + (v.negInner.value j : ℂ)‖ := by
      rw [show -z - (v.negInner.value j : ℂ) = -(z + (v.negInner.value j : ℂ)) by ring,
        norm_neg]
    simpa only [norm_mul, norm_pow, norm_prod, norm_neg, he, N, B] using hn
  have hg : ‖Complex.exp (-(v.gamma1 : ℂ) * z)‖ ≤ Real.exp (G * ‖z‖) := by
    apply (Complex.norm_exp_le_exp_norm _).trans
    apply Real.exp_le_exp.mpr
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hG (norm_nonneg _)
  have hcoord (a : ReciprocalTail b) (j : ℕ) : |a.value j| ≤ b⁻¹ := by
    rw [abs_of_nonneg (a.nonneg j)]
    exact (a.ordered (Nat.zero_le _)).trans a.belowCutoff.le
  have htP : ‖∏ j ∈ range m, genusFactor (z * (v.posTail.value j : ℂ))‖ ≤ T ^ m := by
    rw [norm_prod]
    calc
      _ ≤ ∏ _j ∈ range m, T := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun j _ => norm_genusFactor_mul_real_le_linear_exp (hcoord _ j) (inv_nonneg.mpr hb.le) z)
      _ = T ^ m := by simp
  have htN : ‖∏ j ∈ range m, genusFactor (-z * (v.negTail.value j : ℂ))‖ ≤ T ^ m := by
    rw [norm_prod]
    calc
      _ ≤ ∏ _j ∈ range m, T := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro j _
        simpa only [norm_neg, T] using
          norm_genusFactor_mul_real_le_linear_exp (hcoord v.negTail j) (inv_nonneg.mpr hb.le) (-z)
      _ = T ^ m := by simp
  have hform : v.canonicalHead m z =
      Complex.exp (-(v.gamma1 : ℂ) * z) * P * N *
        (∏ j ∈ range m, genusFactor (z * (v.posTail.value j : ℂ))) *
        (∏ j ∈ range m, genusFactor (-z * (v.negTail.value j : ℂ))) := by
    unfold canonicalHead P N
    rw [pow_add]
    ring
  rw [hform, norm_mul, norm_mul, norm_mul, norm_mul]
  calc
    _ ≤ Real.exp (G * ‖z‖) * B ^ v.posInner.degree * B ^ v.negInner.degree * T ^ m * T ^ m := by
      gcongr
    _ = Real.exp (G * ‖z‖) * B ^ (v.posInner.degree + v.negInner.degree) * T ^ (2 * m) := by
      rw [pow_add, two_mul, pow_add]
      ring
    _ = _ := by
      dsimp only [B, T]
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      rw [show Real.exp (G * ‖z‖) *
          ((1 + b) ^ (v.posInner.degree + v.negInner.degree) *
          Real.exp (((v.posInner.degree : ℝ) + v.negInner.degree) * ‖z‖)) *
          ((1 + b⁻¹) ^ (2 * m) * Real.exp ((2 * (m : ℝ)) * ((b⁻¹ + 1) * ‖z‖))) =
          ((1 + b) ^ (v.posInner.degree + v.negInner.degree) * (1 + b⁻¹) ^ (2 * m)) *
          (Real.exp (G * ‖z‖) * Real.exp (((v.posInner.degree : ℝ) + v.negInner.degree) * ‖z‖) *
          Real.exp ((2 * (m : ℝ)) * ((b⁻¹ + 1) * ‖z‖))) by ring]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 2
      ring

/-- The global upper half of Proposition 3.3, with a single constant and eventual index. -/
theorem ExtendedInitial.Converges.eventually_norm_canonical_le_exp {b : ℝ}
    (hb : 0 < b) {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ z : ℂ,
      ‖(u n).canonical z‖ ≤ C * Real.exp ((v.gamma2 + ε) / 2 * ‖z‖ ^ 2) := by
  obtain ⟨m, hm⟩ := h.eventually_canonicalTail_bounds (show 0 < ε / 2 by positivity)
  let G := |v.gamma1| + 1
  let D := v.posInner.degree + v.negInner.degree
  let C₀ := (1 + b) ^ D * (1 + b⁻¹) ^ (2 * m)
  let L := G + (D : ℝ) + (2 * m : ℕ) * (b⁻¹ + 1)
  let C := C₀ * Real.exp (L ^ 2 / (4 * (ε / 4)))
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨C, mul_pos hC₀ (Real.exp_pos _), ?_⟩
  have hG : ∀ᶠ n in atTop, |(u n).gamma1| ≤ G :=
    h.2.2.2.2.2.1.abs.eventually_le_const (lt_add_one _)
  filter_upwards [hm, hG, h.2.2.2.2.1] with n htail hg hdeg z
  have hhead : ‖(u n).canonicalHead m z‖ ≤ C₀ * Real.exp (L * ‖z‖) := by
    have hh := (u n).norm_canonicalHead_le_linear_exp hb m hg z
    simpa only [hdeg.1, hdeg.2, C₀, L, D] using hh
  rw [(u n).canonical_eq_head_mul_tail m z, norm_mul]
  calc
    _ ≤ (C₀ * Real.exp (L * ‖z‖)) *
        Real.exp ((v.gamma2 + ε / 2) / 2 * ‖z‖ ^ 2) :=
      mul_le_mul hhead (htail.1 z) (norm_nonneg _) (mul_nonneg hC₀.le (Real.exp_pos _).le)
    _ ≤ (C₀ * (Real.exp (L ^ 2 / (4 * (ε / 4))) * Real.exp (ε / 4 * ‖z‖ ^ 2))) *
        Real.exp ((v.gamma2 + ε / 2) / 2 * ‖z‖ ^ 2) := by
      gcongr
      exact exp_linear_le_const_mul_exp_sq (show 0 < ε / 4 by positivity)
    _ = C * Real.exp ((v.gamma2 + ε) / 2 * ‖z‖ ^ 2) := by
      have heq : ε / 4 * ‖z‖ ^ 2 + (v.gamma2 + ε / 2) / 2 * ‖z‖ ^ 2 =
          (v.gamma2 + ε) / 2 * ‖z‖ ^ 2 := by ring
      calc
        _ = C * (Real.exp (ε / 4 * ‖z‖ ^ 2) *
            Real.exp ((v.gamma2 + ε / 2) / 2 * ‖z‖ ^ 2)) := by dsimp only [C]; ring
        _ = _ := by rw [← Real.exp_add, heq]

/-- The global upper estimate passes to the limiting canonical function with the same constant. -/
theorem ExtendedInitial.Converges.norm_canonical_le_exp {b : ℝ}
    (hb : 0 < b) {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      (∀ᶠ n in atTop, ∀ z : ℂ,
        ‖(u n).canonical z‖ ≤ C * Real.exp ((v.gamma2 + ε) / 2 * ‖z‖ ^ 2)) ∧
      (∀ z : ℂ, ‖v.canonical z‖ ≤ C * Real.exp ((v.gamma2 + ε) / 2 * ‖z‖ ^ 2)) := by
  obtain ⟨C, hC, hn⟩ := h.eventually_norm_canonical_le_exp hb he
  refine ⟨C, hC, hn, fun z => ?_⟩
  have ht := ((canonical_continuity hb h).tendstoLocallyUniformlyOn (s := univ)).tendsto_at
    (Set.mem_univ z)
  exact le_of_tendsto ht.norm (hn.mono fun n hn => hn z)

private theorem inv_norm_genusFactor_mul_real_le_linear_exp {a A : ℝ}
    (ha : |a| ≤ A) (_hA : 0 ≤ A) {z : ℂ} (hz : z.re ^ 2 = 3 * z.im ^ 2) :
    ‖genusFactor (z * (a : ℂ))‖⁻¹ ≤ 2 * Real.exp (A * ‖z‖) := by
  let w := z * (a : ℂ)
  have hsq : 1 / 4 ≤ ‖1 - w‖ ^ 2 := by
    rw [norm_one_sub_sq_on_ray (ray_sq_mul_real hz a)]
    exact contourRayQuadratic_ge_quarter _
  have hsep : 1 / 2 ≤ ‖1 - w‖ := by nlinarith [norm_nonneg (1 - w)]
  have hpos : 0 < ‖1 - w‖ := by linarith
  have hi : ‖1 - w‖⁻¹ ≤ 2 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hsep
    norm_num at h
    exact h
  have he : ‖Complex.exp w‖⁻¹ ≤ Real.exp (A * ‖z‖) := by
    rw [Complex.norm_exp, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    calc
      -w.re = (-w).re := by simp
      _ ≤ ‖-w‖ := Complex.re_le_norm _
      _ = ‖z‖ * |a| := by dsimp only [w]; rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ A * ‖z‖ := by nlinarith [norm_nonneg z]
  change ‖Complex.exp w * (1 - w)‖⁻¹ ≤ _
  rw [norm_mul, mul_inv_rev]
  exact mul_le_mul hi he (inv_nonneg.mpr (norm_nonneg _)) (by norm_num)

/-- On the sloped contour the finite head has uniformly bounded inverse linear type. -/
theorem ExtendedInitial.inv_norm_canonicalHead_le_linear_exp_on_ray_sq {b : ℝ}
    (hb : 0 < b) (v : ExtendedInitial b) (m : ℕ) {G : ℝ}
    (hG : |v.gamma1| ≤ G) {z : ℂ} (hz : z.re ^ 2 = 3 * z.im ^ 2)
    (hzi : 1 ≤ |z.im|) :
    ‖v.canonicalHead m z‖⁻¹ ≤
      (2 : ℝ) ^ (2 * m) * Real.exp ((G + (2 * m : ℕ) * b⁻¹) * ‖z‖) := by
  have hz1 : 1 ≤ ‖z‖ := hzi.trans (Complex.abs_im_le_norm z)
  have hg : ‖Complex.exp (-(v.gamma1 : ℂ) * z)‖⁻¹ ≤ Real.exp (G * ‖z‖) := by
    rw [Complex.norm_exp, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    calc
      -(-(v.gamma1 : ℂ) * z).re = ((v.gamma1 : ℂ) * z).re := by simp
      _ ≤ ‖(v.gamma1 : ℂ) * z‖ := Complex.re_le_norm _
      _ ≤ G * ‖z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hG (norm_nonneg _)
  have hzP : ‖z ^ (v.posInner.zeroCount + v.negInner.zeroCount)‖⁻¹ ≤ 1 := by
    rw [norm_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hz1)
  have hp : ‖∏ j ∈ v.posInner.indices, (z - (v.posInner.value j : ℂ))‖⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    rw [norm_prod]
    apply Finset.one_le_prod₀
    intro j _
    apply hzi.trans
    simpa using Complex.abs_im_le_norm (z - (v.posInner.value j : ℂ))
  have hn : ‖∏ j ∈ v.negInner.indices, (z + (v.negInner.value j : ℂ))‖⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    rw [norm_prod]
    apply Finset.one_le_prod₀
    intro j _
    apply hzi.trans
    simpa using Complex.abs_im_le_norm (z + (v.negInner.value j : ℂ))
  let T := 2 * Real.exp (b⁻¹ * ‖z‖)
  have hcoord (a : ReciprocalTail b) (j : ℕ) : |a.value j| ≤ b⁻¹ := by
    rw [abs_of_nonneg (a.nonneg j)]
    exact (a.ordered (Nat.zero_le _)).trans a.belowCutoff.le
  have htP : ‖∏ j ∈ range m, genusFactor (z * (v.posTail.value j : ℂ))‖⁻¹ ≤ T ^ m := by
    rw [norm_prod, ← Finset.prod_inv_distrib]
    calc
      _ ≤ ∏ _j ∈ range m, T := Finset.prod_le_prod₀
        (fun _ _ => inv_nonneg.mpr (norm_nonneg _))
        (fun j _ => inv_norm_genusFactor_mul_real_le_linear_exp (hcoord _ j) (inv_nonneg.mpr hb.le) hz)
      _ = T ^ m := by simp
  have htN : ‖∏ j ∈ range m, genusFactor (-z * (v.negTail.value j : ℂ))‖⁻¹ ≤ T ^ m := by
    rw [norm_prod, ← Finset.prod_inv_distrib]
    calc
      _ ≤ ∏ _j ∈ range m, T := by
        apply Finset.prod_le_prod₀ (fun _ _ => inv_nonneg.mpr (norm_nonneg _))
        intro j _
        have hzr : (-z).re ^ 2 = 3 * (-z).im ^ 2 := by simpa using hz
        simpa only [norm_neg, T] using
          inv_norm_genusFactor_mul_real_le_linear_exp (hcoord v.negTail j) (inv_nonneg.mpr hb.le) hzr
      _ = T ^ m := by simp
  unfold canonicalHead
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
  simp only [mul_inv_rev]
  calc
    _ ≤ T ^ m * (T ^ m * (1 * (1 * (1 * Real.exp (G * ‖z‖))))) := by gcongr
    _ = (2 : ℝ) ^ (2 * m) * Real.exp ((G + (2 * m : ℕ) * b⁻¹) * ‖z‖) := by
      simp only [one_mul]
      rw [show T ^ m * (T ^ m * Real.exp (G * ‖z‖)) = T ^ (2 * m) * Real.exp (G * ‖z‖) by
        rw [two_mul, pow_add]; ring]
      dsimp only [T]
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- On the four rays the squared norm is twice the real quadratic coordinate. -/
theorem norm_sq_eq_two_re_sq_on_ray {z : ℂ} (hz : z.re ^ 2 = 3 * z.im ^ 2) :
    ‖z‖ ^ 2 = 2 * (z ^ 2).re := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [pow_two, Complex.mul_re] at ⊢
  nlinarith

/-- The reciprocal half of Proposition 3.3 on the full sloped part of the contour. -/
theorem ExtendedInitial.Converges.eventually_inv_norm_canonical_le_exp_on_rays {b : ℝ}
    (hb : 0 < b) {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ z : ℂ,
      z.re ^ 2 = 3 * z.im ^ 2 → 1 ≤ |z.im| →
      ‖(u n).canonical z‖⁻¹ ≤ C * Real.exp ((v.gamma2 + ε) / 2 * (z ^ 2).re) := by
  obtain ⟨m, hm⟩ := h.eventually_canonicalTail_bounds (show 0 < ε / 2 by positivity)
  let G := |v.gamma1| + 1
  let C₀ := (2 : ℝ) ^ (2 * m)
  let L := G + (2 * m : ℕ) * b⁻¹
  let C := C₀ * Real.exp (L ^ 2 / (4 * (ε / 8)))
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨C, mul_pos hC₀ (Real.exp_pos _), ?_⟩
  have hG : ∀ᶠ n in atTop, |(u n).gamma1| ≤ G :=
    h.2.2.2.2.2.1.abs.eventually_le_const (lt_add_one _)
  filter_upwards [hm, hG] with n htail hg z hz hzi
  have hhead : ‖(u n).canonicalHead m z‖⁻¹ ≤ C₀ * Real.exp (L * ‖z‖) :=
    (u n).inv_norm_canonicalHead_le_linear_exp_on_ray_sq hb m hg hz hzi
  rw [(u n).canonical_eq_head_mul_tail m z, norm_mul, mul_inv_rev, mul_comm]
  calc
    _ ≤ (C₀ * Real.exp (L * ‖z‖)) *
        Real.exp ((v.gamma2 + ε / 2) / 2 * (z ^ 2).re) :=
      mul_le_mul hhead (htail.2 z hz) (inv_nonneg.mpr (norm_nonneg _))
        (mul_nonneg hC₀.le (Real.exp_pos _).le)
    _ ≤ (C₀ * (Real.exp (L ^ 2 / (4 * (ε / 8))) * Real.exp (ε / 8 * ‖z‖ ^ 2))) *
        Real.exp ((v.gamma2 + ε / 2) / 2 * (z ^ 2).re) := by
      gcongr
      exact exp_linear_le_const_mul_exp_sq (show 0 < ε / 8 by positivity)
    _ = C * Real.exp ((v.gamma2 + ε) / 2 * (z ^ 2).re) := by
      have heq : ε / 8 * ‖z‖ ^ 2 + (v.gamma2 + ε / 2) / 2 * (z ^ 2).re =
          (v.gamma2 + ε) / 2 * (z ^ 2).re := by
        rw [norm_sq_eq_two_re_sq_on_ray hz]
        ring
      calc
        _ = C * (Real.exp (ε / 8 * ‖z‖ ^ 2) *
            Real.exp ((v.gamma2 + ε / 2) / 2 * (z ^ 2).re)) := by dsimp only [C]; ring
        _ = _ := by rw [← Real.exp_add, heq]

/-- Compact convergence and a real zero set give a uniform reciprocal bound off the real line. -/
theorem ExtendedInitial.Converges.eventually_inv_norm_canonical_bounded_on_compact {b : ℝ}
    (hb : 0 < b) {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) {K : Set ℂ} (hK : IsCompact K)
    (hreal : ∀ z ∈ K, z.im ≠ 0) :
    ∃ C : ℝ, 0 < C ∧
      (∀ᶠ n in atTop, ∀ z ∈ K, ‖(u n).canonical z‖⁻¹ ≤ C) ∧
      (∀ z ∈ K, ‖v.canonical z‖⁻¹ ≤ C) := by
  obtain ⟨a, ha, hbound⟩ := hK.exists_forall_le'
    v.canonical_entire.continuous.norm.continuousOn
    (fun z hz => norm_pos_iff.mpr (v.canonical_ne_zero_of_im_ne_zero (hreal z hz)))
  have hu : TendstoUniformlyOn (fun n => (u n).canonical) v.canonical atTop K :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp
      ((canonical_continuity hb h).tendstoLocallyUniformlyOn (s := univ)) K (subset_univ K) hK
  have hhalf : 0 < a / 2 := by positivity
  refine ⟨(a / 2)⁻¹, inv_pos.mpr hhalf, ?_, ?_⟩
  · filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hu) (a / 2) hhalf] with n hn z hz
    have hd : ‖v.canonical z - (u n).canonical z‖ < a / 2 := by
      simpa only [dist_eq_norm] using hn z hz
    have hl : a / 2 ≤ ‖(u n).canonical z‖ := by
      have ht := norm_sub_norm_le (v.canonical z) ((u n).canonical z)
      have hm := hbound z hz
      linarith
    exact inv_anti₀ hhalf hl
  · intro z hz
    apply inv_anti₀ hhalf
    have := hbound z hz
    linarith

@[simp] theorem contourPoint_re (sign x : ℝ) : (contourPoint sign x).re = x := by
  simp [contourPoint]

@[simp] theorem contourPoint_im (sign x : ℝ) :
    (contourPoint sign x).im = sign * contourHeight x := by
  simp [contourPoint]

/-- Both components of the fixed contour stay at distance at least one from the real line. -/
theorem one_le_abs_im_contourPoint {sign : ℝ} (hs : |sign| = 1) (x : ℝ) :
    1 ≤ |(contourPoint sign x).im| := by
  rw [contourPoint_im, abs_mul, hs, one_mul, abs_of_nonneg]
  · exact le_max_left _ _
  · exact zero_le_one.trans (le_max_left _ _)

/-- On the unbounded part, both real rays satisfy the exact equation of Lemma 3.5. -/
theorem contourPoint_ray_sq {sign x : ℝ} (hs : |sign| = 1)
    (hx : Real.sqrt 3 ≤ |x|) :
    (contourPoint sign x).re ^ 2 = 3 * (contourPoint sign x).im ^ 2 := by
  have hs3 : 0 < Real.sqrt (3 : ℝ) := by positivity
  have hheight : contourHeight x = |x| / Real.sqrt 3 := by
    unfold contourHeight
    exact max_eq_right ((le_div_iff₀ hs3).mpr (by simpa using hx))
  have hsign : sign ^ 2 = 1 := by nlinarith [sq_abs sign]
  rw [contourPoint_re, contourPoint_im, hheight, mul_pow, hsign, one_mul, div_pow,
    Real.sq_sqrt (by norm_num), sq_abs]
  ring

/-- The bounded part is the horizontal segment at height `sign`. -/
theorem contourPoint_eq_horizontal {sign x : ℝ} (hx : |x| ≤ Real.sqrt 3) :
    contourPoint sign x = (x : ℂ) + (sign : ℂ) * Complex.I := by
  have hs3 : 0 < Real.sqrt (3 : ℝ) := by positivity
  have hheight : contourHeight x = 1 := by
    unfold contourHeight
    exact max_eq_left ((div_le_iff₀ hs3).mpr (by simpa using hx))
  simp only [contourPoint, hheight, mul_one]

/-- The two horizontal components of the fixed contour. -/
def horizontalContour : Set ℂ :=
  (fun q : ℝ => (q : ℂ) + Complex.I) '' Icc (-Real.sqrt 3) (Real.sqrt 3) ∪
  (fun q : ℝ => (q : ℂ) - Complex.I) '' Icc (-Real.sqrt 3) (Real.sqrt 3)

theorem isCompact_horizontalContour : IsCompact horizontalContour := by
  exact (isCompact_Icc.image (by fun_prop)).union (isCompact_Icc.image (by fun_prop))

theorem im_ne_zero_of_mem_horizontalContour {z : ℂ} (hz : z ∈ horizontalContour) :
    z.im ≠ 0 := by
  rcases hz with ⟨q, _, rfl⟩ | ⟨q, _, rfl⟩ <;> simp

theorem contourPoint_mem_horizontalContour {sign x : ℝ} (hs : |sign| = 1)
    (hx : |x| ≤ Real.sqrt 3) : contourPoint sign x ∈ horizontalContour := by
  have hx' : x ∈ Icc (-Real.sqrt 3) (Real.sqrt 3) := abs_le.mp hx
  rw [contourPoint_eq_horizontal hx]
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hs with h | h
  · subst sign
    exact Or.inl ⟨x, hx', by simp⟩
  · subst sign
    exact Or.inr ⟨x, hx', by simp [sub_eq_add_neg]⟩

theorem neg_one_le_re_sq_of_mem_horizontalContour {z : ℂ} (hz : z ∈ horizontalContour) :
    -1 ≤ (z ^ 2).re := by
  rcases hz with ⟨q, _, rfl⟩ | ⟨q, _, rfl⟩ <;>
    simp only [pow_two, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
      Complex.I_re, Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.I_im,
      add_zero, sub_zero, zero_add, zero_sub] <;> nlinarith [sq_nonneg q]

/-- The reciprocal estimate of Proposition 3.3 on both complete fixed contours. -/
theorem ExtendedInitial.Converges.eventually_inv_norm_canonical_le_exp_on_contour {b : ℝ}
    (hb : 0 < b) {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ sign : ℝ, |sign| = 1 → ∀ x : ℝ,
      ‖(u n).canonical (contourPoint sign x)‖⁻¹ ≤
        C * Real.exp ((v.gamma2 + ε) / 2 * ((contourPoint sign x) ^ 2).re) := by
  obtain ⟨R, hR, hray⟩ := h.eventually_inv_norm_canonical_le_exp_on_rays hb he
  obtain ⟨B, hB, hcompact, _⟩ := h.eventually_inv_norm_canonical_bounded_on_compact hb
    isCompact_horizontalContour (fun _ hz => im_ne_zero_of_mem_horizontalContour hz)
  let c := (v.gamma2 + ε) / 2
  let C := R + B * Real.exp c
  have hc : 0 < c := by dsimp only [c]; linarith [v.gamma2_nonneg]
  have hC : 0 < C := add_pos hR (mul_pos hB (Real.exp_pos _))
  refine ⟨C, hC, ?_⟩
  filter_upwards [hray, hcompact] with n hn hcpt sign hs x
  by_cases hx : Real.sqrt 3 ≤ |x|
  · apply (hn _ (contourPoint_ray_sq hs hx) (one_le_abs_im_contourPoint hs x)).trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact le_add_of_nonneg_right (mul_nonneg hB.le (Real.exp_pos _).le)
  · have hmem := contourPoint_mem_horizontalContour hs (le_of_not_ge hx)
    have hquad := neg_one_le_re_sq_of_mem_horizontalContour hmem
    have hexp : Real.exp (-c) ≤ Real.exp (c * ((contourPoint sign x) ^ 2).re) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    calc
      _ ≤ B := hcpt _ hmem
      _ = (B * Real.exp c) * Real.exp (-c) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ C * Real.exp (c * ((contourPoint sign x) ^ 2).re) :=
        mul_le_mul (le_add_of_nonneg_left hR.le) hexp (Real.exp_pos _).le hC.le

/-- Assiotis–Li, arXiv:2609.26386v1, Proposition 3.3 (3.2).
The same positive constant controls the approximating functions, their contour
reciprocals, and both limiting estimates. -/
theorem canonical_growth_bounds {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
      (∀ n ≥ N, ∀ z : ℂ,
        ‖(u n).canonical z‖ ≤ C * Real.exp ((v.gamma2 + ε) / 2 * ‖z‖ ^ 2)) ∧
      (∀ n ≥ N, ∀ sign : ℝ, |sign| = 1 → ∀ x : ℝ,
        ‖(u n).canonical (contourPoint sign x)‖⁻¹ ≤
          C * Real.exp ((v.gamma2 + ε) / 2 * ((contourPoint sign x) ^ 2).re)) ∧
      (∀ z : ℂ, ‖v.canonical z‖ ≤ C * Real.exp ((v.gamma2 + ε) / 2 * ‖z‖ ^ 2)) ∧
      (∀ sign : ℝ, |sign| = 1 → ∀ x : ℝ,
        ‖v.canonical (contourPoint sign x)‖⁻¹ ≤
          C * Real.exp ((v.gamma2 + ε) / 2 * ((contourPoint sign x) ^ 2).re)) := by
  obtain ⟨A, hA, hu, hv⟩ := h.norm_canonical_le_exp hb he
  obtain ⟨B, hB, hi⟩ := h.eventually_inv_norm_canonical_le_exp_on_contour hb he
  let C := A + B
  have hC : 0 < C := add_pos hA hB
  have hAC : A ≤ C := le_add_of_nonneg_right hB.le
  have hBC : B ≤ C := le_add_of_nonneg_left hA.le
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.and hi)
  refine ⟨C, hC, N, ?_, ?_, ?_, ?_⟩
  · intro n hn z
    exact ((hN n hn).1 z).trans (mul_le_mul_of_nonneg_right hAC (Real.exp_pos _).le)
  · intro n hn sign hs x
    exact ((hN n hn).2 sign hs x).trans (mul_le_mul_of_nonneg_right hBC (Real.exp_pos _).le)
  · intro z
    exact (hv z).trans (mul_le_mul_of_nonneg_right hAC (Real.exp_pos _).le)
  · intro sign hs x
    have hz : (contourPoint sign x).im ≠ 0 := by
      have hi := one_le_abs_im_contourPoint hs x
      intro hz
      simp only [hz, abs_zero] at hi
      linarith
    have ht := ((canonical_continuity hb h).tendstoLocallyUniformlyOn (s := univ)).tendsto_at
      (Set.mem_univ (contourPoint sign x))
    apply le_of_tendsto (ht.norm.inv₀ (norm_ne_zero_iff.mpr
      (v.canonical_ne_zero_of_im_ne_zero hz)))
    filter_upwards [hi] with n hn
    exact (hn sign hs x).trans (mul_le_mul_of_nonneg_right hBC (Real.exp_pos _).le)

end
end InfiniteDyson
