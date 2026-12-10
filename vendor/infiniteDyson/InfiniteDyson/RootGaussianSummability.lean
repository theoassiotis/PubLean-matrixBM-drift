module

public import InfiniteDyson.InterpolationBounds
public import Mathlib.Topology.Order.LiminfLimsup

/-! Gaussian summability of the root configurations, Assiotis–Li,
arXiv:2609.26386v1, Remark 4.8 and (4.14). The bounds use the finite inner
degree and the total reciprocal-square parameter `delta`; they do not assume
convergence of the defect `gamma2` or an additional local-mass bound. -/

@[expose] public section

noncomputable section
open Set Filter MeasureTheory Finset
open scoped ENNReal NNReal Topology BigOperators Classical

namespace InfiniteDyson

/-- The nonnegative Gaussian mass, counting all multiplicities. -/
def rootGaussianMass (μ : Measure ℝ) (c : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (-c * x ^ 2)) ∂μ

theorem rootGaussianMass_mono {μ ν : Measure ℝ} (hμ : μ ≤ ν) (c : ℝ) :
    rootGaussianMass μ c ≤ rootGaussianMass ν c := lintegral_mono' hμ (fun _ => le_rfl)

/-- The elementary comparison behind Remark 4.8. -/
theorem gaussian_le_reciprocalSquare {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : x ≠ 0) :
    Real.exp (-c * x ^ 2) ≤ c⁻¹ * (x ^ 2)⁻¹ := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hh : (c * x ^ 2) * Real.exp (-(c * x ^ 2)) ≤ 1 :=
    (Real.mul_exp_neg_le_exp_neg_one _).trans (Real.exp_le_one_iff.mpr (by norm_num))
  rw [← mul_inv, ← one_div (c * x ^ 2)]
  apply (le_div_iff₀ (mul_pos hc hx2)).mpr
  simpa only [one_div, mul_inv_rev, mul_comm, neg_mul] using hh

theorem ReciprocalTail.rootGaussianMass_countingMeasure_le {b : ℝ}
    (a : ReciprocalTail b) {sign : ℝ} (hs : |sign| = 1) {c : ℝ} (hc : 0 < c) :
    rootGaussianMass (a.countingMeasure sign) c ≤
      ENNReal.ofReal (c⁻¹ * ∑' j, a.value j ^ 2) := by
  have hsign : sign ^ 2 = 1 := by nlinarith [sq_abs sign]
  have hsign0 : sign ≠ 0 := by intro hz; simp [hz] at hs
  unfold rootGaussianMass ReciprocalTail.countingMeasure
  rw [lintegral_sum_measure]
  calc
    _ ≤ ∑' j, ENNReal.ofReal c⁻¹ * ENNReal.ofReal (a.value j ^ 2) := by
      apply ENNReal.tsum_le_tsum
      intro j
      by_cases hp : 0 < a.value j
      · simp only [ite_eq_left hp, lintegral_dirac]
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        convert gaussian_le_reciprocalSquare hc
          (mul_ne_zero hsign0 (inv_ne_zero (ne_of_gt hp))) using 1
        simp [mul_pow, hsign, inv_pow]
      · simp [hp]
    _ = _ := by
      rw [ENNReal.tsum_mul_left,
        ← ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg (a.value j)) a.squareSummable,
        ENNReal.ofReal_mul (by positivity)]

theorem ExtendedInitial.rootGaussianMass_le {b : ℝ} (v : ExtendedInitial b)
    {c : ℝ} (hc : 0 < c) :
    rootGaussianMass v.rootMeasure c ≤
      ENNReal.ofReal ((v.posInner.degree + v.negInner.degree : ℕ) + c⁻¹ * v.tailSquares) := by
  have hinner (a : InnerRoots b) (sign : ℝ) :
      rootGaussianMass (∑ j ∈ a.indices, Measure.dirac (sign * a.value j)) c ≤ a.indices.card := by
    unfold rootGaussianMass
    rw [lintegral_finsetSum_measure]
    calc
      _ ≤ ∑ _j ∈ a.indices, (1 : ℝ≥0∞) := by
        apply Finset.sum_le_sum
        intro j _
        rw [lintegral_dirac]
        exact (ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _)))).trans_eq
          (by simp)
      _ = _ := by simp
  have hp := hinner v.posInner 1
  have hn := hinner v.negInner (-1)
  have hP := v.posTail.rootGaussianMass_countingMeasure_le (sign := 1) (by norm_num) hc
  have hN := v.negTail.rootGaussianMass_countingMeasure_le (sign := -1) (by norm_num) hc
  rw [rootMeasure_eq_inner_add_tail]
  unfold rootGaussianMass innerRootMeasure
  rw [lintegral_add_measure, lintegral_add_measure, lintegral_add_measure,
    lintegral_add_measure, lintegral_smul_measure]
  simp only [lintegral_dirac, zero_pow (by norm_num : 2 ≠ 0), mul_zero,
    Real.exp_zero, ENNReal.ofReal_one, smul_eq_mul, mul_one]
  change _ + rootGaussianMass _ c + rootGaussianMass _ c ≤ _
  have hb := add_le_add (add_le_add
    (add_le_add (le_refl (v.posInner.zeroCount + v.negInner.zeroCount : ℝ≥0∞))
      (by simpa only [one_mul] using hp))
    (by simpa only [neg_one_mul] using hn)) hP
  have he : (v.posInner.zeroCount + v.negInner.zeroCount : ℝ≥0∞) + v.posInner.indices.card +
      v.negInner.indices.card + ENNReal.ofReal (c⁻¹ * ∑' j, v.posTail.value j ^ 2) +
      ENNReal.ofReal (c⁻¹ * ∑' j, v.negTail.value j ^ 2) =
      ENNReal.ofReal ((v.posInner.degree + v.negInner.degree : ℕ) + c⁻¹ * v.tailSquares) := by
    have htail : 0 ≤ c⁻¹ * v.tailSquares := mul_nonneg (inv_nonneg.mpr hc.le)
      (add_nonneg (tsum_nonneg (fun j => sq_nonneg (v.posTail.value j)))
        (tsum_nonneg (fun j => sq_nonneg (v.negTail.value j))))
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _) htail, ENNReal.ofReal_natCast]
    have hp0 : 0 ≤ c⁻¹ * ∑' j, v.posTail.value j ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hc.le) (tsum_nonneg (fun j => sq_nonneg (v.posTail.value j)))
    have hn0 : 0 ≤ c⁻¹ * ∑' j, v.negTail.value j ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hc.le) (tsum_nonneg (fun j => sq_nonneg (v.negTail.value j)))
    rw [ExtendedInitial.tailSquares, mul_add, ENNReal.ofReal_add hp0 hn0]
    simp only [InnerRoots.degree, Nat.cast_add]
    ring
  simpa only [Nat.cast_add, rootGaussianMass] using (add_le_add hb hN).trans_eq he

theorem ExtendedInitial.rootGaussianMass_le_delta {b : ℝ} (v : ExtendedInitial b)
    {c : ℝ} (hc : 0 < c) :
    rootGaussianMass v.rootMeasure c ≤
      ENNReal.ofReal ((v.posInner.degree + v.negInner.degree : ℕ) + c⁻¹ * v.delta) := by
  apply (v.rootGaussianMass_le hc).trans
  apply ENNReal.ofReal_le_ofReal
  have hh : c⁻¹ * v.tailSquares ≤ c⁻¹ * v.delta :=
    mul_le_mul_of_nonneg_left v.squareBound (inv_nonneg.mpr hc.le)
  linarith

theorem integrable_gaussian_of_rootGaussianMass_lt_top {μ : Measure ℝ} {c : ℝ}
    (h : rootGaussianMass μ c < ⊤) : Integrable (fun x : ℝ => Real.exp (-c * x ^ 2)) μ := by
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal ?_).mpr h⟩
  exact Eventually.of_forall (fun x => (Real.exp_pos _).le)

theorem integral_gaussian_le_of_rootGaussianMass_le {μ : Measure ℝ} {c C : ℝ}
    (hC : 0 ≤ C) (h : rootGaussianMass μ c ≤ ENNReal.ofReal C) :
    (∫ x : ℝ, Real.exp (-c * x ^ 2) ∂μ) ≤ C := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (fun x : ℝ => (Real.exp_pos (-c * x ^ 2)).le)) (by fun_prop)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hC)

/-- Uniform Gaussian summability over a convergent family and its limit.
The measure minorants include every spatial restriction, so one constant
also applies to all spatial truncations. -/
theorem ExtendedInitial.Converges.uniform_rootGaussianMass_le {b : ℝ}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} (h : ExtendedInitial.Converges u v)
    {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ μ : Measure ℝ,
      (μ ≤ v.rootMeasure ∨ ∃ N, μ ≤ (u N).rootMeasure) →
        rootGaussianMass μ c ≤ ENNReal.ofReal C := by
  obtain ⟨_G, _hG, D, hD⟩ := bounded_head_parameters_of_converges h
  obtain ⟨M, hM⟩ := h.2.2.2.2.2.2.bddAbove_range
  let D' := D + (v.posInner.degree + v.negInner.degree)
  let M' := max (max M v.delta) 0
  let C : ℝ := (D' : ℝ) + c⁻¹ * M' + 1
  have hM' : 0 ≤ M' := le_max_right _ _
  have hC : 0 < C := by dsimp [C]; positivity
  have hbound (w : ExtendedInitial b)
      (hd : w.posInner.degree + w.negInner.degree ≤ D') (hm : w.delta ≤ M') :
      rootGaussianMass w.rootMeasure c ≤ ENNReal.ofReal C := by
    apply (w.rootGaussianMass_le_delta hc).trans
    apply ENNReal.ofReal_le_ofReal
    have hdn : ((w.posInner.degree + w.negInner.degree : ℕ) : ℝ) ≤ D' := by exact_mod_cast hd
    have hmul := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hc.le)
    dsimp [C]
    linarith
  refine ⟨C, hC, fun μ hμ => ?_⟩
  rcases hμ with hμ | ⟨N, hμ⟩
  · exact (rootGaussianMass_mono hμ c).trans (hbound v
      (Nat.le_add_left _ _) ((le_max_right M v.delta).trans (le_max_left _ _)))
  · exact (rootGaussianMass_mono hμ c).trans (hbound (u N)
      ((hD N).2.trans (Nat.le_add_right _ _))
      ((hM ⟨N, rfl⟩).trans ((le_max_left M v.delta).trans (le_max_left _ _))))

/-- Bochner-integral version of (4.14), including all dominated spatial restrictions. -/
theorem ExtendedInitial.Converges.uniform_integral_gaussian_le {b : ℝ}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} (h : ExtendedInitial.Converges u v)
    {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ μ : Measure ℝ,
      (μ ≤ v.rootMeasure ∨ ∃ N, μ ≤ (u N).rootMeasure) →
        Integrable (fun x : ℝ => Real.exp (-c * x ^ 2)) μ ∧
          (∫ x : ℝ, Real.exp (-c * x ^ 2) ∂μ) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := h.uniform_rootGaussianMass_le hc
  refine ⟨C, hC, fun μ hμ => ⟨?_, ?_⟩⟩
  · exact integrable_gaussian_of_rootGaussianMass_lt_top
      ((hbound μ hμ).trans_lt ENNReal.ofReal_lt_top)
  · exact integral_gaussian_le_of_rootGaussianMass_le hC.le (hbound μ hμ)

/-- The exact natural/shifted embedding bridge. The limiting tuple needs
only to encode the limiting root measure; no vanishing defect is assumed. -/
theorem ExtendedInitial.Converges.uniform_configuration_gaussian_summability {b : ℝ}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} (h : ExtendedInitial.Converges u v)
    {ξN : ℕ → Configuration} {ξ : Configuration} {r : ℕ → ℝ}
    (hemb : ∀ N, (u N).IsEmbedding (ξN N).mass (r N))
    (hroot : v.rootMeasure = ξ.mass) {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ μ : Measure ℝ,
      (μ ≤ ξ.mass ∨ ∃ N, μ ≤ (ξN N).mass) →
        Integrable (fun x : ℝ => Real.exp (-c * x ^ 2)) μ ∧
          (∫ x : ℝ, Real.exp (-c * x ^ 2) ∂μ) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := h.uniform_integral_gaussian_le hc
  refine ⟨C, hC, fun μ hμ => hbound μ ?_⟩
  rcases hμ with hμ | ⟨N, hμ⟩
  · exact Or.inl (hμ.trans_eq hroot.symm)
  · exact Or.inr ⟨N, hμ.trans_eq (hemb N).1.symm⟩

/-- One constant controls the approximants, limit, and every spatial truncation
of each. The truncation sets may be arbitrary, in particular `|x| < L`. -/
theorem ExtendedInitial.Converges.uniform_configuration_gaussian_truncations {b : ℝ}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} (h : ExtendedInitial.Converges u v)
    {ξN : ℕ → Configuration} {ξ : Configuration} {r : ℕ → ℝ}
    (hemb : ∀ N, (u N).IsEmbedding (ξN N).mass (r N))
    (hroot : v.rootMeasure = ξ.mass) {c : ℝ} (hc : 0 < c) :
    ∃ C > 0,
      (Integrable (fun x : ℝ => Real.exp (-c * x ^ 2)) ξ.mass ∧
        (∫ x : ℝ, Real.exp (-c * x ^ 2) ∂ξ.mass) ≤ C) ∧
      (∀ N, Integrable (fun x : ℝ => Real.exp (-c * x ^ 2)) (ξN N).mass ∧
        (∫ x : ℝ, Real.exp (-c * x ^ 2) ∂(ξN N).mass) ≤ C) ∧
      (∀ A : Set ℝ, Integrable (fun x : ℝ => Real.exp (-c * x ^ 2)) (ξ.mass.restrict A) ∧
        (∫ x : ℝ, Real.exp (-c * x ^ 2) ∂ξ.mass.restrict A) ≤ C) ∧
      (∀ N (A : Set ℝ), Integrable (fun x : ℝ => Real.exp (-c * x ^ 2))
          ((ξN N).mass.restrict A) ∧
        (∫ x : ℝ, Real.exp (-c * x ^ 2) ∂(ξN N).mass.restrict A) ≤ C) := by
  obtain ⟨C, hC, hbound⟩ := h.uniform_configuration_gaussian_summability hemb hroot hc
  refine ⟨C, hC, hbound ξ.mass (Or.inl le_rfl),
    fun N => hbound (ξN N).mass (Or.inr ⟨N, le_rfl⟩),
    fun A => hbound (ξ.mass.restrict A) (Or.inl Measure.restrict_le_self),
    fun N A => hbound ((ξN N).mass.restrict A) (Or.inr ⟨N, Measure.restrict_le_self⟩)⟩

/-- The same constant applies to the project's exact parameter-level spatial
truncations, through their checked identification with root-measure restrictions. -/
theorem ExtendedInitial.Converges.uniform_integral_gaussian_spatialTruncate {b : ℝ}
    (hb : 0 < b) {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) {c : ℝ} (hc : 0 < c) :
    ∃ C > 0,
      (∀ L : ℝ, b < L →
        Integrable (fun x : ℝ => Real.exp (-c * x ^ 2)) (v.spatialTruncate L).rootMeasure ∧
        (∫ x : ℝ, Real.exp (-c * x ^ 2) ∂(v.spatialTruncate L).rootMeasure) ≤ C) ∧
      (∀ N (L : ℝ), b < L →
        Integrable (fun x : ℝ => Real.exp (-c * x ^ 2)) ((u N).spatialTruncate L).rootMeasure ∧
        (∫ x : ℝ, Real.exp (-c * x ^ 2) ∂((u N).spatialTruncate L).rootMeasure) ≤ C) := by
  obtain ⟨C, hC, hbound⟩ := h.uniform_integral_gaussian_le hc
  have hminor (w : ExtendedInitial b) (L : ℝ) (hL : b < L) :
      (w.spatialTruncate L).rootMeasure ≤ w.rootMeasure := by
    rw [w.rootMeasure_spatialTruncate hb hL]
    exact Measure.restrict_le_self
  exact ⟨C, hC, fun L hL => hbound _ (Or.inl (hminor v L hL)),
    fun N L hL => hbound _ (Or.inr ⟨N, hminor (u N) L hL⟩)⟩

/-- Exact coupling with a finite root enumeration, preserving multiplicities
and admitting the empty enumeration. -/
theorem integral_gaussian_eq_finite_sum {ι : Type*} (I : Finset ι) (x : ι → ℝ)
    {μ : Measure ℝ} (hμ : μ = ∑ i ∈ I, Measure.dirac (x i)) (c : ℝ) :
    (∫ y : ℝ, Real.exp (-c * y ^ 2) ∂μ) = ∑ i ∈ I, Real.exp (-c * x i ^ 2) := by
  rw [hμ, integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  simp only [integral_dirac]

/-- The source sum in (4.14) for any finite labeled configurations encoded
by the convergent tuples. No simplicity or ordering assumption is needed. -/
theorem ExtendedInitial.Converges.uniform_finite_sum_gaussian_le {b : ℝ}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} (h : ExtendedInitial.Converges u v)
    {ι : Type*} (I : ℕ → Finset ι) (x : ℕ → ι → ℝ)
    (hroot : ∀ N, (u N).rootMeasure = ∑ i ∈ I N, Measure.dirac (x N i))
    {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ N, (∑ i ∈ I N, Real.exp (-c * x N i ^ 2)) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := h.uniform_integral_gaussian_le hc
  refine ⟨C, hC, fun N => ?_⟩
  rw [← integral_gaussian_eq_finite_sum (I N) (x N) (hroot N) c]
  exact (hbound (u N).rootMeasure (Or.inr ⟨N, le_rfl⟩)).2

end InfiniteDyson
