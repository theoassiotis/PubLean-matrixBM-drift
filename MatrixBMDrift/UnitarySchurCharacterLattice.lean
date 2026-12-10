module

public import MatrixBMDrift.BesqDeterminantPositivity
public import MatrixBMDrift.UnitarySchurOrthogonalityAlternants
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The integral alternant lattice

Finite nonnegative exponent rows suffice for every polynomial character.
An integral coefficient family which changes by the permutation sign has no
repeated exponent rows, and groups exactly into increasing monomial alternants.
The squared coefficient norm is a factorial times the sum of squares on those
increasing rows. No Weyl integration premise enters these finite identities.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
open MeasureTheory
attribute [local instance] Classical.propDecidable

namespace MatrixBMDrift.CompactHaarSchur

abbrev BoundedExponentRow (n M : ℕ) := Fin n → Fin M
abbrev BoundedIncreasingExponents (n M : ℕ) := BesqFiniteCauchyBinet.Increasing n M

/-- The exact signed action on integral coefficients of an alternating polynomial. -/
def HasAlternatingCoefficients {n M : ℕ} (c : BoundedExponentRow n M → ℤ) : Prop :=
  ∀ (f : BoundedExponentRow n M) (σ : Equiv.Perm (Fin n)),
    c (f ∘ σ) = (Equiv.Perm.sign σ : ℤ) * c f

/-- Repeated exponent rows have zero coefficient over the integers. -/
theorem HasAlternatingCoefficients.eq_zero_of_not_injective {n M : ℕ}
    {c : BoundedExponentRow n M → ℤ} (hc : HasAlternatingCoefficients c)
    (f : BoundedExponentRow n M) (hf : ¬ Function.Injective f) : c f = 0 := by
  classical
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hf
  have heq : f ∘ Equiv.swap i j = f := by
    funext k
    by_cases hki : k = i
    · subst k; simp [hij]
    · by_cases hkj : k = j
      · subst k; simp [hij]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have h := hc f (Equiv.swap i j)
  rw [heq, Equiv.Perm.sign_swap hne] at h
  norm_num at h
  omega

/-- A monomial evaluated on an arbitrary complex row. -/
def boundedWeightMonomial {n M : ℕ} (f : BoundedExponentRow n M)
    (z : Fin n → ℂ) : ℂ := ∏ i : Fin n, z i ^ (f i).val

/-- A finite integral torus weight polynomial, evaluated on complex rows. -/
def boundedWeightPolynomial {n M : ℕ} (c : BoundedExponentRow n M → ℤ)
    (z : Fin n → ℂ) : ℂ :=
  ∑ f : BoundedExponentRow n M, (c f : ℂ) * boundedWeightMonomial f z

/-- Grouping alternating coefficients is exactly the ordinary monomial determinant. -/
theorem boundedWeightPolynomial_eq_sum_alternants {n M : ℕ}
    {c : BoundedExponentRow n M → ℤ} (hc : HasAlternatingCoefficients c)
    (z : Fin n → ℂ) :
    boundedWeightPolynomial c z =
      ∑ ell : BoundedIncreasingExponents n M, (c ell.val : ℂ) *
        (Matrix.of fun i j : Fin n => z i ^ (ell.val j).val).det := by
  classical
  let F : BoundedExponentRow n M → ℂ := fun f => (c f : ℂ) * boundedWeightMonomial f z
  have hfilter : (∑ f : BesqFiniteCauchyBinet.InjectiveTuple n M, F f.val) = ∑ f, F f := by
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · intro f hf
      have hn : ¬ Function.Injective f := fun h => hf ⟨⟨f, h⟩, rfl⟩
      simp [F, hc.eq_zero_of_not_injective f hn]
    · intro f; rfl
  have hgroup : (∑ f : BesqFiniteCauchyBinet.InjectiveTuple n M, F f.val) =
      ∑ ell : BoundedIncreasingExponents n M, ∑ σ : Equiv.Perm (Fin n),
        F (ell.val ∘ σ) := by
    simpa only [Fintype.sum_prod_type, BesqFiniteCauchyBinet.permuteIncreasing] using
      (Fintype.sum_bijective BesqFiniteCauchyBinet.permuteIncreasing
        (BesqFiniteCauchyBinet.permuteIncreasing_bijective n M)
        (fun p => F (BesqFiniteCauchyBinet.permuteIncreasing p).val)
        (fun f => F f.val) (fun _ => rfl)).symm
  change (∑ f, F f) = _
  rw [← hfilter, hgroup]
  apply Finset.sum_congr rfl
  intro ell _
  rw [← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [F, hc _ σ, Int.cast_mul, Function.comp_apply, boundedWeightMonomial,
    Matrix.of_apply, Matrix.transpose_apply]
  ring

/-- The sign drops out of the integral squared coefficient. -/
theorem HasAlternatingCoefficients.sq_comp {n M : ℕ}
    {c : BoundedExponentRow n M → ℤ} (hc : HasAlternatingCoefficients c)
    (f : BoundedExponentRow n M) (σ : Equiv.Perm (Fin n)) :
    c (f ∘ σ) ^ 2 = c f ^ 2 := by
  rw [hc, mul_pow]
  have hs : (Equiv.Perm.sign σ : ℤ) ^ 2 = 1 := by
    change ↑(Equiv.Perm.sign σ ^ 2) = (1 : ℤ)
    rw [Int.units_sq]
    rfl
  rw [hs, one_mul]

/-- Exact factorial normalization of the integral alternating coefficient lattice. -/
theorem sum_sq_alternatingCoefficients {n M : ℕ}
    {c : BoundedExponentRow n M → ℤ} (hc : HasAlternatingCoefficients c) :
    (∑ f : BoundedExponentRow n M, c f ^ 2) =
      (n.factorial : ℤ) * ∑ ell : BoundedIncreasingExponents n M, c ell.val ^ 2 := by
  classical
  let F : BoundedExponentRow n M → ℤ := fun f => c f ^ 2
  have hfilter : (∑ f : BesqFiniteCauchyBinet.InjectiveTuple n M, F f.val) = ∑ f, F f := by
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · intro f hf
      have hn : ¬ Function.Injective f := fun h => hf ⟨⟨f, h⟩, rfl⟩
      simp [F, hc.eq_zero_of_not_injective f hn]
    · intro f; rfl
  have hgroup : (∑ f : BesqFiniteCauchyBinet.InjectiveTuple n M, F f.val) =
      ∑ ell : BoundedIncreasingExponents n M, ∑ σ : Equiv.Perm (Fin n),
        F (ell.val ∘ σ) := by
    simpa only [Fintype.sum_prod_type, BesqFiniteCauchyBinet.permuteIncreasing] using
      (Fintype.sum_bijective BesqFiniteCauchyBinet.permuteIncreasing
        (BesqFiniteCauchyBinet.permuteIncreasing_bijective n M)
        (fun p => F (BesqFiniteCauchyBinet.permuteIncreasing p).val)
        (fun f => F f.val) (fun _ => rfl)).symm
  change (∑ f, F f) = _
  rw [← hfilter, hgroup]
  simp only [F, hc.sq_comp, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]

/-- A vector in an integral orthonormal lattice with squared norm one is a signed basis vector. -/
theorem exists_unique_signed_coefficient_of_sum_sq_eq_one {ι : Type*} [Fintype ι]
    (a : ι → ℤ) (ha : ∑ i, a i ^ 2 = 1) :
    ∃ i, (a i = 1 ∨ a i = -1) ∧ ∀ j, j ≠ i → a j = 0 := by
  classical
  have hex : ∃ i, a i ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at ha
  obtain ⟨i, hi⟩ := hex
  have hi_le : a i ^ 2 ≤ 1 := by
    rw [← ha]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
  have hisign : a i = 1 ∨ a i = -1 := by
    have hb : -1 ≤ a i ∧ a i ≤ 1 := by constructor <;> nlinarith
    omega
  have hi_sq : a i ^ 2 = 1 := by rcases hisign with h | h <;> simp [h]
  have hzero : ∑ j ∈ Finset.univ.erase i, a j ^ 2 = 0 := by
    have hsum := Finset.sum_erase_add (Finset.univ : Finset ι) (fun j => a j ^ 2)
      (Finset.mem_univ i)
    rw [ha, hi_sq] at hsum
    omega
  refine ⟨i, hisign, ?_⟩
  intro j hji
  have hj : a j ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (a j))).mp hzero j
      (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
  nlinarith

/-- Norm one selects one increasing alternant, with only its sign left undetermined. -/
theorem boundedWeightPolynomial_eq_signed_alternant {n M : ℕ}
    {c : BoundedExponentRow n M → ℤ} (hc : HasAlternatingCoefficients c)
    (hnorm : ∑ ell : BoundedIncreasingExponents n M, c ell.val ^ 2 = 1) :
    ∃ ell : BoundedIncreasingExponents n M,
      (c ell.val = 1 ∨ c ell.val = -1) ∧
      ∀ z : Fin n → ℂ, boundedWeightPolynomial c z =
        (c ell.val : ℂ) * (Matrix.of fun i j : Fin n => z i ^ (ell.val j).val).det := by
  classical
  obtain ⟨ell, hell, hzero⟩ :=
    exists_unique_signed_coefficient_of_sum_sq_eq_one (fun ell : BoundedIncreasingExponents n M => c ell.val) hnorm
  refine ⟨ell, hell, ?_⟩
  intro z
  rw [boundedWeightPolynomial_eq_sum_alternants hc z]
  apply Finset.sum_eq_single ell
  · intro b _ hbe
    simp [hzero b hbe]
  · simp

/-- Finite Parseval for integral coefficients, with the exact monomial orthogonality
and integrability requirements exposed. -/
theorem integral_integer_linearCombination_mul_star
    {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : MeasureTheory.Measure X) (u : ι → X → ℂ) (a : ι → ℤ)
    (hint : ∀ i j, MeasureTheory.Integrable (fun x => u i x * star (u j x)) μ)
    (horth : ∀ i j, (∫ x, u i x * star (u j x) ∂μ) = if i = j then 1 else 0) :
    (∫ x, (∑ i, (a i : ℂ) * u i x) * star (∑ i, (a i : ℂ) * u i x) ∂μ) =
      ∑ i, (a i : ℂ) ^ 2 := by
  classical
  have hexpand (x : X) :
      (∑ i, (a i : ℂ) * u i x) * star (∑ i, (a i : ℂ) * u i x) =
        ∑ i, ∑ j, ((a i : ℂ) * (a j : ℂ)) * (u i x * star (u j x)) := by
    simp only [star_sum, star_mul, star_intCast, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hexpand]
  rw [MeasureTheory.integral_finsetSum _ (fun i _ =>
    MeasureTheory.integrable_finsetSum _ (fun j _ => (hint i j).const_mul _))]
  simp_rw [MeasureTheory.integral_finsetSum _ (fun j _ => (hint _ j).const_mul _),
    MeasureTheory.integral_const_mul, horth]
  simp [pow_two]

/-- The alternating polynomial has coefficient norm squared exactly `n!` times
its integral lattice norm, whenever the weight monomials are orthonormal. -/
theorem integral_boundedWeightPolynomial_mul_star {X : Type*} [MeasurableSpace X]
    {n M : ℕ} (μ : MeasureTheory.Measure X) (z : X → Fin n → ℂ)
    {c : BoundedExponentRow n M → ℤ} (hc : HasAlternatingCoefficients c)
    (hint : ∀ f g : BoundedExponentRow n M, MeasureTheory.Integrable
      (fun x => boundedWeightMonomial f (z x) * star (boundedWeightMonomial g (z x))) μ)
    (horth : ∀ f g : BoundedExponentRow n M,
      (∫ x, boundedWeightMonomial f (z x) * star (boundedWeightMonomial g (z x)) ∂μ) =
        if f = g then 1 else 0) :
    (∫ x, boundedWeightPolynomial c (z x) * star (boundedWeightPolynomial c (z x)) ∂μ) =
      (n.factorial : ℂ) *
        ∑ ell : BoundedIncreasingExponents n M, (c ell.val : ℂ) ^ 2 := by
  simp only [boundedWeightPolynomial]
  rw [integral_integer_linearCombination_mul_star μ
    (fun f x => boundedWeightMonomial f (z x)) c hint (fun f g => by by_cases h : f = g <;> simpa [h] using horth f g)]
  exact_mod_cast sum_sq_alternatingCoefficients hc

end MatrixBMDrift.CompactHaarSchur
