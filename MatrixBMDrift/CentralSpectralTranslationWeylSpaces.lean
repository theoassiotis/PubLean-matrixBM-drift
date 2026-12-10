module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.List.Sort
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Tactic
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.IntermediateValue


























/-! Source section: `OV/Definitions.lean`. -/

/-!
# Parameters and convergence in Proposition 2.5

Source: Assiotis, arXiv:2202.03362v3, Definitions 2.1–2.4 and (1), (4), (5).
All sequence indices here start at zero. `N = 0` is allowed; convergence is at `atTop`.
-/

@[expose] public section WeylSourcePart1

open Filter Finset
open scoped Topology

namespace OV

/-- The Weyl chamber (3), with zero-based indices. -/
structure Tuple (N : ℕ) where
  x : Fin N → ℝ
  ordered : Antitone x

namespace Tuple

/-- Positive reciprocal-root coordinates, padded by zero, Definition 2.3. -/
def pos {N : ℕ} (x : Tuple N) (i : ℕ) : ℝ :=
  if h : i < N then max (x.x ⟨i, h⟩) 0 else 0

/-- Negative reciprocal-root magnitudes, ordered from the other end and padded by zero. -/
def neg {N : ℕ} (x : Tuple N) (i : ℕ) : ℝ :=
  if h : i < N then max (-x.x ⟨N - 1 - i, by omega⟩) 0 else 0

def sum {N : ℕ} (x : Tuple N) : ℝ := ∑ i, x.x i

def sumSq {N : ℕ} (x : Tuple N) : ℝ := ∑ i, (x.x i) ^ 2

/-- The polynomial in (5); tuple entries are reciprocal roots, not roots. -/
noncomputable def polynomial {N : ℕ} (x : Tuple N) (z : ℂ) : ℂ :=
  ∏ i, (1 - z * (x.x i : ℂ))

@[simp] theorem pos_of_ge {N : ℕ} (x : Tuple N) {i : ℕ} (hi : N ≤ i) :
    x.pos i = 0 := by simp [pos, Nat.not_lt.mpr hi]

@[simp] theorem neg_of_ge {N : ℕ} (x : Tuple N) {i : ℕ} (hi : N ≤ i) :
    x.neg i = 0 := by simp [neg, Nat.not_lt.mpr hi]

theorem pos_nonneg {N : ℕ} (x : Tuple N) (i : ℕ) : 0 ≤ x.pos i := by
  unfold pos
  split <;> positivity

theorem neg_nonneg {N : ℕ} (x : Tuple N) (i : ℕ) : 0 ≤ x.neg i := by
  unfold neg
  split <;> positivity

theorem sumSq_nonneg {N : ℕ} (x : Tuple N) : 0 ≤ x.sumSq :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

@[simp] theorem polynomial_zero {N : ℕ} (x : Tuple N) : x.polynomial 0 = 1 := by
  simp [polynomial]

theorem polynomial_entire {N : ℕ} (x : Tuple N) :
    Differentiable ℂ x.polynomial := by
  unfold polynomial
  fun_prop

end Tuple


end OV

end WeylSourcePart1

/-! Source section: `OV/Interlacing.lean`. -/

/-!
# Interlacing arrays and the scaling in Theorem 4.3

Assiotis 2202.03362v3, §4.1, and Assiotis–Najnudel 1905.08684v2,
Definitions 1.1, 1.6, 2.1, 2.2. The raw rows interlace. Normalising each
row by its own size does not assert interlacing of the normalised rows.
-/

@[expose] public section WeylSourcePart2

open Finset

namespace OV

/-- `y₁ ≥ x₁ ≥ y₂ ≥ ⋯ ≥ x_N ≥ y_{N+1}`, with zero-based indices. -/
def Interlaces {N : ℕ} (x : Tuple N) (y : Tuple (N + 1)) : Prop :=
  ∀ i : Fin N, y.x i.castSucc ≥ x.x i ∧ x.x i ≥ y.x i.succ


end OV

end WeylSourcePart2

/-! Source section: `OV/StateSpaces.lean`. -/

/-!
# State spaces for the orbital-beta boundary problem

First prerequisite for Assiotis–Najnudel Definitions 1.1 and 1.6: the existing
Weyl chambers and interlacing arrays carry their coordinate topologies and Borel
sigma-algebras. The chambers and the array space are Polish, hence standard Borel.
The parameter topology is that of Omega-prime / Omega-hat, using delta, not gamma2.
No Dixon–Anderson kernel or boundary classification is postulated here.
-/

@[expose] public section WeylSourcePart3

open Set MeasureTheory Topology

namespace OV
namespace Tuple

@[ext] theorem ext {N : ℕ} {a b : Tuple N} (h : a.x = b.x) : a = b := by
  cases a
  cases b
  cases h
  rfl

instance (N : ℕ) : TopologicalSpace (Tuple N) := TopologicalSpace.induced Tuple.x inferInstance
instance (N : ℕ) : MeasurableSpace (Tuple N) := borel (Tuple N)
instance (N : ℕ) : BorelSpace (Tuple N) := ⟨rfl⟩

theorem range_x (N : ℕ) : range (Tuple.x : Tuple N → Fin N → ℝ) = {f | Antitone f} := by
  ext f
  constructor
  · rintro ⟨a, rfl⟩
    exact a.ordered
  · intro h
    exact ⟨⟨f, h⟩, rfl⟩

theorem isClosedEmbedding_x (N : ℕ) : IsClosedEmbedding (Tuple.x : Tuple N → Fin N → ℝ) where
  eq_induced := rfl
  injective := fun _ _ h => Tuple.ext h
  isClosed_range := by rw [range_x]; exact isClosed_antitone

instance (N : ℕ) : PolishSpace (Tuple N) := (isClosedEmbedding_x N).polishSpace

/-- Closed Weyl chambers are standard Borel, including chambers with repeated entries. -/
theorem standardBorelSpace (N : ℕ) : StandardBorelSpace (Tuple N) := inferInstance

theorem continuous_x {N : ℕ} : Continuous (Tuple.x : Tuple N → Fin N → ℝ) :=
  (isClosedEmbedding_x N).continuous

theorem measurable_x {N : ℕ} : Measurable (Tuple.x : Tuple N → Fin N → ℝ) := continuous_x.measurable

theorem continuous_entry {N : ℕ} (i : Fin N) : Continuous (fun a : Tuple N => a.x i) :=
  (continuous_apply i).comp continuous_x

theorem measurable_entry {N : ℕ} (i : Fin N) : Measurable (fun a : Tuple N => a.x i) :=
  (continuous_entry i).measurable


end Tuple
end OV

end WeylSourcePart3

/-! Source section: `OV/HermitianSpaces.lean`. -/

/-! # Finite and infinite Hermitian matrix state spaces -/

@[expose] public section WeylSourcePart4

open MeasureTheory Set Matrix

namespace OV.MatrixModel

abbrev Hermitian (N : ℕ) := {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian}
abbrev InfiniteHermitian := {A : Matrix ℕ ℕ ℂ // A.IsHermitian}

instance matrix_polish {m n : Type*} [Countable m] [Countable n] :
    PolishSpace (Matrix m n ℂ) := inferInstanceAs (PolishSpace (m → n → ℂ))

instance (N : ℕ) : PolishSpace (Hermitian N) :=
  (show IsClosed {A : Matrix (Fin N) (Fin N) ℂ | A.IsHermitian} from
    isClosed_eq continuous_id.matrix_conjTranspose continuous_id).polishSpace
instance : PolishSpace InfiniteHermitian :=
  (show IsClosed {A : Matrix ℕ ℕ ℂ | A.IsHermitian} from
    isClosed_eq continuous_id.matrix_conjTranspose continuous_id).polishSpace

theorem hermitian_standardBorelSpace (N : ℕ) : StandardBorelSpace (Hermitian N) := inferInstance
theorem infiniteHermitian_standardBorelSpace : StandardBorelSpace InfiniteHermitian := inferInstance

/-- The principal N-by-N corner of an infinite Hermitian matrix. -/
def corner (N : ℕ) (A : InfiniteHermitian) : Hermitian N :=
  ⟨A.val.submatrix Fin.val Fin.val, A.property.submatrix Fin.val⟩

theorem continuous_corner (N : ℕ) : Continuous (corner N) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_apply j.val).comp ((continuous_apply i.val).comp continuous_subtype_val)

theorem measurable_corner (N : ℕ) : Measurable (corner N) := (continuous_corner N).measurable

/-- Principal-corner restriction between two finite levels. -/
def restrict {K N : ℕ} (h : K ≤ N) (A : Hermitian N) : Hermitian K :=
  ⟨A.val.submatrix (Fin.castLE h) (Fin.castLE h), A.property.submatrix (Fin.castLE h)⟩

theorem continuous_restrict {K N : ℕ} (h : K ≤ N) : Continuous (restrict h) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_apply (Fin.castLE h j)).comp
    ((continuous_apply (Fin.castLE h i)).comp continuous_subtype_val)

@[simp] theorem restrict_corner {K N : ℕ} (h : K ≤ N) (A : InfiniteHermitian) :
    restrict h (corner N A) = corner K A := rfl

@[simp] theorem restrict_self {N : ℕ} (A : Hermitian N) : restrict (le_refl N) A = A := rfl

theorem restrict_comp {K M N : ℕ} (hKM : K ≤ M) (hMN : M ≤ N) (A : Hermitian N) :
    restrict hKM (restrict hMN A) = restrict (hKM.trans hMN) A := rfl

/-- The decreasing eigenvalue tuple, retaining all multiplicities. -/
noncomputable def eigenvalues {N : ℕ} (A : Hermitian N) : Tuple N where
  x i := A.property.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm i)
  ordered := fun _ _ h => A.property.eigenvalues₀_antitone h

/-- Products over the library's spectral indexing equal products over our ordered tuple. -/
theorem prod_eigenvalues {N : ℕ} (A : Hermitian N) {R : Type*} [CommMonoid R] (f : ℝ → R) :
    (∏ i : Fin N, f (A.property.eigenvalues i)) = ∏ i : Fin N, f ((eigenvalues A).x i) := by
  let e : Fin N ≃ Fin (Fintype.card (Fin N)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm
  calc
    _ = ∏ i : Fin (Fintype.card (Fin N)), f (A.property.eigenvalues₀ i) :=
      Equiv.prod_comp e _
    _ = _ := (Equiv.prod_comp (finCongr (Fintype.card_fin N).symm)
      (fun i => f (A.property.eigenvalues₀ i))).symm

/-- The characteristic polynomial has exactly the displayed ordered eigenvalues. -/
theorem charpoly_eq {N : ℕ} (A : Hermitian N) :
    A.val.charpoly = ∏ i : Fin N, (Polynomial.X - Polynomial.C ((eigenvalues A).x i : ℂ)) := by
  rw [A.property.charpoly_eq]
  exact prod_eigenvalues A (fun t : ℝ => Polynomial.X - Polynomial.C (t : ℂ))

/-- Invariance of determinant under unitary conjugation. -/
theorem det_unitary_conjugate {N : ℕ} (U : unitary (Matrix (Fin N) (Fin N) ℂ))
    (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.det ((U : Matrix (Fin N) (Fin N) ℂ) * A * (star U : Matrix (Fin N) (Fin N) ℂ)) =
      Matrix.det A := by
  rw [Matrix.det_mul, Matrix.det_mul]
  have h := congrArg Matrix.det (Unitary.coe_mul_star_self U)
  rw [Matrix.det_mul, Matrix.det_one] at h
  simp only [Unitary.coe_star] at h
  calc
    _ = Matrix.det A * (Matrix.det (U : Matrix (Fin N) (Fin N) ℂ) *
      Matrix.det (star U : Matrix (Fin N) (Fin N) ℂ)) := by ring
    _ = _ := by rw [h, mul_one]

/-- The determinant–eigenvalue product identity, with no distinctness hypothesis. -/
theorem det_one_sub_smul {N : ℕ} (A : Hermitian N) (z : ℂ) :
    Matrix.det (1 - z • A.val) = ∏ i : Fin N, (1 - z * ((eigenvalues A).x i : ℂ)) := by
  let U := A.property.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (A.property.eigenvalues i : ℂ))
  have he : A.val = (U : Matrix (Fin N) (Fin N) ℂ) * D *
      (star U : Matrix (Fin N) (Fin N) ℂ) := A.property.spectral_theorem
  have hmat : 1 - z • A.val = (U : Matrix (Fin N) (Fin N) ℂ) * (1 - z • D) *
      (star U : Matrix (Fin N) (Fin N) ℂ) := by
    have hU : (U : Matrix (Fin N) (Fin N) ℂ) * star (U : Matrix (Fin N) (Fin N) ℂ) = 1 := by
      simpa only [Unitary.coe_star] using Unitary.coe_mul_star_self U
    rw [he, mul_sub, sub_mul, mul_one, hU]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [hmat, det_unitary_conjugate]
  have hd : (1 - z • D) = Matrix.diagonal (fun i => 1 - z * (A.property.eigenvalues i : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [D]
    · simp [D, hij]
  rw [hd, Matrix.det_diagonal]
  exact prod_eigenvalues A (fun t : ℝ => (1 : ℂ) - z * (t : ℂ))


end OV.MatrixModel

end WeylSourcePart4

/-! Source section: `OV/OrbitalPolynomial.lean`. -/

/-!
# The deterministic polynomial in the Dixon–Anderson link

Assiotis–Najnudel 1905.08684v2, Definition 1.1. These algebraic prerequisites
allow coincident top-row entries and zero weights. The normalised weights yield
a monic degree-N polynomial. Reality and the ordered interlacing of its roots
are proved independently in `OV.OrbitalRoots`, not assumed in this definition.
-/

@[expose] public section WeylSourcePart5

open Finset Polynomial

namespace OV
namespace Orbital

/-- The monic product with the j-th top-row entry deleted, retaining all other
indices and therefore retaining multiplicities of coincident entries. -/
noncomputable def deletePolynomial {N : ℕ} (y : Tuple (N + 1)) (j : Fin (N + 1)) : ℝ[X] :=
  ∏ k ∈ Finset.univ.erase j, (X - C (y.x k))

/-- The degree-N polynomial whose ordered roots will define the Dixon–Anderson link. -/
noncomputable def weightedDeletePolynomial {N : ℕ} (y : Tuple (N + 1))
    (d : Fin (N + 1) → ℝ) : ℝ[X] :=
  ∑ j, C (d j) * deletePolynomial y j

theorem deletePolynomial_monic {N : ℕ} (y : Tuple (N + 1)) (j : Fin (N + 1)) :
    (deletePolynomial y j).Monic := monic_prod_X_sub_C y.x _

theorem deletePolynomial_natDegree {N : ℕ} (y : Tuple (N + 1)) (j : Fin (N + 1)) :
    (deletePolynomial y j).natDegree = N := by
  classical
  unfold deletePolynomial
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ => monic_X_sub_C (y.x k))]
  simp

theorem deletePolynomial_coeff {N : ℕ} (y : Tuple (N + 1)) (j : Fin (N + 1)) :
    (deletePolynomial y j).coeff N = 1 := by
  simpa only [deletePolynomial_natDegree y j] using (deletePolynomial_monic y j).coeff_natDegree

theorem weightedDeletePolynomial_natDegree_le {N : ℕ} (y : Tuple (N + 1))
    (d : Fin (N + 1) → ℝ) : (weightedDeletePolynomial y d).natDegree ≤ N := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  exact (Polynomial.natDegree_C_mul_le _ _).trans_eq (deletePolynomial_natDegree y j)

theorem weightedDeletePolynomial_coeff {N : ℕ} (y : Tuple (N + 1))
    (d : Fin (N + 1) → ℝ) : (weightedDeletePolynomial y d).coeff N = ∑ j, d j := by
  simp [weightedDeletePolynomial, Polynomial.coeff_C_mul, deletePolynomial_coeff]

theorem weightedDeletePolynomial_monic {N : ℕ} (y : Tuple (N + 1))
    (d : Fin (N + 1) → ℝ) (hd : ∑ j, d j = 1) :
    (weightedDeletePolynomial y d).Monic :=
  Polynomial.monic_of_natDegree_le_of_coeff_eq_one N (weightedDeletePolynomial_natDegree_le y d)
    ((weightedDeletePolynomial_coeff y d).trans hd)

theorem weightedDeletePolynomial_natDegree {N : ℕ} (y : Tuple (N + 1))
    (d : Fin (N + 1) → ℝ) (hd : ∑ j, d j = 1) :
    (weightedDeletePolynomial y d).natDegree = N :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (weightedDeletePolynomial_natDegree_le y d)
    (by rw [weightedDeletePolynomial_coeff, hd]; exact one_ne_zero)

/-- Evaluation at a top-row coordinate leaves only the matching delete-one term.
The identity remains valid when top-row entries coincide. -/
theorem weightedDeletePolynomial_eval_entry {N : ℕ} (y : Tuple (N + 1))
    (d : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    (weightedDeletePolynomial y d).eval (y.x j) =
      d j * ∏ k ∈ Finset.univ.erase j, (y.x j - y.x k) := by
  classical
  simp only [weightedDeletePolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, deletePolynomial, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
  apply Finset.sum_eq_single j
  · intro k _ hkj
    have hj : j ∈ (Finset.univ : Finset (Fin (N + 1))).erase k := by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact Ne.symm hkj
    rw [Finset.prod_eq_zero hj (sub_self (y.x j)), mul_zero]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

end Orbital
end OV


end WeylSourcePart5

/-! Source section: `OV/StrictOrbitalRoots.lean`. -/

@[expose] public section WeylSourcePart6

open Finset Polynomial
open scoped Topology

namespace OV.Orbital

/-- The polynomial of an ordered root tuple, with every multiplicity retained. -/
noncomputable def rootPolynomial {N : ℕ} (x : Tuple N) : ℝ[X] :=
  ∏ i, (X - C (x.x i))

theorem rootPolynomial_monic {N : ℕ} (x : Tuple N) : (rootPolynomial x).Monic :=
  monic_prod_X_sub_C x.x _

theorem rootPolynomial_natDegree {N : ℕ} (x : Tuple N) : (rootPolynomial x).natDegree = N := by
  unfold rootPolynomial
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (x.x i))]
  simp

/-- The sign of the delete-one product for a strictly decreasing top row. -/
theorem delete_product_sign {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (j : Fin (N + 1)) :
    0 < (-1 : ℝ) ^ j.val * ∏ k ∈ Finset.univ.erase j, (y.x j - y.x k) := by
  classical
  have hs : (Finset.univ : Finset (Fin (N + 1))).erase j = Finset.Iio j ∪ Finset.Ioi j := by
    ext k
    simp only [mem_erase, mem_univ, and_true, mem_union, mem_Iio, mem_Ioi]
    exact ne_iff_lt_or_gt
  have hd : Disjoint (Finset.Iio j) (Finset.Ioi j) := (Finset.disjoint_Ioi_Iio j).symm
  have he : (∏ k ∈ Finset.Iio j, (y.x j - y.x k)) =
      (-1 : ℝ) ^ j.val * ∏ k ∈ Finset.Iio j, (y.x k - y.x j) := by
    rw [← Fin.card_Iio j, ← Finset.prod_neg]
    apply Finset.prod_congr rfl
    intro k _
    ring
  rw [hs, Finset.prod_union hd, he]
  have hsq : (-1 : ℝ) ^ j.val * (-1 : ℝ) ^ j.val = 1 := by
    rw [← mul_pow]
    norm_num
  have hp : 0 < ∏ k ∈ Finset.Iio j, (y.x k - y.x j) :=
    Finset.prod_pos (fun k hk => sub_pos.mpr (hy (Finset.mem_Iio.mp hk)))
  have hq : 0 < ∏ k ∈ Finset.Ioi j, (y.x j - y.x k) :=
    Finset.prod_pos (fun k hk => sub_pos.mpr (hy (Finset.mem_Ioi.mp hk)))
  calc
    0 < (∏ k ∈ Finset.Iio j, (y.x k - y.x j)) *
        (∏ k ∈ Finset.Ioi j, (y.x j - y.x k)) := mul_pos hp hq
    _ = ((-1 : ℝ) ^ j.val * (-1 : ℝ) ^ j.val) *
        ((∏ k ∈ Finset.Iio j, (y.x k - y.x j)) *
          (∏ k ∈ Finset.Ioi j, (y.x j - y.x k))) := by rw [hsq, one_mul]
    _ = _ := by ring

/-- A strictly positive weight gives the alternating nonzero endpoint values. -/
theorem weighted_eval_sign {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (d : Fin (N + 1) → ℝ) (hd : ∀ j, 0 < d j) (j : Fin (N + 1)) :
    0 < (-1 : ℝ) ^ j.val * (weightedDeletePolynomial y d).eval (y.x j) := by
  rw [weightedDeletePolynomial_eval_entry]
  have := mul_pos (hd j) (delete_product_sign y hy j)
  nlinarith

/-- For simple top rows and strictly positive weights there is a root in every
open gap. The general closed-gap result is obtained later by compactness. -/
theorem exists_root_in_gap {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (d : Fin (N + 1) → ℝ) (hd : ∀ j, 0 < d j) (i : Fin N) :
    ∃ t ∈ Set.Ioo (y.x i.succ) (y.x i.castSucc), (weightedDeletePolynomial y d).eval t = 0 := by
  let f (t : ℝ) := (-1 : ℝ) ^ i.val * (weightedDeletePolynomial y d).eval t
  have ha : f (y.x i.succ) < 0 := by
    have h := weighted_eval_sign y hy d hd i.succ
    simp only [Fin.val_succ, pow_succ] at h
    dsimp [f]
    nlinarith
  have hb : 0 < f (y.x i.castSucc) := weighted_eval_sign y hy d hd i.castSucc
  have hab : y.x i.succ < y.x i.castSucc := hy (by exact Fin.castSucc_lt_succ)
  have hc : Continuous f := continuous_const.mul (weightedDeletePolynomial y d).continuous
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hab.le hc.continuousOn ⟨ha.le, hb.le⟩
  have hta : y.x i.succ < t := lt_of_le_of_ne ht.1 (by intro h; subst t; linarith)
  have htb : t < y.x i.castSucc := lt_of_le_of_ne ht.2 (by intro h; subst t; linarith)
  refine ⟨t, ⟨hta, htb⟩, ?_⟩
  have hn : (-1 : ℝ) ^ i.val ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_eq_zero.mp he).resolve_left hn

/-- A monic degree-N polynomial with N distinct displayed roots is their product. -/
theorem eq_rootPolynomial_of_distinct_roots {N : ℕ} (p : ℝ[X]) (hp : p.Monic)
    (hdeg : p.natDegree ≤ N) (x : Tuple N) (hx : Function.Injective x.x)
    (hr : ∀ i, p.eval (x.x i) = 0) : p = rootPolynomial x := by
  classical
  let s : Multiset ℝ := (Finset.univ : Finset (Fin N)).val.map x.x
  have hs : s.Nodup := Multiset.Nodup.map hx Finset.univ.nodup
  have hsle : s ≤ p.roots := (Multiset.le_iff_subset hs).mpr (by
    intro r hr'
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hr'
    exact (Polynomial.mem_roots hp.ne_zero).mpr (hr i))
  have hdvd := (s.prod_X_sub_C_dvd_iff_le_roots hp.ne_zero).mpr hsle
  have hprod : (s.map (fun r => X - C r)).prod = rootPolynomial x := by
    simp only [s, Multiset.map_map, Function.comp_def, rootPolynomial]
    rfl
  rw [hprod] at hdvd
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le (rootPolynomial_monic x) hp hdvd
    (by rw [rootPolynomial_natDegree]; exact hdeg)

/-- Strict-case ordered real-root representation. -/
theorem exists_strict_interlacing_roots {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (d : Fin (N + 1) → ℝ) (hd : ∀ j, 0 < d j) (hs : ∑ j, d j = 1) :
    ∃ x : Tuple N, Interlaces x y ∧ weightedDeletePolynomial y d = rootPolynomial x := by
  classical
  choose r hrgap hrzero using exists_root_in_gap y hy d hd
  have hro : StrictAnti r := by
    intro i j hij
    have hm : i.succ ≤ j.castSucc := by change i.val + 1 ≤ j.val; omega
    exact (hrgap j).2.trans_le ((y.ordered hm).trans (hrgap i).1.le)
  let x : Tuple N := ⟨r, hro.antitone⟩
  refine ⟨x, ?_, eq_rootPolynomial_of_distinct_roots _ (weightedDeletePolynomial_monic y d hs)
    (weightedDeletePolynomial_natDegree_le y d) x hro.injective hrzero⟩
  intro i
  exact ⟨(hrgap i).2.le, (hrgap i).1.le⟩

end OV.Orbital


end WeylSourcePart6

/-! Source section: `OV/OrbitalRoots.lean`. -/

@[expose] public section WeylSourcePart7

open Filter Finset Polynomial Set
open scoped Topology

namespace OV.Orbital

/-- Evaluation of the link polynomial depends continuously on the top row and weights. -/
theorem continuous_weighted_eval (N : ℕ) (t : ℝ) :
    Continuous (fun p : Tuple (N + 1) × (Fin (N + 1) → ℝ) =>
      (weightedDeletePolynomial p.1 p.2).eval t) := by
  simp only [weightedDeletePolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, deletePolynomial, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
  apply continuous_finsetSum
  intro j _
  apply ((continuous_apply j).comp continuous_snd).mul
  apply continuous_finsetProd
  intro k _
  exact continuous_const.sub ((Tuple.continuous_entry k).comp continuous_fst)

theorem continuous_root_eval (N : ℕ) (t : ℝ) :
    Continuous (fun x : Tuple N => (rootPolynomial x).eval t) := by
  simp only [rootPolynomial, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact continuous_finsetProd _ (fun i _ => continuous_const.sub (Tuple.continuous_entry i))

/-- A limit of interlacing real-root representations is a representation with all
multiplicities retained, even when several adjacent gaps collapse. -/
theorem limit_root_representation {N : ℕ} {y : Tuple (N + 1)} {d : Fin (N + 1) → ℝ}
    {yn : ℕ → Tuple (N + 1)} {dn : ℕ → Fin (N + 1) → ℝ} {xn : ℕ → Tuple N} {x : Tuple N}
    (hy : Tendsto yn atTop (𝓝 y)) (hd : Tendsto dn atTop (𝓝 d))
    (hx : Tendsto xn atTop (𝓝 x))
    (hr : ∀ n, Interlaces (xn n) (yn n) ∧ weightedDeletePolynomial (yn n) (dn n) = rootPolynomial (xn n)) :
    Interlaces x y ∧ weightedDeletePolynomial y d = rootPolynomial x := by
  refine ⟨?_, ?_⟩
  · intro i
    have hx' := (Tuple.continuous_entry i).continuousAt.tendsto.comp hx
    have hyu := (Tuple.continuous_entry i.castSucc).continuousAt.tendsto.comp hy
    have hyl := (Tuple.continuous_entry i.succ).continuousAt.tendsto.comp hy
    exact ⟨le_of_tendsto_of_tendsto hx' hyu (.of_forall fun n => (hr n).1 i |>.1),
      le_of_tendsto_of_tendsto hyl hx' (.of_forall fun n => (hr n).1 i |>.2)⟩
  · apply Polynomial.funext
    intro t
    have hl := (continuous_weighted_eval N t).continuousAt.tendsto.comp (hy.prodMk_nhds hd)
    have hr' := (continuous_root_eval N t).continuousAt.tendsto.comp hx
    exact tendsto_nhds_unique (hl.congr (fun n => congrArg (Polynomial.eval t) (hr n).2)) hr'

/-- Compact boxes in the existing Weyl-chamber topology. -/
theorem isCompact_tupleBox (N : ℕ) (L U : ℝ) :
    IsCompact {x : Tuple N | ∀ i, x.x i ∈ Icc L U} :=
  (Tuple.isClosedEmbedding_x N).isCompact_preimage (isCompact_pi_infinite fun _ => isCompact_Icc)

private noncomputable def eps (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity
private theorem eps_le_one (n : ℕ) : eps n ≤ 1 := by
  unfold eps
  rw [div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]
private theorem eps_tendsto : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

private noncomputable def perturbRow {N : ℕ} (y : Tuple (N + 1)) (n : ℕ) : Tuple (N + 1) where
  x i := y.x i - (i.val : ℝ) * eps n
  ordered := by
    intro i j hij
    have h := y.ordered hij
    have hi : (i.val : ℝ) ≤ j.val := by exact_mod_cast hij
    nlinarith [eps_pos n]

private theorem perturbRow_strict {N : ℕ} (y : Tuple (N + 1)) (n : ℕ) :
    StrictAnti (perturbRow y n).x := by
  intro i j hij
  have h := y.ordered hij.le
  have hi : (i.val : ℝ) < j.val := by exact_mod_cast hij
  dsimp [perturbRow]
  nlinarith [eps_pos n]

private theorem perturbRow_tendsto {N : ℕ} (y : Tuple (N + 1)) :
    Tendsto (perturbRow y) atTop (𝓝 y) := by
  apply (Tuple.isClosedEmbedding_x (N + 1)).isEmbedding.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  have h := (eps_tendsto.const_mul (i.val : ℝ)).const_sub (y.x i)
  simpa only [perturbRow, Function.comp_apply, mul_zero, sub_zero] using h

private noncomputable def perturbWeights {N : ℕ} (d : Fin (N + 1) → ℝ) (n : ℕ)
    (j : Fin (N + 1)) : ℝ := (d j + eps n) / (1 + (N + 1 : ℝ) * eps n)

private theorem perturbWeights_pos {N : ℕ} (d : Fin (N + 1) → ℝ) (hd : ∀ i, 0 ≤ d i)
    (n : ℕ) (j : Fin (N + 1)) : 0 < perturbWeights d n j := by
  unfold perturbWeights
  exact div_pos (add_pos_of_nonneg_of_pos (hd j) (eps_pos n)) (by have := eps_pos n; positivity)

private theorem perturbWeights_sum {N : ℕ} (d : Fin (N + 1) → ℝ) (hd : ∑ i, d i = 1) (n : ℕ) :
    ∑ i, perturbWeights d n i = 1 := by
  unfold perturbWeights
  rw [← Finset.sum_div, Finset.sum_add_distrib, hd]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact div_self (by have := eps_pos n; positivity)

private theorem perturbWeights_tendsto {N : ℕ} (d : Fin (N + 1) → ℝ) :
    Tendsto (perturbWeights d) atTop (𝓝 d) := by
  apply tendsto_pi_nhds.mpr
  intro j
  have h := (eps_tendsto.const_add (d j)).div
    ((eps_tendsto.const_mul (N + 1 : ℝ)).const_add 1) (by norm_num : (1 : ℝ) + (N + 1 : ℝ) * 0 ≠ 0)
  simpa only [perturbWeights, add_zero, mul_zero, div_one, Pi.div_def] using h

/-- The weighted polynomial has an ordered real-root tuple interlacing the
original top row. Zero weights and repeated top-row entries are allowed. -/
theorem exists_interlacing_roots {N : ℕ} (y : Tuple (N + 1)) (d : Fin (N + 1) → ℝ)
    (hd : ∀ j, 0 ≤ d j) (hs : ∑ j, d j = 1) :
    ∃ x : Tuple N, Interlaces x y ∧ weightedDeletePolynomial y d = rootPolynomial x := by
  classical
  have hh (n : ℕ) := exists_strict_interlacing_roots (perturbRow y n) (perturbRow_strict y n)
    (perturbWeights d n) (perturbWeights_pos d hd n) (perturbWeights_sum d hs n)
  choose xn hxn using hh
  let L := y.x (Fin.last N) - (N + 1 : ℝ)
  let U := y.x 0
  have hbox (n : ℕ) : xn n ∈ {x : Tuple N | ∀ i, x.x i ∈ Icc L U} := by
    intro i
    have hi := (hxn n).1 i
    have hyl := y.ordered (Fin.le_last i.succ)
    have hyu := y.ordered (Fin.zero_le i.castSucc)
    have hiv : (i.val + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast i.isLt
    have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have he := eps_le_one n
    have he0 := (eps_pos n).le
    dsimp [perturbRow] at hi
    simp only [Nat.cast_add, Nat.cast_one] at hi
    have hm := mul_le_mul_of_nonneg_left he (show (0 : ℝ) ≤ i.val + 1 by positivity)
    constructor
    · dsimp [L]
      nlinarith
    · dsimp [U]
      nlinarith
  obtain ⟨x, _, φ, hφ, hx⟩ := (isCompact_tupleBox N L U).tendsto_subseq hbox
  refine ⟨x, limit_root_representation (perturbRow_tendsto y |>.comp hφ.tendsto_atTop)
    (perturbWeights_tendsto d |>.comp hφ.tendsto_atTop) hx (fun n => hxn (φ n))⟩

end OV.Orbital


end WeylSourcePart7

/-! Source section: `OV/OrbitalRootMap.lean`. -/

@[expose] public section WeylSourcePart8

open Filter Finset Polynomial Set
open scoped Topology

namespace OV.Orbital

/-- The roots multiset of a displayed real-root tuple includes every occurrence. -/
theorem rootPolynomial_roots {N : ℕ} (x : Tuple N) :
    (rootPolynomial x).roots = (Finset.univ : Finset (Fin N)).val.map x.x := by
  let s := (Finset.univ : Finset (Fin N)).val.map x.x
  have hp : (s.map (fun r => X - C r)).prod = rootPolynomial x := by
    simp only [s, Multiset.map_map, Function.comp_def, rootPolynomial]
    rfl
  rw [← hp]
  exact roots_multiset_prod_X_sub_C s

/-- A monic polynomial determines its decreasing root tuple uniquely, including multiplicities. -/
theorem rootPolynomial_injective (N : ℕ) : Function.Injective (@rootPolynomial N) := by
  intro x y he
  have hm := congrArg Polynomial.roots he
  rw [rootPolynomial_roots, rootPolynomial_roots, Fin.univ_val_map, Fin.univ_val_map] at hm
  have hp := Multiset.coe_eq_coe.mp hm
  have hl : List.ofFn x.x = List.ofFn y.x :=
    hp.eq_of_pairwise' (List.sortedGE_ofFn_iff.mpr x.ordered).pairwise
      (List.sortedGE_ofFn_iff.mpr y.ordered).pairwise
  exact Tuple.ext (List.ofFn_injective hl)

/-- The closed simplex of nonnegative normalised weights for a top row of size N+1. -/
abbrev Weights (N : ℕ) :=
  {d : Fin (N + 1) → ℝ // (∀ j, 0 ≤ d j) ∧ ∑ j, d j = 1}

/-- Canonical decreasing real-root tuple for the Dixon–Anderson polynomial. -/
noncomputable def interlacingRoots {N : ℕ} (y : Tuple (N + 1)) (d : Weights N) : Tuple N :=
  Classical.choose (exists_interlacing_roots y d.val d.property.1 d.property.2)

theorem interlacingRoots_spec {N : ℕ} (y : Tuple (N + 1)) (d : Weights N) :
    Interlaces (interlacingRoots y d) y ∧
      weightedDeletePolynomial y d.val = rootPolynomial (interlacingRoots y d) :=
  Classical.choose_spec (exists_interlacing_roots y d.val d.property.1 d.property.2)

/-- Existence and uniqueness for the entire closed simplex and weak Weyl chamber. -/
theorem existsUnique_interlacing_roots {N : ℕ} (y : Tuple (N + 1))
    (d : Fin (N + 1) → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : ∑ i, d i = 1) :
    ∃! x : Tuple N, Interlaces x y ∧ weightedDeletePolynomial y d = rootPolynomial x := by
  obtain ⟨x, hx⟩ := exists_interlacing_roots y d hd hs
  exact ⟨x, hx, fun z hz => (rootPolynomial_injective N) (hz.2.symm.trans hx.2)⟩

/-- Explicit real-rootedness: the polynomial splits completely over the reals. -/
theorem weightedDeletePolynomial_splits {N : ℕ} (y : Tuple (N + 1))
    (d : Fin (N + 1) → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : ∑ i, d i = 1) :
    (weightedDeletePolynomial y d).Splits := by
  obtain ⟨x, _, he⟩ := exists_interlacing_roots y d hd hs
  rw [he, Polynomial.splits_iff_card_roots, rootPolynomial_roots, rootPolynomial_natDegree]
  simp

/-- The full roots multiset, rather than only its underlying set. -/
theorem interlacingRoots_roots {N : ℕ} (y : Tuple (N + 1)) (d : Weights N) :
    (weightedDeletePolynomial y d.val).roots =
      (Finset.univ : Finset (Fin N)).val.map (interlacingRoots y d).x := by
  rw [(interlacingRoots_spec y d).2, rootPolynomial_roots]

/-- Compactness of interlacing roots for convergent top rows. -/
theorem subsequence_root_representation {N : ℕ} {yn : ℕ → Tuple (N + 1)}
    {dn : ℕ → Fin (N + 1) → ℝ} {xn : ℕ → Tuple N} {y : Tuple (N + 1)} {d : Fin (N + 1) → ℝ}
    (hy : Tendsto yn atTop (𝓝 y)) (hd : Tendsto dn atTop (𝓝 d))
    (hr : ∀ n, Interlaces (xn n) (yn n) ∧ weightedDeletePolynomial (yn n) (dn n) = rootPolynomial (xn n)) :
    ∃ (x : Tuple N) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (xn ∘ φ) atTop (𝓝 x) ∧
      Interlaces x y ∧ weightedDeletePolynomial y d = rootPolynomial x := by
  let L := y.x (Fin.last N) - 1
  let U := y.x 0 + 1
  have hL : ∀ᶠ n in atTop, L ≤ (yn n).x (Fin.last N) :=
    ((Tuple.continuous_entry (Fin.last N)).continuousAt.tendsto.comp hy).eventually_const_le (by dsimp [L]; linarith)
  have hU : ∀ᶠ n in atTop, (yn n).x 0 ≤ U :=
    ((Tuple.continuous_entry 0).continuousAt.tendsto.comp hy).eventually_le_const (by dsimp [U]; linarith)
  have hbox : ∀ᶠ n in atTop, xn n ∈ {x : Tuple N | ∀ i, x.x i ∈ Icc L U} := by
    filter_upwards [hL, hU] with n hnL hnU i
    exact ⟨hnL.trans (((yn n).ordered (Fin.le_last i.succ)).trans ((hr n).1 i).2),
      ((hr n).1 i).1.trans (((yn n).ordered (Fin.zero_le i.castSucc)).trans hnU)⟩
  obtain ⟨x, _, φ, hφ, hx⟩ := (isCompact_tupleBox N L U).tendsto_subseq' hbox.frequently
  have hrep := limit_root_representation (hy.comp hφ.tendsto_atTop) (hd.comp hφ.tendsto_atTop)
    hx (fun n => hr (φ n))
  exact ⟨x, φ, hφ, hx, hrep⟩

/-- Joint continuity of the ordered root map, including collisions and zero weights. -/
theorem continuous_interlacingRoots (N : ℕ) :
    Continuous (fun p : Tuple (N + 1) × Weights N => interlacingRoots p.1 p.2) := by
  apply continuous_iff_seqContinuous.mpr
  intro ps p hp
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  have hy := hp.fst_nhds.comp hns
  have hd := continuous_subtype_val.continuousAt.tendsto.comp (hp.snd_nhds.comp hns)
  obtain ⟨x, φ, hφ, hx, hrep⟩ := subsequence_root_representation hy hd
    (fun n => interlacingRoots_spec (ps (ns n)).1 (ps (ns n)).2)
  have he : x = interlacingRoots p.1 p.2 := (rootPolynomial_injective N)
    (hrep.2.symm.trans (interlacingRoots_spec p.1 p.2).2)
  exact ⟨φ, by simpa only [he, Function.comp_def] using hx⟩

theorem measurable_interlacingRoots (N : ℕ) :
    Measurable (fun p : Tuple (N + 1) × Weights N => interlacingRoots p.1 p.2) :=
  (continuous_interlacingRoots N).measurable

end OV.Orbital


end WeylSourcePart8

/-! Source section: `OV/HermitianSpectrum.lean`. -/

/-! # Continuity of ordered Hermitian eigenvalues, including collisions -/

@[expose] public section WeylSourcePart9

open Filter Finset MeasureTheory Set Matrix
open scoped Topology

namespace OV.MatrixModel

noncomputable def entryNormSum {N : ℕ} (A : Hermitian N) : ℝ := ∑ i, ∑ j, ‖A.val i j‖

theorem continuous_entryNormSum (N : ℕ) : Continuous (@entryNormSum N) := by
  change Continuous (fun A : Hermitian N => ∑ i : Fin N, ∑ j : Fin N, ‖A.val i j‖)
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  have hm : Continuous (Subtype.val : Hermitian N → Matrix (Fin N) (Fin N) ℂ) :=
    continuous_subtype_val
  exact (hm.matrix_elem i j).norm

theorem eigenvalue_norm_le_entryNormSum {N : ℕ} (A : Hermitian N) (i : Fin N) :
    |A.property.eigenvalues i| ≤ entryNormSum A := by
  have hm : (A.property.eigenvalues i : ℂ) ∈ spectrum ℂ A.val := by
    rw [A.property.spectrum_eq_image_range]
    exact ⟨_, ⟨i, rfl⟩, rfl⟩
  have hlin : (A.property.eigenvalues i : ℂ) ∈ spectrum ℂ (Matrix.toLin' A.val) := by
    change (A.property.eigenvalues i : ℂ) ∈
      spectrum ℂ ((Matrix.toLinAlgEquiv (Pi.basisFun ℂ (Fin N))) A.val)
    rwa [AlgEquiv.spectrum_eq]
  have heg := Module.End.HasEigenvalue.of_mem_spectrum hlin
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball heg
  simp only [Metric.mem_closedBall, dist_eq_norm] at hk
  have hrow : ‖(A.property.eigenvalues i : ℂ)‖ ≤ ∑ j, ‖A.val k j‖ := by
    calc
      _ ≤ ‖(A.property.eigenvalues i : ℂ) - A.val k k‖ + ‖A.val k k‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ (∑ j ∈ univ.erase k, ‖A.val k j‖) + ‖A.val k k‖ := by linarith [hk]
      _ = _ := Finset.sum_erase_add _ _ (mem_univ k)
  have htotal : (∑ j, ‖A.val k j‖) ≤ entryNormSum A :=
    Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (mem_univ k)
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hrow.trans htotal

theorem exists_library_eigenvalue {N : ℕ} (A : Hermitian N) (i : Fin N) :
    ∃ j : Fin N, (eigenvalues A).x i = A.property.eigenvalues j := by
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  refine ⟨e (Fin.cast (Fintype.card_fin N).symm i), ?_⟩
  simp only [eigenvalues, Matrix.IsHermitian.eigenvalues]
  change A.property.eigenvalues₀ _ = A.property.eigenvalues₀ (e.symm (e _))
  rw [e.symm_apply_apply]

theorem ordered_eigenvalue_norm_le {N : ℕ} (A : Hermitian N) (i : Fin N) :
    |(eigenvalues A).x i| ≤ entryNormSum A := by
  obtain ⟨j, hj⟩ := exists_library_eigenvalue A i
  rw [hj]
  exact eigenvalue_norm_le_entryNormSum A j

theorem charpoly_eval_eigenvalues {N : ℕ} (A : Hermitian N) (t : ℝ) :
    A.val.charpoly.eval (t : ℂ) = (((Orbital.rootPolynomial (eigenvalues A)).eval t : ℝ) : ℂ) := by
  rw [charpoly_eq]
  simp only [Orbital.rootPolynomial, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Complex.ofReal_prod, Complex.ofReal_sub]

theorem continuous_charpoly_eval (N : ℕ) (z : ℂ) :
    Continuous (fun A : Hermitian N => A.val.charpoly.eval z) := by
  simp only [Matrix.eval_charpoly]
  exact (continuous_const.sub continuous_subtype_val).matrix_det

/-- Ordered eigenvalues are continuous even when several eigenvalues coincide. -/
theorem continuous_eigenvalues (N : ℕ) : Continuous (@eigenvalues N) := by
  apply continuous_iff_seqContinuous.mpr
  intro An A hA
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  let B := entryNormSum A + 1
  have hb : ∀ᶠ n in atTop, eigenvalues (An (ns n)) ∈
      {x : Tuple N | ∀ i, x.x i ∈ Icc (-B) B} := by
    have ht := ((continuous_entryNormSum N).tendsto A).comp (hA.comp hns)
    filter_upwards [ht.eventually_le_const (lt_add_one _)] with n hn i
    exact abs_le.mp ((ordered_eigenvalue_norm_le (An (ns n)) i).trans hn)
  obtain ⟨x, _, ms, hms, hlim⟩ := (Orbital.isCompact_tupleBox N (-B) B).tendsto_subseq' hb.frequently
  have he : Orbital.rootPolynomial x = Orbital.rootPolynomial (eigenvalues A) := by
    apply Polynomial.funext
    intro t
    apply Complex.ofReal_injective
    have hl := ((Orbital.continuous_root_eval N t).tendsto x).comp hlim
    have hlC := (Complex.continuous_ofReal.tendsto _).comp hl
    have hr := ((continuous_charpoly_eval N (t : ℂ)).tendsto A).comp
      (hA.comp (hns.comp hms.tendsto_atTop))
    rw [charpoly_eval_eigenvalues A t] at hr
    exact tendsto_nhds_unique hlC
      (hr.congr (fun n => charpoly_eval_eigenvalues (An (ns (ms n))) t))
  have hx := Orbital.rootPolynomial_injective N he
  exact ⟨ms, hx ▸ hlim⟩

theorem measurable_eigenvalues (N : ℕ) : Measurable (@eigenvalues N) :=
  (continuous_eigenvalues N).measurable

theorem measurable_corner_spectrum (N : ℕ) :
    Measurable (fun A : InfiniteHermitian => eigenvalues (corner N A)) :=
  (measurable_eigenvalues N).comp (measurable_corner N)

end OV.MatrixModel


end WeylSourcePart9

/-! Source section: `OV/HermitianOrbits.lean`. -/

/-! # Unitary conjugacy and the ordered spectrum -/

@[expose] public section WeylSourcePart10

open Matrix MeasureTheory Set Unitary

namespace OV.MatrixModel

abbrev UnitaryMatrix (N : ℕ) := unitary (Matrix (Fin N) (Fin N) ℂ)

noncomputable def diagonal {N : ℕ} (x : Tuple N) : Hermitian N :=
  ⟨Matrix.diagonal (fun i => (x.x i : ℂ)), Matrix.isHermitian_diagonal_iff.mpr
    (fun _ => by simp [IsSelfAdjoint])⟩

theorem continuous_diagonal (N : ℕ) : Continuous (@diagonal N) := by
  apply Continuous.subtype_mk
  exact (continuous_pi (fun i => Complex.continuous_ofReal.comp (Tuple.continuous_entry i))).matrix_diagonal

@[simp] theorem eigenvalues_diagonal {N : ℕ} (x : Tuple N) : eigenvalues (diagonal x) = x := by
  apply Orbital.rootPolynomial_injective N
  apply Polynomial.funext
  intro t
  apply Complex.ofReal_injective
  rw [← charpoly_eval_eigenvalues (diagonal x) t]
  simp only [diagonal, Matrix.charpoly_diagonal, Orbital.rootPolynomial, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Complex.ofReal_prod, Complex.ofReal_sub]

/-- Concrete unitary conjugation, retaining the Hermitian constraint. -/
def conjugate {N : ℕ} (U : UnitaryMatrix N) (A : Hermitian N) : Hermitian N :=
  ⟨(U : Matrix (Fin N) (Fin N) ℂ) * A.val * star (U : Matrix (Fin N) (Fin N) ℂ), by
    change star ((U : Matrix (Fin N) (Fin N) ℂ) * A.val * star (U : Matrix (Fin N) (Fin N) ℂ)) = _
    simp only [star_mul, star_star, A.property.star_eq, mul_assoc]⟩

theorem continuous_conjugate (N : ℕ) :
    Continuous (fun p : UnitaryMatrix N × Hermitian N => conjugate p.1 p.2) := by
  apply Continuous.subtype_mk
  have hU : Continuous (fun p : UnitaryMatrix N × Hermitian N =>
      (p.1 : Matrix (Fin N) (Fin N) ℂ)) := continuous_subtype_val.comp continuous_fst
  have hA : Continuous (fun p : UnitaryMatrix N × Hermitian N => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  exact (hU.matrix_mul hA).matrix_mul hU.star

theorem charpoly_conjugate {N : ℕ} (U : UnitaryMatrix N) (A : Hermitian N) :
    (conjugate U A).val.charpoly = A.val.charpoly := by
  change ((U : Matrix (Fin N) (Fin N) ℂ) * A.val * star (U : Matrix (Fin N) (Fin N) ℂ)).charpoly = _
  rw [Matrix.charpoly_mul_comm, ← mul_assoc]
  have hU : star (U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    simpa only [Unitary.coe_star] using Unitary.coe_star_mul_self U
  rw [hU, one_mul]

theorem eigenvalues_eq_of_charpoly_eq {N : ℕ} {A B : Hermitian N}
    (h : A.val.charpoly = B.val.charpoly) : eigenvalues A = eigenvalues B := by
  apply Orbital.rootPolynomial_injective N
  apply Polynomial.funext
  intro t
  apply Complex.ofReal_injective
  rw [← charpoly_eval_eigenvalues A t, ← charpoly_eval_eigenvalues B t, h]

@[simp] theorem eigenvalues_conjugate {N : ℕ} (U : UnitaryMatrix N) (A : Hermitian N) :
    eigenvalues (conjugate U A) = eigenvalues A :=
  eigenvalues_eq_of_charpoly_eq (charpoly_conjugate U A)

/-- Equality of ordered spectra is precisely equality of unitary orbits. -/
theorem eigenvalues_eq_iff_conjugate {N : ℕ} (A B : Hermitian N) :
    eigenvalues A = eigenvalues B ↔ ∃ U : UnitaryMatrix N, conjugate U A = B := by
  constructor
  · intro hs
    have hc : A.val.charpoly = B.val.charpoly := by rw [charpoly_eq A, charpoly_eq B, hs]
    have heig := (A.property.eigenvalues_eq_eigenvalues_iff B.property).mpr hc
    let U := B.property.eigenvectorUnitary * star A.property.eigenvectorUnitary
    refine ⟨U, ?_⟩
    apply Subtype.ext
    change conjStarAlgAut ℂ _ U A.val = B.val
    rw [show U = B.property.eigenvectorUnitary * star A.property.eigenvectorUnitary from rfl,
      conjStarAlgAut_mul_apply, A.property.conjStarAlgAut_star_eigenvectorUnitary, heig]
    exact B.property.spectral_theorem.symm
  · rintro ⟨U, rfl⟩
    exact (eigenvalues_conjugate U A).symm

end OV.MatrixModel


end WeylSourcePart10
