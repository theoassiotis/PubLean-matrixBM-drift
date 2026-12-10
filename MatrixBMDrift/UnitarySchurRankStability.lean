module
public import MatrixBMDrift.UnitarySchurRankStabilityAlgebra

/-! # Forced zero jets and rectangular rank stability of confluent Schur alternants -/
@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace MatrixBMDrift.CompactHaarSchur

lemma confluenceOrder_prependZero_left {m n : ℕ} (x : Row n) (i : Fin m) :
    confluenceOrder (prependZeroRow m x) (i.castAdd n) = i.val := by
  classical
  unfold confluenceOrder
  have hset : (Finset.univ.filter (fun j : Fin (m+n) => j < i.castAdd n ∧
      prependZeroRow m x j = prependZeroRow m x (i.castAdd n))) = Finset.Iio (i.castAdd n) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    refine ⟨And.left, fun hj => ⟨hj, ?_⟩⟩
    revert hj
    refine Fin.addCases (fun k _ => ?_) (fun k hk => ?_) j
    · simp
    · have h : m + k.val < i.val := hk
      omega
  rw [hset, Fin.card_Iio]
  rfl

lemma confluenceOrder_prependZero_right {m n : ℕ} {x : Row n}
    (hx : ∀ i, 0 < x i) (i : Fin n) :
    confluenceOrder (prependZeroRow m x) (i.natAdd m) = confluenceOrder x i := by
  classical
  let emb : Fin n ↪ Fin (m+n) := ⟨Fin.natAdd m, fun a b h => by
    apply Fin.ext
    have h' := congrArg Fin.val h
    change m + a.val = m + b.val at h'
    omega⟩
  unfold confluenceOrder
  have heq : (Finset.univ.filter fun j : Fin (m+n) => j < i.natAdd m ∧
      prependZeroRow m x j = prependZeroRow m x (i.natAdd m)) =
        (Finset.univ.filter fun k => k < i ∧ x k = x i).map emb := by
    ext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [Finset.mem_filter, Finset.mem_univ, prependZeroRow_castAdd,
        prependZeroRow_natAdd, (hx i).ne, and_false, false_iff]
      intro hj
      obtain ⟨l, _, he⟩ := Finset.mem_map.mp hj
      have h' := congrArg Fin.val he
      change m + l.val = k.val at h'
      omega
    · have hr : k.natAdd m ∈
          (Finset.univ.filter fun l : Fin n => l < i ∧ x l = x i).map emb ↔
          k ∈ (Finset.univ.filter fun l : Fin n => l < i ∧ x l = x i) :=
        Finset.mem_map' emb
      rw [hr]
      simp
  rw [heq, Finset.card_map]

lemma dividedDerivative_monomial_zero (r ell : ℕ) :
    dividedDerivative r (fun z : ℝ => z^ell) 0 = if r = ell then 1 else 0 := by
  by_cases he : r = ell
  · subst ell
    simpa only [mul_one, ite_eq_left rfl] using
      dividedDerivative_pow_mul_zero (fun _ => 1) contDiff_const (le_refl r)
  · simp only [dividedDerivative, iteratedDeriv_fun_pow_zero, ite_eq_right he, Nat.cast_zero, zero_div]

lemma exponentIndex_le_of_strictMono {N : ℕ} {ell : Fin N → ℕ}
    (hell : StrictMono ell) (i : Fin N) : i.val ≤ ell i := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ N =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h := hell (show i.castSucc < i.succ from Nat.lt_succ_self i.val)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih h)

lemma exists_missing_low_exponent {m n : ℕ} {ell : Fin (m+n) → ℕ}
    (hell : StrictMono ell) (hprefix : ¬ ∀ i : Fin m, ell (i.castAdd n) = i.val) :
    ∃ r : Fin m, ∀ j : Fin (m+n), ell j ≠ r.val := by
  classical
  let S := Finset.univ.filter (fun i : Fin m => ell (i.castAdd n) ≠ i.val)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := not_forall.mp hprefix
    exact ⟨i, by simp [S, hi]⟩
  let r := S.min' hS
  have hr : ell (r.castAdd n) ≠ r.val := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hprior (i : Fin m) (hi : i < r) : ell (i.castAdd n) = i.val := by
    by_contra h
    have hiS : i ∈ S := by simp [S, h]
    exact (not_le_of_gt hi) (Finset.min'_le S i hiS)
  have hle := exponentIndex_le_of_strictMono hell (r.castAdd n)
  have hge : r.val < ell (r.castAdd n) :=
    lt_of_le_of_ne hle hr.symm
  refine ⟨r, ?_⟩
  intro j
  by_cases hj : j < r.castAdd n
  · have hj' : j.val < m := lt_of_lt_of_le (show j.val < r.val from hj) (Nat.le_of_lt r.isLt)
    let i : Fin m := ⟨j.val, hj'⟩
    have he : j = i.castAdd n := Fin.ext rfl
    rw [he, hprior i (show i < r from hj)]
    exact (show i.val < r.val from hj).ne
  · by_cases he : j = r.castAdd n
    · simpa [he] using hr
    · have hlt : r.castAdd n < j := lt_of_le_of_ne (le_of_not_gt hj) (Ne.symm he)
      exact (hge.trans (hell hlt)).ne'

/-- Any missing forced exponent produces an identically zero leading jet row.
This vanishing theorem does not require positivity or distinctness of the tail. -/
theorem singleAlternant_monomials_prependZero_eq_zero {m n : ℕ}
    (ell : Fin (m+n) → ℕ) (hell : StrictMono ell) (x : Row n)
    (hprefix : ¬ ∀ i : Fin m, ell (i.castAdd n) = i.val) :
    singleAlternant (fun j z => z^(ell j)) (prependZeroRow m x) = 0 := by
  obtain ⟨r, hr⟩ := exists_missing_low_exponent hell hprefix
  unfold singleAlternant
  rw [Matrix.det_eq_zero_of_row_eq_zero (r.castAdd n), zero_div]
  intro j
  simp only [Matrix.of_apply, confluenceOrder_prependZero_left, prependZeroRow_castAdd,
    dividedDerivative_monomial_zero, ite_eq_right (hr j).symm]

/-- Removing m forced zero variables shifts the surviving exponent row by m.
The positive tail may have repeated coordinates; all such jets are retained. -/
theorem singleAlternant_monomials_prependStandardExponents {m n : ℕ}
    (ell : Fin n → ℕ) {x : Row n} (hpos : ∀ i, 0 < x i) (hx : Monotone x) :
    singleAlternant (fun j z => z^(prependStandardExponents m ell j)) (prependZeroRow m x) =
      singleAlternant (fun j z => z^(ell j)) x := by
  classical
  let A : Matrix (Fin (m+n)) (Fin (m+n)) ℝ := Matrix.of fun i j =>
    dividedDerivative (confluenceOrder (prependZeroRow m x) i)
      (fun z => z^(prependStandardExponents m ell j)) (prependZeroRow m x i)
  let C := A.submatrix (Fin.natAdd m) (Fin.castAdd n)
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    dividedDerivative (confluenceOrder x i) (fun z => z^(ell j)) (x i)
  let E : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    dividedDerivative (confluenceOrder x i) (fun z => z^m * z^(ell j)) (x i)
  have hA : A.submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks 1 0 C E := by
    ext (i | i) (j | j)
    · simp [A, confluenceOrder_prependZero_left, dividedDerivative_monomial_zero,
        Matrix.one_apply, Fin.ext_iff]
    · have hij : i.val ≠ m + ell j := by omega
      simp [A, confluenceOrder_prependZero_left, dividedDerivative_monomial_zero, hij]
    · simp [C]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, finSumFinEquiv_apply_right,
        A, E, Matrix.of_apply, confluenceOrder_prependZero_right hpos, prependZeroRow_natAdd,
        prependStandardExponents_natAdd]
      congr 1
      funext z
      rw [pow_add]
  have hE : E.det = (∏ i, x i^m) * D.det :=
    det_dividedDerivative_mul hx (fun z => z^m) (fun j z => z^(ell j))
      (by fun_prop) (fun _ => by fun_prop)
  have hdet : A.det = (∏ i, x i^m) * D.det := by
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv A, hA,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, hE]
  have hp : (∏ i, x i^m) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hpos i).ne')
  change A.det / crossBlockVandermonde (prependZeroRow m x) =
    D.det / crossBlockVandermonde x
  rw [hdet, crossBlockVandermonde_prependZero hpos, mul_div_mul_left _ _ hp]

/-- The surviving high exponents with the forced defect removed. -/
def shiftedHighExponents {m n : ℕ} (ell : Fin (m+n) → ℕ) : Fin n → ℕ :=
  fun i => ell (i.natAdd m) - m

lemma shiftedHighExponents_strictMono {m n : ℕ} {ell : Fin (m+n) → ℕ}
    (hell : StrictMono ell) : StrictMono (shiftedHighExponents ell) := by
  intro i j hij
  have hi := exponentIndex_le_of_strictMono hell (i.natAdd m)
  have hj := exponentIndex_le_of_strictMono hell (j.natAdd m)
  have hlt := hell (show i.natAdd m < j.natAdd m from Nat.add_lt_add_left hij m)
  simp only [shiftedHighExponents]
  change m + i.val ≤ ell (i.natAdd m) at hi
  change m + j.val ≤ ell (j.natAdd m) at hj
  omega

lemma prependStandardExponents_shiftedHighExponents {m n : ℕ} {ell : Fin (m+n) → ℕ}
    (hell : StrictMono ell) (hprefix : ∀ i : Fin m, ell (i.castAdd n) = i.val) :
    prependStandardExponents m (shiftedHighExponents ell) = ell := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa using (hprefix i).symm
  · simp only [prependStandardExponents_natAdd, shiftedHighExponents]
    have hi := exponentIndex_le_of_strictMono hell (i.natAdd m)
    change m + i.val ≤ ell (i.natAdd m) at hi
    omega

/-- Exact rank stability with the forced exponent condition made explicit. -/
theorem singleAlternant_monomials_prependZero {m n : ℕ}
    (ell : Fin (m+n) → ℕ) (hell : StrictMono ell) {x : Row n}
    (hpos : ∀ i, 0 < x i) (hx : Monotone x) :
    singleAlternant (fun j z => z^(ell j)) (prependZeroRow m x) =
      if ∀ i : Fin m, ell (i.castAdd n) = i.val then
        singleAlternant (fun j z => z^(shiftedHighExponents ell j)) x else 0 := by
  classical
  by_cases hprefix : ∀ i : Fin m, ell (i.castAdd n) = i.val
  · rw [ite_eq_left hprefix]
    have he := prependStandardExponents_shiftedHighExponents hell hprefix
    conv_lhs => rw [← he]
    exact singleAlternant_monomials_prependStandardExponents _ hpos hx
  · rw [ite_eq_right hprefix]
    exact singleAlternant_monomials_prependZero_eq_zero ell hell x hprefix

end MatrixBMDrift.CompactHaarSchur
