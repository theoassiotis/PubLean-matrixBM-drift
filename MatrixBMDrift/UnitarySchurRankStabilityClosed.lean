module
public import MatrixBMDrift.UnitarySchurRankStability

/-! # Closed-chamber rank stability, including additional zero eigenvalues -/
@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace MatrixBMDrift.CompactHaarSchur

lemma singleAlternant_monomials_cast {N M : ℕ} (h : N = M)
    (ell : Fin M → ℕ) (x : Row M) :
    singleAlternant (fun j z => z^(ell (Fin.cast h j))) (fun i => x (Fin.cast h i)) =
      singleAlternant (fun j z => z^(ell j)) x := by
  subst M
  rfl

lemma prependZeroRow_assoc {m q r : ℕ} (y : Row r) :
    (fun i => prependZeroRow m (prependZeroRow q y) (Fin.cast (Nat.add_assoc m q r) i)) =
      prependZeroRow (m+q) y := by
  unfold prependZeroRow
  rw [← Function.comp_def, ← Fin.append_assoc]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

lemma prependStandardExponents_assoc {m q r : ℕ} (ell : Fin r → ℕ) :
    (fun i => prependStandardExponents m (prependStandardExponents q ell)
      (Fin.cast (Nat.add_assoc m q r) i)) = prependStandardExponents (m+q) ell := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · have he : Fin.cast (Nat.add_assoc m q r) ((a.castAdd q).castAdd r) = a.castAdd (q+r) := Fin.ext rfl
      rw [he]
      simp
    · have he : Fin.cast (Nat.add_assoc m q r) ((a.natAdd m).castAdd r) =
          (a.castAdd r).natAdd m := Fin.ext rfl
      rw [he]
      simp
  · have he : Fin.cast (Nat.add_assoc m q r) (j.natAdd (m+q)) =
        (j.natAdd q).natAdd m := by apply Fin.ext; simp [Nat.add_assoc]
    rw [he]
    simp [Nat.add_assoc]

lemma singleAlternant_monomials_prependZero_eq_zero_of_missing {m n : ℕ}
    (ell : Fin (m+n) → ℕ) (x : Row n) (r : Fin m)
    (hr : ∀ j, ell j ≠ r.val) :
    singleAlternant (fun j z => z^(ell j)) (prependZeroRow m x) = 0 := by
  unfold singleAlternant
  rw [Matrix.det_eq_zero_of_row_eq_zero (r.castAdd n), zero_div]
  intro j
  simp only [Matrix.of_apply, confluenceOrder_prependZero_left, prependZeroRow_castAdd,
    dividedDerivative_monomial_zero, ite_eq_right (hr j).symm]

/-- Rank stability when the tail itself already has q zero eigenvalues.
Only the remaining positive row needs to be supplied. -/
theorem singleAlternant_monomials_prependStandardExponents_twice {m q r : ℕ}
    (ell : Fin (q+r) → ℕ) (hell : StrictMono ell) {y : Row r}
    (hpos : ∀ i, 0 < y i) (hy : Monotone y) :
    singleAlternant (fun j z => z^(prependStandardExponents m ell j))
        (prependZeroRow m (prependZeroRow q y)) =
      singleAlternant (fun j z => z^(ell j)) (prependZeroRow q y) := by
  classical
  by_cases hprefix : ∀ i : Fin q, ell (i.castAdd r) = i.val
  · let e := shiftedHighExponents ell
    have he : prependStandardExponents q e = ell :=
      prependStandardExponents_shiftedHighExponents hell hprefix
    rw [← he]
    have hcast := singleAlternant_monomials_cast (Nat.add_assoc m q r)
      (prependStandardExponents m (prependStandardExponents q e))
      (prependZeroRow m (prependZeroRow q y))
    rw [prependZeroRow_assoc] at hcast
    simp_rw [congrFun (prependStandardExponents_assoc e)] at hcast
    rw [← hcast, singleAlternant_monomials_prependStandardExponents e hpos hy,
      singleAlternant_monomials_prependStandardExponents e hpos hy]
  · rw [singleAlternant_monomials_prependZero_eq_zero ell hell _ hprefix]
    obtain ⟨a, ha⟩ := exists_missing_low_exponent hell hprefix
    let E : Fin ((m+q)+r) → ℕ := fun i =>
      prependStandardExponents m ell (Fin.cast (Nat.add_assoc m q r) i)
    have hmissing (j : Fin ((m+q)+r)) : E j ≠ (a.natAdd m).val := by
      unfold E
      generalize hj : Fin.cast (Nat.add_assoc m q r) j = j'
      refine Fin.addCases (fun b => ?_) (fun b => ?_) j'
      · simp only [prependStandardExponents_castAdd, Fin.val_natAdd]
        omega
      · simp only [prependStandardExponents_natAdd, Fin.val_natAdd]
        exact Nat.add_left_cancel_iff.not.mpr (ha b)
    have hz := singleAlternant_monomials_prependZero_eq_zero_of_missing E y (a.natAdd m) hmissing
    have hcast := singleAlternant_monomials_cast (Nat.add_assoc m q r)
      (prependStandardExponents m ell) (prependZeroRow m (prependZeroRow q y))
    rw [prependZeroRow_assoc] at hcast
    exact hcast.symm.trans hz

/-- Every finite nonnegative monotone row consists of a leading zero block and
a positive monotone row; no strict-positive-rank assumption is required. -/
lemma exists_prependZero_positive {n : ℕ} (x : Row n)
    (hnonneg : ∀ i, 0 ≤ x i) (hx : Monotone x) :
    ∃ q r, ∃ h : q+r = n, ∃ y : Row r, (∀ i, 0 < y i) ∧ Monotone y ∧
      (fun i => x (Fin.cast h i)) = prependZeroRow q y := by
  classical
  by_cases hpositive : ∃ i : Fin n, 0 < x i
  · have hex : ∃ a : ℕ, ∃ ha : a < n, 0 < x ⟨a, ha⟩ := by
      obtain ⟨i, hi⟩ := hpositive
      exact ⟨i.val, i.isLt, hi⟩
    let q := Nat.find hex
    obtain ⟨hq, hqpos⟩ := Nat.find_spec hex
    have hqn : q ≤ n := Nat.le_of_lt hq
    let r := n-q
    have hdim : q+r = n := Nat.add_sub_of_le hqn
    let y : Row r := fun i => x ⟨q+i.val, by dsimp [r] at i; omega⟩
    have hypos (i : Fin r) : 0 < y i := by
      apply lt_of_lt_of_le hqpos
      apply hx
      change q ≤ q+i.val
      omega
    have hymono : Monotone y := by
      intro i j hij
      apply hx
      change q+i.val ≤ q+j.val
      exact Nat.add_le_add_left hij q
    refine ⟨q, r, hdim, y, hypos, hymono, ?_⟩
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [prependZeroRow_castAdd]
      have hnot : ¬ 0 < x (Fin.cast hdim (j.castAdd r)) := by
        intro hjpos
        have hjn : j.val < n := by omega
        have hqle := Nat.find_min' hex (show ∃ ha : j.val < n, 0 < x ⟨j.val, ha⟩ from
          ⟨hjn, hjpos⟩)
        exact (not_le_of_gt j.isLt) hqle
      exact le_antisymm (le_of_not_gt hnot) (hnonneg _)
    · simp only [prependZeroRow_natAdd]
      rfl
  · have hz (i : Fin n) : x i = 0 :=
      le_antisymm (le_of_not_gt (fun hi => hpositive ⟨i, hi⟩)) (hnonneg i)
    refine ⟨n, 0, Nat.add_zero n, Fin.elim0, (fun i => Fin.elim0 i),
      (fun i => Fin.elim0 i), ?_⟩
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => Fin.elim0 j) i
    rw [prependZeroRow_castAdd]
    exact hz _

/-- Exact Schur rank stability on the whole closed nonnegative chamber,
including zero rank, repeated positive eigenvalues and further zero eigenvalues. -/
theorem singleAlternant_monomials_prependStandardExponents_closed {m n : ℕ}
    (ell : Fin n → ℕ) (hell : StrictMono ell) {x : Row n}
    (hnonneg : ∀ i, 0 ≤ x i) (hx : Monotone x) :
    singleAlternant (fun j z => z^(prependStandardExponents m ell j)) (prependZeroRow m x) =
      singleAlternant (fun j z => z^(ell j)) x := by
  obtain ⟨q, r, hdim, y, hypos, hymono, he⟩ := exists_prependZero_positive x hnonneg hx
  subst n
  change x = prependZeroRow q y at he
  rw [he]
  exact singleAlternant_monomials_prependStandardExponents_twice ell hell hypos hymono

/-- The full forced-prefix dichotomy on the closed nonnegative chamber. -/
theorem singleAlternant_monomials_prependZero_closed {m n : ℕ}
    (ell : Fin (m+n) → ℕ) (hell : StrictMono ell) {x : Row n}
    (hnonneg : ∀ i, 0 ≤ x i) (hx : Monotone x) :
    singleAlternant (fun j z => z^(ell j)) (prependZeroRow m x) =
      if ∀ i : Fin m, ell (i.castAdd n) = i.val then
        singleAlternant (fun j z => z^(shiftedHighExponents ell j)) x else 0 := by
  classical
  by_cases hprefix : ∀ i : Fin m, ell (i.castAdd n) = i.val
  · rw [ite_eq_left hprefix]
    have he := prependStandardExponents_shiftedHighExponents hell hprefix
    conv_lhs => rw [← he]
    exact singleAlternant_monomials_prependStandardExponents_closed _
      (shiftedHighExponents_strictMono hell) hnonneg hx
  · rw [ite_eq_right hprefix]
    exact singleAlternant_monomials_prependZero_eq_zero ell hell x hprefix

end MatrixBMDrift.CompactHaarSchur
