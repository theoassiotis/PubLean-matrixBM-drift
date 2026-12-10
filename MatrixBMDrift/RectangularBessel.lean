module

public import MatrixBMDrift.ConfluentAlternant
public import MatrixBMDrift.GramSection
public import MatrixBMDrift.MatrixBesselNormalization
public import MatrixBMDrift.SpectralOrbit

/-!
# Rectangular spectrum and the forced zero jets

For a rectangular Gram product the extra eigenvalues are zeros. The zero
jets in the single-unitary alternant form a triangular block. When the
remaining nodes are positive, their common row factors cancel
the mixed factors in the Vandermonde.
-/

@[expose] public section

open Matrix
open scoped BigOperators ComplexOrder

namespace MatrixBMDrift

/-- Prepend the rectangular zero coordinates to the smaller spectrum. -/
def prependZeroRow {n : ℕ} (m : ℕ) (x : Row n) : Row (m + n) :=
  Fin.append 0 x

@[simp] theorem prependZeroRow_castAdd {m n : ℕ} (x : Row n) (i : Fin m) :
    prependZeroRow m x (i.castAdd n) = 0 := by simp [prependZeroRow]

@[simp] theorem prependZeroRow_natAdd {m n : ℕ} (x : Row n) (i : Fin n) :
    prependZeroRow m x (i.natAdd m) = x i := by simp [prependZeroRow]

/-- The padded row is ordered and nonnegative even if the smaller row
itself contains zero or repeated eigenvalues. -/
def prependZeroChamber {n : ℕ} (m : ℕ) (x : ClosedChamber n) : ClosedChamber (m + n) := by
  refine ⟨prependZeroRow m x.val, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp
    · simpa using x.property.1 j
  · intro i j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
      refine Fin.addCases (fun b => ?_) (fun b => ?_) j
    · simp
    · intro _
      simpa using x.property.1 b
    · intro h
      exfalso
      have hn : m + a.val ≤ b.val := h
      omega
    · intro h
      have hn : m + a.val ≤ m + b.val := h
      simpa using x.property.2 (show a ≤ b from Nat.le_of_add_le_add_left hn)

/-- The rectangular characteristic-polynomial identity locates all forced
zeros at the beginning of the actual ordered spectrum. -/
theorem ascendingEigenvalues_mulConjTranspose {m n : ℕ} (A : CMatrix (m + n) n) :
    ascendingEigenvalues
      (⟨A * Aᴴ, Matrix.posSemidef_self_mul_conjTranspose A⟩ : PSDMatrix (m + n)) =
        prependZeroChamber m (ascendingEigenvalues (gram A)) := by
  let Y : PSDMatrix (m + n) := ⟨A * Aᴴ, Matrix.posSemidef_self_mul_conjTranspose A⟩
  let x := ascendingEigenvalues (gram A)
  have hp : Y.val.charpoly = (spectralDiagonal (prependZeroChamber m x)).val.charpoly := by
    have hmn : Fintype.card (Fin n) ≤ Fintype.card (Fin (m + n)) := by simp
    change (A * Aᴴ).charpoly = _
    rw [Matrix.charpoly_mul_comm_of_le A Aᴴ hmn]
    change Polynomial.X ^ (Fintype.card (Fin (m + n)) - Fintype.card (Fin n)) *
      (gram A).val.charpoly = _
    rw [charpoly_eq_ascendingEigenvalues (gram A)]
    simp only [Fintype.card_fin, Nat.add_sub_cancel_right, spectralDiagonal,
      Matrix.charpoly_diagonal, prependZeroChamber]
    rw [Fin.prod_univ_add]
    simp [x]
  simpa only [ascendingEigenvalues_spectralDiagonal] using
    ascendingEigenvalues_eq_of_charpoly_eq (X := Y)
      (Y := spectralDiagonal (prependZeroChamber m x)) hp

private theorem castAdd_lt_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) :
    i.castAdd n < j.natAdd m := by
  change i.val < m + j.val
  omega

private theorem confluenceOrder_prependZero_left {m n : ℕ} (x : Row n) (i : Fin m) :
    confluenceOrder (prependZeroRow m x) (i.castAdd n) = i.val := by
  classical
  unfold confluenceOrder
  have hset : (Finset.univ.filter (fun j : Fin (m + n) => j < i.castAdd n ∧
      prependZeroRow m x j = prependZeroRow m x (i.castAdd n))) = Finset.Iio (i.castAdd n) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    refine ⟨And.left, fun hj => ⟨hj, ?_⟩⟩
    revert hj
    refine Fin.addCases (fun k _ => ?_) (fun k hk => ?_) j
    · simp
    · exact (not_lt_of_ge (castAdd_lt_natAdd i k).le hk).elim
  rw [hset, Fin.card_Iio]
  rfl

private theorem confluenceOrder_prependZero_right {m n : ℕ} {x : Row n}
    (hx : ∀ i, 0 < x i) (i : Fin n) :
    confluenceOrder (prependZeroRow m x) (i.natAdd m) = confluenceOrder x i := by
  classical
  let emb : Fin n ↪ Fin (m + n) := ⟨Fin.natAdd m, fun a b h => by
    have h' := congrArg Fin.val h
    apply Fin.ext
    change m + a.val = m + b.val at h'
    omega⟩
  unfold confluenceOrder
  have heq : (Finset.univ.filter fun j : Fin (m + n) => j < i.natAdd m ∧
      prependZeroRow m x j = prependZeroRow m x (i.natAdd m)) =
        (Finset.univ.filter fun k => k < i ∧ x k = x i).map emb := by
    ext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [Finset.mem_filter, Finset.mem_univ, prependZeroRow_castAdd,
        prependZeroRow_natAdd, (hx i).ne, and_false, false_iff]
      intro hj
      obtain ⟨l, _, he⟩ := Finset.mem_map.mp hj
      exact (castAdd_lt_natAdd k l).ne he.symm
    · have hr : k.natAdd m ∈
          (Finset.univ.filter fun l : Fin n => l < i ∧ x l = x i).map emb ↔
          k ∈ (Finset.univ.filter fun l : Fin n => l < i ∧ x l = x i) :=
        Finset.mem_map' emb
      rw [hr]
      simp
  rw [heq, Finset.card_map]

theorem crossBlockVandermonde_prependZero {m n : ℕ} {x : Row n}
    (hx : ∀ i, 0 < x i) :
    crossBlockVandermonde (prependZeroRow m x) =
      (∏ j, x j ^ m) * crossBlockVandermonde x := by
  classical
  unfold crossBlockVandermonde
  rw [Fin.prod_univ_add]
  have hleft (i : Fin m) :
      (∏ j : Fin (m + n), if i.castAdd n < j ∧ prependZeroRow m x (i.castAdd n) ≠
        prependZeroRow m x j then prependZeroRow m x j - prependZeroRow m x (i.castAdd n)
        else 1) = ∏ j, x j := by
    rw [Fin.prod_univ_add]
    simp [castAdd_lt_natAdd, fun j => (hx j).ne]
  have hright (i : Fin n) :
      (∏ j : Fin (m + n), if i.natAdd m < j ∧ prependZeroRow m x (i.natAdd m) ≠
        prependZeroRow m x j then prependZeroRow m x j - prependZeroRow m x (i.natAdd m)
        else 1) = ∏ j, if i < j ∧ x i ≠ x j then x j - x i else 1 := by
    rw [Fin.prod_univ_add]
    simp [fun j => not_lt_of_ge (castAdd_lt_natAdd j i).le]
  simp_rw [hleft, hright, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow]

/-- Exact removal of forced zero jets when the remaining spectrum is
positive. The Bessel order shifts by the rectangular defect. The proof
uses the confluent jets even when positive nodes repeat. -/
theorem singleAlternant_matrixBesselColumn_prependZero {m n : ℕ} {x : Row n}
    (hpos : ∀ i, 0 < x i) (hx : Monotone x) :
    singleAlternant (fun j : Fin (m + n) => matrixBesselColumn j.val) (prependZeroRow m x) =
      matrixBesselNormalization m *
        singleAlternant (fun j : Fin n => fun r => r ^ j.val * besselSeries ((m + j.val : ℕ) : ℝ) r) x := by
  classical
  let A : Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
    Matrix.of fun i j => dividedDerivative (confluenceOrder (prependZeroRow m x) i)
      (matrixBesselColumn j.val) (prependZeroRow m x i)
  let B : Matrix (Fin m) (Fin m) ℝ := A.submatrix (Fin.castAdd n) (Fin.castAdd n)
  let C : Matrix (Fin n) (Fin m) ℝ := A.submatrix (Fin.natAdd m) (Fin.castAdd n)
  let f : Fin n → ℝ → ℝ := fun j r =>
    r ^ j.val * besselSeries ((m + j.val : ℕ) : ℝ) r
  let D : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => dividedDerivative (confluenceOrder x i) (f j) (x i)
  let E : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => dividedDerivative (confluenceOrder x i) (fun r => r ^ m * f j r) (x i)
  have hA : A.submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks B 0 C E := by
    ext (i | i) (j | j)
    · simp [B]
    · have hij : i.val < m + j.val := castAdd_lt_natAdd i j
      simp [A, confluenceOrder_prependZero_left,
        dividedDerivative_matrixBesselColumn_zero hij.le, hij.ne]
    · simp [C]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, finSumFinEquiv_apply_right,
        A, E, Matrix.of_apply, confluenceOrder_prependZero_right hpos, prependZeroRow_natAdd]
      congr 1
      funext r
      change r ^ (m + j.val) * besselSeries ((m + j.val : ℕ) : ℝ) r =
        r ^ m * (r ^ j.val * besselSeries ((m + j.val : ℕ) : ℝ) r)
      rw [pow_add, mul_assoc]
  have hB : B.det = matrixBesselNormalization m := by
    rw [Matrix.det_of_isLowerTriangular]
    · apply Finset.prod_congr rfl
      intro j _
      simp [B, A, confluenceOrder_prependZero_left,
        dividedDerivative_matrixBesselColumn_zero le_rfl, besselSeries_nat_zero]
    · intro i j hij
      change i.val < j.val at hij
      simp [B, A, confluenceOrder_prependZero_left,
        dividedDerivative_matrixBesselColumn_zero hij.le, hij.ne]
  have hE : E.det = (∏ i, x i ^ m) * D.det := by
    apply det_dividedDerivative_mul hx (fun r => r ^ m) f (by fun_prop)
    intro j
    exact (contDiff_id.pow _).mul (contDiff_besselSeries (Nat.cast_nonneg _))
  have hdet : A.det = matrixBesselNormalization m * ((∏ i, x i ^ m) * D.det) := by
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv A, hA,
      Matrix.det_fromBlocks_zero₁₂, hB, hE]
  have hp : (∏ i, x i ^ m) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hpos i).ne')
  change A.det / crossBlockVandermonde (prependZeroRow m x) =
    matrixBesselNormalization m * (D.det / crossBlockVandermonde x)
  rw [hdet, crossBlockVandermonde_prependZero hpos, mul_div_assoc, mul_div_mul_left _ _ hp]

/-- A square factor of the current PSD state reduces the nonzero spectrum
in the rectangular matrix-Bessel function to a Gram spectrum of width
equal to the number of columns. -/
theorem matrixBesselH_eq_prependZero_spectrum {m n : ℕ}
    (M : CMatrix (m + n) n) (X : PSDMatrix n) :
    let A := M * (gramSection (le_refl n) X)ᴴ
    matrixBesselH M X =
      singleAlternant (fun j : Fin (m + n) => matrixBesselColumn j.val)
        (prependZeroRow m (ascendingEigenvalues (gram A)).val) := by
  let G := gramSection (le_refl n) X
  have hG : Gᴴ * G = X.val := congrArg Subtype.val (gram_gramSection (le_refl n) X)
  let A := M * Gᴴ
  have he : M * X.val * Mᴴ = A * Aᴴ := by
    rw [← hG]
    simp [A, Matrix.mul_assoc]
  change singleAlternant _ (ascendingEigenvalues
    (⟨M * X.val * Mᴴ, X.property.mul_mul_conjTranspose_same M⟩ : PSDMatrix (m + n))).val = _
  have hY : (⟨M * X.val * Mᴴ, X.property.mul_mul_conjTranspose_same M⟩ : PSDMatrix (m + n)) =
      ⟨A * Aᴴ, Matrix.posSemidef_self_mul_conjTranspose A⟩ := Subtype.ext he
  rw [hY, ascendingEigenvalues_mulConjTranspose]
  rfl

/-- The smaller PSD representative has the characteristic polynomial
of the paper's `Mᴴ * M * X`, including singular states. -/
theorem charpoly_matrixBessel_gramSection {m n : ℕ}
    (M : CMatrix (m + n) n) (X : PSDMatrix n) :
    let G := gramSection (le_refl n) X
    let A := M * Gᴴ
    (gram A).val.charpoly = (Mᴴ * M * X.val).charpoly := by
  let G := gramSection (le_refl n) X
  have hG : Gᴴ * G = X.val := congrArg Subtype.val (gram_gramSection (le_refl n) X)
  change ((M * Gᴴ)ᴴ * (M * Gᴴ)).charpoly = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    _ = (G * (Mᴴ * M * Gᴴ)).charpoly := by simp only [Matrix.mul_assoc]
    _ = ((Mᴴ * M * Gᴴ) * G).charpoly := Matrix.charpoly_mul_comm _ _
    _ = (Mᴴ * M * X.val).charpoly := by rw [Matrix.mul_assoc (Mᴴ * M) Gᴴ G, hG]

/-- The rectangular single-unitary formula with the forced zeros
removed, evaluated in the actual smaller Gram spectrum. -/
theorem matrixBesselH_rectangular {m n : ℕ}
    (M : CMatrix (m + n) n) (X : PSDMatrix n) :
    let x := ascendingEigenvalues (gram (M * (gramSection (le_refl n) X)ᴴ))
    (∀ i, 0 < x.val i) →
    matrixBesselH M X = matrixBesselNormalization m *
      singleAlternant (fun j : Fin n => fun z =>
        z ^ j.val * besselSeries ((m + j.val : ℕ) : ℝ) z) x.val := by
  intro x hx
  rw [matrixBesselH_eq_prependZero_spectrum]
  exact singleAlternant_matrixBesselColumn_prependZero hx x.property.2

end MatrixBMDrift
