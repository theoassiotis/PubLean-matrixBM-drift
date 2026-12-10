module

public import MatrixBMDrift.RectangularBessel

/-!
# The rank-one case of the single-unitary Bessel alternant

The rectangular zero-jet theorem reduces the positive rank-one case to a
single Bessel-series value. At the zero node use the full zero normalization.
-/

@[expose] public section

open Matrix
open scoped BigOperators ComplexOrder

namespace MatrixBMDrift

/-- An ordered row with at most one nonzero entry, in its last position. -/
def rankOneRow (m : ℕ) (r : ℝ) : Row (m + 1) :=
  fun i => if i = Fin.last m then r else 0

@[simp] theorem rankOneRow_last (m : ℕ) (r : ℝ) :
    rankOneRow m r (Fin.last m) = r := by
  simp [rankOneRow]

@[simp] theorem rankOneRow_castSucc {m : ℕ} (r : ℝ) (i : Fin m) :
    rankOneRow m r i.castSucc = 0 := by
  simp [rankOneRow, Fin.castSucc_ne_last]

private theorem rankOneRow_eq_prependZero (m : ℕ) (r : ℝ) :
    rankOneRow m r = prependZeroRow m (fun _ : Fin 1 => r) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have he : j.castAdd 1 = j.castSucc := rfl
    rw [prependZeroRow_castAdd, he, rankOneRow_castSucc]
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    have he : (0 : Fin 1).natAdd m = Fin.last m := by
      apply Fin.ext
      simp
    rw [prependZeroRow_natAdd, he, rankOneRow_last]

theorem singleAlternant_matrixBesselColumn_rankOne (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    singleAlternant (fun j : Fin (m + 1) => matrixBesselColumn j.val) (rankOneRow m r) =
      matrixBesselNormalization (m + 1) * (besselSeries (m : ℝ) r / besselSeries (m : ℝ) 0) := by
  rcases eq_or_lt_of_le hr with hzero | hpos
  · subst r
    have hrow : rankOneRow m 0 = 0 := by ext; simp [rankOneRow]
    rw [hrow, singleAlternant_matrixBesselColumn_zero,
      div_self (besselSeries_pos (Nat.cast_nonneg m) le_rfl).ne', mul_one]
  · have hnorm : matrixBesselNormalization (m + 1) =
        matrixBesselNormalization m * besselSeries (m : ℝ) 0 := by
      unfold matrixBesselNormalization
      rw [Fin.prod_univ_castSucc, Fin.val_last, besselSeries_nat_zero]
      rfl
    have htail : singleAlternant (fun j : Fin 1 => fun z =>
        z ^ j.val * besselSeries ((m + j.val : ℕ) : ℝ) z) (fun _ : Fin 1 => r) =
          besselSeries (m : ℝ) r := by
      have hinj : Function.Injective (fun _ : Fin 1 => r) := fun _ _ _ => Subsingleton.elim _ _
      simp [singleAlternant, confluenceOrder_eq_zero_of_injective hinj, dividedDerivative_zero,
        crossBlockVandermonde]
    rw [rankOneRow_eq_prependZero, singleAlternant_matrixBesselColumn_prependZero
      (fun _ => hpos) monotone_const, htail, hnorm]
    field_simp [(besselSeries_pos (Nat.cast_nonneg m) le_rfl).ne']

theorem ofReal_ascendingEigenvalues_one (X : PSDMatrix 1) :
    (((ascendingEigenvalues X).val 0 : ℝ) : ℂ) = X.val 0 0 := by
  calc
    _ = ∑ i : Fin 1, (((ascendingEigenvalues X).val i : ℝ) : ℂ) :=
      (Fin.sum_univ_one _).symm
    _ = ∑ i : Fin 1, ((X.property.1.eigenvalues i : ℝ) : ℂ) :=
      (sum_ascendingEigenvalues X (fun r : ℝ => (r : ℂ))).symm
    _ = X.val.trace := X.property.1.trace_eq_sum_eigenvalues.symm
    _ = _ := Matrix.trace_fin_one _

private theorem charpoly_fin_one (A : CMatrix 1 1) :
    A.charpoly = Polynomial.X - Polynomial.C (A 0 0) := by
  simp [Matrix.charpoly, Matrix.charmatrix, Matrix.scalar_apply]

private theorem monotone_rankOneRow (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Monotone (rankOneRow m r) := by
  intro i j hij
  by_cases hi : i = Fin.last m
  · subst i
    rw [le_antisymm hij (Fin.le_last j)]
  · simp only [rankOneRow, hi, ite_false]
    split <;> simp [hr]

private theorem charpoly_spectralDiagonal_rankOne (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    let R : ClosedChamber (m + 1) := ⟨rankOneRow m r,
      ⟨fun i => by simp only [rankOneRow]; split <;> simp [hr], monotone_rankOneRow m hr⟩⟩
    (spectralDiagonal R).val.charpoly = Polynomial.X ^ m * (Polynomial.X - Polynomial.C (r : ℂ)) := by
  dsimp only [spectralDiagonal]
  rw [Matrix.charpoly_diagonal, Fin.prod_univ_castSucc]
  simp

/-- In one column the nonzero node of the rectangular orbit integral is
the squared drift norm times the scalar Gram state. -/
theorem matrixBesselH_one {m : ℕ} (M : CMatrix (m + 1) 1) (X : PSDMatrix 1) :
    matrixBesselH M X = matrixBesselNormalization (m + 1) *
      (besselSeries (m : ℝ) (driftEnergy M * (ascendingEigenvalues X).val 0) /
        besselSeries (m : ℝ) 0) := by
  let r : ℝ := driftEnergy M * (ascendingEigenvalues X).val 0
  have henergy : 0 ≤ driftEnergy M :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))
  have hr : 0 ≤ r := mul_nonneg henergy ((ascendingEigenvalues X).property.1 0)
  let R : ClosedChamber (m + 1) := ⟨rankOneRow m r,
    ⟨fun i => by simp only [rankOneRow]; split <;> simp [hr], monotone_rankOneRow m hr⟩⟩
  let Y : PSDMatrix (m + 1) := ⟨M * X.val * Mᴴ, X.property.mul_mul_conjTranspose_same M⟩
  have hscalar : (Mᴴ * (M * X.val)) 0 0 = (r : ℂ) := by
    rw [← Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_one,
      ← Matrix.trace_fin_one (Mᴴ * M), ← ofReal_driftEnergy,
      ← ofReal_ascendingEigenvalues_one X, ← Complex.ofReal_mul]
  have hpoly : Y.val.charpoly = (spectralDiagonal R).val.charpoly := by
    change (M * X.val * Mᴴ).charpoly = _
    rw [Matrix.charpoly_mul_comm_of_le (M * X.val) Mᴴ (by simp), charpoly_fin_one, hscalar]
    rw [charpoly_spectralDiagonal_rankOne m hr]
    simp
  have hs := ascendingEigenvalues_eq_of_charpoly_eq (X := Y) (Y := spectralDiagonal R) hpoly
  rw [ascendingEigenvalues_spectralDiagonal] at hs
  change singleAlternant _ (ascendingEigenvalues Y).val = _
  rw [hs]
  exact singleAlternant_matrixBesselColumn_rankOne m hr

end MatrixBMDrift
