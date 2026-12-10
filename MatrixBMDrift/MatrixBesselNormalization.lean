module

public import MatrixBMDrift.MatrixStatements
public import MatrixBMDrift.BesselAnalysis
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Block








@[expose] public section

open Matrix
open scoped BigOperators ComplexOrder

namespace MatrixBMDrift
noncomputable section

theorem confluenceOrder_zero {n : ℕ} (i : Fin n) :
    confluenceOrder (0 : Row n) i = i.val := by
  classical
  unfold confluenceOrder
  have he : Finset.univ.filter (fun j : Fin n => j < i) =
      Finset.Iio i := by ext j; simp
  simp only [Pi.zero_apply, and_true, he, Fin.card_Iio]

@[simp]
theorem crossBlockVandermonde_zero (n : ℕ) :
    crossBlockVandermonde (0 : Row n) = 1 := by
  simp [crossBlockVandermonde]

/-- The only nonvanishing monomial factor in a jet of order at most its
power is the matching-order jet. -/
theorem dividedDerivative_pow_mul_zero
    (g : ℝ → ℝ) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    {i j : ℕ} (hij : i ≤ j) :
    dividedDerivative i (fun x => x ^ j * g x) 0 =
      if i = j then g 0 else 0 := by
  have hg' : ContDiffAt ℝ i g 0 := hg.contDiffAt.of_le (by exact_mod_cast le_top)
  rw [dividedDerivative, iteratedDeriv_fun_mul (by fun_prop) hg']
  simp_rw [iteratedDeriv_fun_pow_zero]
  by_cases he : i = j
  · subst i
    rw [Finset.sum_eq_single j]
    · simp [Nat.factorial_ne_zero]
    · intro b hb hbj
      simp [hbj]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [he]
    · intro b hb
      have hb' : b ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hbj : b ≠ j := by omega
      simp [hbj]

theorem dividedDerivative_matrixBesselColumn_zero {i j : ℕ} (hij : i ≤ j) :
    dividedDerivative i (matrixBesselColumn j) 0 =
      if i = j then besselSeries (j : ℝ) 0 else 0 :=
  dividedDerivative_pow_mul_zero (besselSeries (j : ℝ))
    (contDiff_besselSeries (Nat.cast_nonneg j)) hij

theorem besselSeries_nat_zero (j : ℕ) :
    besselSeries (j : ℝ) 0 = 1 / ((2 : ℝ) ^ j * (j.factorial : ℝ)) := by
  have h := besselPhi_zero (j : ℝ) 0
  simpa only [besselPhi, mul_zero, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] using h

/-- The exact dimension-dependent normalization constant. -/
def matrixBesselNormalization (k : ℕ) : ℝ :=
  ∏ j : Fin k, 1 / ((2 : ℝ) ^ j.val * (j.val.factorial : ℝ))

theorem matrixBesselNormalization_pos (k : ℕ) :
    0 < matrixBesselNormalization k := by
  apply Finset.prod_pos
  intro j hj
  exact one_div_pos.mpr (mul_pos (pow_pos (by norm_num) _) (Nat.cast_pos.mpr j.val.factorial_pos))

theorem singleAlternant_matrixBesselColumn_zero (k : ℕ) :
    singleAlternant (fun j : Fin k => matrixBesselColumn j.val) (0 : Row k) =
      matrixBesselNormalization k := by
  rw [singleAlternant, crossBlockVandermonde_zero, div_one]
  simp_rw [confluenceOrder_zero, Pi.zero_apply]
  have htri : (Matrix.of (fun i j : Fin k =>
      dividedDerivative i.val (matrixBesselColumn j.val) 0)).IsLowerTriangular := by
    intro i j hij
    have hij' : i.val < j.val := hij
    change dividedDerivative i.val (matrixBesselColumn j.val) 0 = 0
    rw [dividedDerivative_matrixBesselColumn_zero (i := i.val) (j := j.val) (Nat.le_of_lt hij')]
    simp [ne_of_lt hij']
  rw [Matrix.det_of_isLowerTriangular _ htri]
  apply Finset.prod_congr rfl
  intro j hj
  simp only [Matrix.of_apply, dividedDerivative_matrixBesselColumn_zero le_rfl,
    ite_true, besselSeries_nat_zero]

/-- The existing ordered-spectrum definition sends the zero PSD matrix to
the zero row; the finite reindexing does not affect zero eigenvalues. -/
theorem ascendingEigenvalues_zero_for_normalization (n : ℕ) :
    (ascendingEigenvalues (⟨0, Matrix.PosSemidef.zero⟩ : PSDMatrix n)).val = 0 := by
  let X : PSDMatrix n := ⟨0, Matrix.PosSemidef.zero⟩
  have he : X.property.1.eigenvalues = 0 :=
    X.property.1.eigenvalues_eq_zero_iff.mpr rfl
  funext i
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have hi := congrFun he (e (Fin.cast (Fintype.card_fin n).symm i.rev))
  change X.property.1.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i.rev) = 0
  change X.property.1.eigenvalues₀ (e.symm (e (Fin.cast (Fintype.card_fin n).symm i.rev))) = 0 at hi
  simpa only [e.symm_apply_apply] using hi



theorem matrixBesselH_zero {k n : ℕ} (M : CMatrix k n) :
    matrixBesselH M (⟨0, Matrix.PosSemidef.zero⟩ : PSDMatrix n) =
      matrixBesselNormalization k := by
  unfold matrixBesselH
  dsimp only
  have hY : (⟨M * (0 : CMatrix n n) * Mᴴ,
      (Matrix.PosSemidef.zero : (0 : CMatrix n n).PosSemidef).mul_mul_conjTranspose_same M⟩ :
      PSDMatrix k) = ⟨0, Matrix.PosSemidef.zero⟩ := by
    apply Subtype.ext
    simp
  rw [hY, ascendingEigenvalues_zero_for_normalization,
    singleAlternant_matrixBesselColumn_zero]



theorem matrixBesselH_zero_drift {k n : ℕ} (X : PSDMatrix n) :
    matrixBesselH (0 : CMatrix k n) X = matrixBesselNormalization k := by
  unfold matrixBesselH
  dsimp only
  have hY : (⟨(0 : CMatrix k n) * X.val * (0 : CMatrix k n)ᴴ,
      X.property.mul_mul_conjTranspose_same (0 : CMatrix k n)⟩ :
      PSDMatrix k) = ⟨0, Matrix.PosSemidef.zero⟩ := by
    apply Subtype.ext
    simp
  rw [hY, ascendingEigenvalues_zero_for_normalization,
    singleAlternant_matrixBesselColumn_zero]

theorem matrixBesselH_zero_pos {k n : ℕ} (M : CMatrix k n) :
    0 < matrixBesselH M (⟨0, Matrix.PosSemidef.zero⟩ : PSDMatrix n) := by
  rw [matrixBesselH_zero]
  exact matrixBesselNormalization_pos k


end
end MatrixBMDrift
