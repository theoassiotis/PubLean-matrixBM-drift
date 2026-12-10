module

public import MatrixBMDrift.AppendixBDeterminantalTimeSlices

/-! A concrete implicit correlation-kernel candidate for deterministic strict starts.
The source allows the inverse pairing matrix to remain implicit. The exact
single-time full-size determinant and scalar biorthogonal pairing are proved;
the all-orders mixed-time factorial identification remains a separate obligation. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory
open scoped BigOperators

namespace MatrixBMDrift.AppendixB

/-- The finite initial pairing matrix, with initial labels indexing rows and
eigenfunction labels indexing columns. -/
def initialPairingMatrix {n : ℕ} (ψ : ℝ → ℝ → ℝ) (rate x : Row n) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ψ (rate j) (x i)

@[simp] theorem det_initialPairingMatrix {n : ℕ} (ψ : ℝ → ℝ → ℝ) (rate x : Row n) :
    (initialPairingMatrix ψ rate x).det = determinantH ψ rate x := by
  rw [initialPairingMatrix, ← Matrix.det_transpose]
  rfl

/-- The source's nonzero eigenfunction determinant is exactly the required
invertibility of the finite pairing matrix. -/
theorem initialPairingMatrix_isUnit_det {n : ℕ} (ψ : ℝ → ℝ → ℝ) (rate x : Row n)
    (hH : determinantH ψ rate x ≠ 0) : IsUnit (initialPairingMatrix ψ rate x).det := by
  rw [det_initialPairingMatrix]
  exact isUnit_iff_ne_zero.mpr hH

/-- Actual forward scalar transition columns. -/
def forwardColumn {n : ℕ} (p : Time → ℝ → ℝ → ℝ) (x : Row n) (t : Time)
    (i : Fin n) (v : ℝ) : ℝ := p t (x i) v

/-- Actual backward eigenfunction columns in a time-zero normalized gauge. -/
def backwardColumn {n : ℕ} (ψ : ℝ → ℝ → ℝ) (rate : Row n) (t : Time)
    (j : Fin n) (v : ℝ) : ℝ := Real.exp (-rate j * (t : ℝ)) * ψ (rate j) v

/-- The implicit finite-size extended kernel: causal scalar propagation plus
the finite inverse-pairing correction. -/
def conditionedExtendedKernel {n : ℕ} (D : DiffusionFamily) (rate x : Row n)
    (s : Time) (u : ℝ) (t : Time) (v : ℝ) : ℝ :=
  -(if s < t then D.p (t-s) u v else 0) +
    ∑ j : Fin n, ∑ i : Fin n,
      backwardColumn D.eigenfunction rate s j u *
        (initialPairingMatrix D.eigenfunction rate x)⁻¹ j i *
          forwardColumn D.p x t i v

/-- Scalar spectral integration supplies the exact pairing for all positive times. -/
theorem integral_forward_mul_backward {n : ℕ} (D : DiffusionFamily) (rate x : Row n)
    (hD : ∀ j, D.IsAdmissibleAt (rate j)) (hx : ∀ i, x i ∈ D.interval)
    (t : Time) (ht : 0 < t) (i j : Fin n) :
    Integrable (fun v => forwardColumn D.p x t i v * backwardColumn D.eigenfunction rate t j v)
      (volume.restrict D.interval) ∧
    (∫ v in D.interval, forwardColumn D.p x t i v * backwardColumn D.eigenfunction rate t j v) =
      initialPairingMatrix D.eigenfunction rate x i j := by
  have hs := (hD j).scalar_spectral_integral (hx i) ht
  have heq (v : ℝ) : forwardColumn D.p x t i v * backwardColumn D.eigenfunction rate t j v =
      Real.exp (-rate j * (t : ℝ)) * (D.p t (x i) v * D.eigenfunction (rate j) v) := by
    unfold forwardColumn backwardColumn
    ring
  refine ⟨?_, ?_⟩
  · simpa only [heq] using hs.1.const_mul (Real.exp (-rate j * (t : ℝ)))
  · simp_rw [heq]
    rw [integral_const_mul, hs.2]
    rw [neg_mul, Real.exp_neg, ← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul]
    rfl

/-- At a single time the kernel matrix is literally a product of three finite matrices. -/
theorem conditionedExtendedKernel_matrix_equalTime {n : ℕ}
    (D : DiffusionFamily) (rate x y : Row n) (t : Time) :
    (Matrix.of fun a b : Fin n => conditionedExtendedKernel D rate x t (y a) t (y b)) =
      (Matrix.of fun a j : Fin n => backwardColumn D.eigenfunction rate t j (y a)) *
        (initialPairingMatrix D.eigenfunction rate x)⁻¹ *
          (Matrix.of fun i b : Fin n => forwardColumn D.p x t i (y b)) := by
  ext a b
  simp only [Matrix.of_apply, conditionedExtendedKernel, lt_self_iff_false, ite_false,
    neg_zero, zero_add, Matrix.mul_apply]
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

/-- The maximal single-time correlation determinant is exactly the source transition-density
formula on every labelled row. This is an algebraic identity with no unproved kernel input. -/
theorem det_conditionedExtendedKernel_equalTime {n : ℕ}
    (D : DiffusionFamily) (rate x y : Row n) (t : Time) :
    (Matrix.of fun a b : Fin n => conditionedExtendedKernel D rate x t (y a) t (y b)).det =
      generalConditionedDensity D.eigenfunction D.p rate t x y := by
  rw [conditionedExtendedKernel_matrix_equalTime, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_nonsing_inv, det_initialPairingMatrix]
  have hB : (Matrix.of fun a j : Fin n => backwardColumn D.eigenfunction rate t j (y a)).det =
      Real.exp (-(∑ i : Fin n, rate i) * (t : ℝ)) * determinantH D.eigenfunction rate y := by
    unfold backwardColumn
    have h := determinantH_exp_rates D.eigenfunction rate y (-(t : ℝ))
    simpa only [mul_neg, neg_mul] using h
  rw [hB]
  unfold forwardColumn generalConditionedDensity
  rw [Ring.inverse_eq_inv]
  ring

/-- Biorthogonalized backward columns, with the source's finite matrix inverse. -/
def dualColumn {n : ℕ} (D : DiffusionFamily) (rate x : Row n) (t : Time)
    (i : Fin n) (u : ℝ) : ℝ :=
  ∑ j : Fin n, backwardColumn D.eigenfunction rate t j u *
    (initialPairingMatrix D.eigenfunction rate x)⁻¹ j i

/-- The same-time kernel is a literal finite-rank projection expansion. -/
theorem conditionedExtendedKernel_equalTime_eq_sum_dual {n : ℕ}
    (D : DiffusionFamily) (rate x : Row n) (t : Time) (u v : ℝ) :
    conditionedExtendedKernel D rate x t u t v =
      ∑ i : Fin n, dualColumn D rate x t i u * forwardColumn D.p x t i v := by
  simp only [conditionedExtendedKernel, lt_self_iff_false, ite_false, neg_zero, zero_add, dualColumn]
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

/-- The inverse initial pairing matrix makes the propagated columns genuinely biorthogonal. -/
theorem integral_forward_mul_dual {n : ℕ} (D : DiffusionFamily) (rate x : Row n)
    (hD : ∀ j, D.IsAdmissibleAt (rate j)) (hx : ∀ i, x i ∈ D.interval)
    (hH : determinantH D.eigenfunction rate x ≠ 0) (t : Time) (ht : 0 < t) (i l : Fin n) :
    Integrable (fun v => forwardColumn D.p x t i v * dualColumn D rate x t l v)
      (volume.restrict D.interval) ∧
    (∫ v in D.interval, forwardColumn D.p x t i v * dualColumn D rate x t l v) =
      if i = l then 1 else 0 := by
  classical
  have hpair := integral_forward_mul_backward D rate x hD hx t ht
  have heq (v : ℝ) : forwardColumn D.p x t i v * dualColumn D rate x t l v =
      ∑ j : Fin n, (forwardColumn D.p x t i v * backwardColumn D.eigenfunction rate t j v) *
        (initialPairingMatrix D.eigenfunction rate x)⁻¹ j l := by
    simp only [dualColumn, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hint (j : Fin n) := ((hpair i j).1).mul_const
    ((initialPairingMatrix D.eigenfunction rate x)⁻¹ j l)
  refine ⟨?_, ?_⟩
  · simpa only [heq] using integrable_finsetSum Finset.univ (fun j _ => hint j)
  · simp_rw [heq]
    rw [integral_finsetSum _ (fun j _ => hint j)]
    simp_rw [integral_mul_const, (hpair _ _).2]
    change (initialPairingMatrix D.eigenfunction rate x *
      (initialPairingMatrix D.eigenfunction rate x)⁻¹) i l = _
    rw [Matrix.mul_nonsing_inv _ (initialPairingMatrix_isUnit_det D.eigenfunction rate x hH)]
    exact Matrix.one_apply

/-- The equal-time kernel has its correct fixed-size trace mass. -/
theorem integral_conditionedExtendedKernel_diagonal {n : ℕ}
    (D : DiffusionFamily) (rate x : Row n) (hD : ∀ j, D.IsAdmissibleAt (rate j))
    (hx : ∀ i, x i ∈ D.interval) (hH : determinantH D.eigenfunction rate x ≠ 0)
    (t : Time) (ht : 0 < t) :
    Integrable (fun u => conditionedExtendedKernel D rate x t u t u) (volume.restrict D.interval) ∧
    (∫ u in D.interval, conditionedExtendedKernel D rate x t u t u) = (n : ℝ) := by
  have hpair := integral_forward_mul_dual D rate x hD hx hH t ht
  have hint (i : Fin n) : Integrable
      (fun u => dualColumn D rate x t i u * forwardColumn D.p x t i u)
      (volume.restrict D.interval) := by
    simpa only [mul_comm] using (hpair i i).1
  refine ⟨?_, ?_⟩
  · simp_rw [conditionedExtendedKernel_equalTime_eq_sum_dual]
    exact integrable_finsetSum _ (fun i _ => hint i)
  · simp_rw [conditionedExtendedKernel_equalTime_eq_sum_dual]
    rw [integral_finsetSum _ (fun i _ => hint i)]
    have heach (i : Fin n) : (∫ u in D.interval,
        dualColumn D rate x t i u * forwardColumn D.p x t i u) = 1 := by
      simpa [mul_comm] using (hpair i i).2
    simp only [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

end MatrixBMDrift.AppendixB
