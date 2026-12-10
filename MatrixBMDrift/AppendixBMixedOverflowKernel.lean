module
public import MatrixBMDrift.AppendixBMixedOverflow
public import MatrixBMDrift.AppendixBDeterminantalKernel

/-! # Overfull-mark vanishing for the literal conditioned extended kernel -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped BigOperators
namespace MatrixBMDrift.AppendixB

/-- More than `n` tuple entries at one mark force the literal conditioned
extended-kernel determinant to vanish. The marking times need only be monotone;
no admissibility, distinctness, positivity or inverse-pairing hypothesis enters
this finite algebraic identity. -/
theorem det_conditionedExtendedKernel_eq_zero_of_mark_overflow
    {J : Type*} [LinearOrder J] {n k : ℕ} (D : DiffusionFamily) (rate x : Row n)
    (mark : Fin k → J) (time : J → Time) (htime : Monotone time)
    (y : Fin k → ℝ) (a : J)
    (hover : n < (Finset.univ.filter (fun i => mark i = a)).card) :
    (Matrix.of fun i j => conditionedExtendedKernel D rate x
      (time (mark i)) (y i) (time (mark j)) (y j)).det = 0 := by
  classical
  let L : Matrix (Fin k) (Fin n) ℝ := fun i l =>
    backwardColumn D.eigenfunction rate (time (mark i)) l (y i)
  let U : Matrix (Fin n) (Fin k) ℝ := fun l j =>
    ∑ r : Fin n, (initialPairingMatrix D.eigenfunction rate x)⁻¹ l r *
      forwardColumn D.p x (time (mark j)) r (y j)
  let T : Matrix (Fin k) (Fin k) ℝ := fun i j =>
    if time (mark i) < time (mark j) then
      D.p (time (mark j)-time (mark i)) (y i) (y j) else 0
  have hT : ∀ i j, ¬ mark i < mark j → T i j = 0 := by
    intro i j hij
    exact ite_eq_right (not_lt_of_ge (htime (le_of_not_gt hij)))
  have heq : (Matrix.of fun i j => conditionedExtendedKernel D rate x
      (time (mark i)) (y i) (time (mark j)) (y j)) = L*U-T := by
    ext i j
    change -T i j + (∑ l : Fin n, ∑ r : Fin n,
      backwardColumn D.eigenfunction rate (time (mark i)) l (y i) *
        (initialPairingMatrix D.eigenfunction rate x)⁻¹ l r *
          forwardColumn D.p x (time (mark j)) r (y j)) =
      (∑ l : Fin n, L i l*U l j)-T i j
    have hs : (∑ l : Fin n, ∑ r : Fin n,
        backwardColumn D.eigenfunction rate (time (mark i)) l (y i) *
          (initialPairingMatrix D.eigenfunction rate x)⁻¹ l r *
            forwardColumn D.p x (time (mark j)) r (y j)) =
        ∑ l : Fin n, L i l*U l j := by
      dsimp only [L,U]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [hs]
    ring
  rw [heq]
  exact det_mul_sub_causal_eq_zero_of_overflow mark L U T hT a (by simpa using hover)

/-- Time itself can be the mark, with no extra conversion or order premise. -/
theorem det_conditionedExtendedKernel_eq_zero_of_time_overflow
    {n k : ℕ} (D : DiffusionFamily) (rate x : Row n)
    (time : Fin k → Time) (y : Fin k → ℝ) (t : Time)
    (hover : n < (Finset.univ.filter (fun i => time i = t)).card) :
    (Matrix.of fun i j => conditionedExtendedKernel D rate x
      (time i) (y i) (time j) (y j)).det = 0 :=
  det_conditionedExtendedKernel_eq_zero_of_mark_overflow D rate x time id monotone_id y t hover

end MatrixBMDrift.AppendixB
