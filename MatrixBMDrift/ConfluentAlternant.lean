module

public import MatrixBMDrift.Bessel
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Nat.Choose.Cast

/-!
# Common row factors in a confluent alternant

Inside each block of equal nodes the normalized product rule acts on the
jets by a triangular matrix with the value of the common factor on its
diagonal.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace MatrixBMDrift

theorem dividedDerivative_mul {r : ℕ} {f g : ℝ → ℝ} {z : ℝ}
    (hf : ContDiffAt ℝ r f z) (hg : ContDiffAt ℝ r g z) :
    dividedDerivative r (fun y => f y * g y) z =
      ∑ a ∈ Finset.range (r + 1),
        dividedDerivative a f z * dividedDerivative (r - a) g z := by
  rw [dividedDerivative, iteratedDeriv_fun_mul hf hg, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
  rw [Nat.cast_choose ℝ ha']
  simp only [dividedDerivative]
  have hr : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have h₁ : (a.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
  have h₂ : ((r - a).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (r - a)
  field_simp

private noncomputable def equalBlockStart {n : ℕ} (x : Row n) (i : Fin n) : Fin n := by
  classical
  exact (Finset.univ.filter fun j => x j = x i).min' ⟨i, by simp⟩

private theorem equalBlockStart_mem {n : ℕ} (x : Row n) (i : Fin n) :
    x (equalBlockStart x i) = x i := by
  classical
  unfold equalBlockStart
  exact (Finset.mem_filter.mp
    (Finset.min'_mem (Finset.univ.filter fun j : Fin n => x j = x i) _)).2

private theorem equalBlockStart_le_of_eq {n : ℕ} {x : Row n} {i j : Fin n}
    (h : x j = x i) : equalBlockStart x i ≤ j := by
  classical
  unfold equalBlockStart
  exact Finset.min'_le (Finset.univ.filter fun k : Fin n => x k = x i) j
    (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)

private theorem equalBlockStart_eq_of_eq {n : ℕ} {x : Row n} {i j : Fin n}
    (h : x j = x i) : equalBlockStart x j = equalBlockStart x i := by
  classical
  unfold equalBlockStart
  simp only [h]

private theorem mem_equalBlock_iff {n : ℕ} {x : Row n} (hx : Monotone x) {i j : Fin n}
    (hj : j ≤ i) : x j = x i ↔ equalBlockStart x i ≤ j := by
  refine ⟨equalBlockStart_le_of_eq, fun h => ?_⟩
  exact le_antisymm (hx hj) (equalBlockStart_mem x i ▸ hx h)

private theorem confluenceOrder_eq_sub_blockStart {n : ℕ} {x : Row n} (hx : Monotone x)
    (i : Fin n) : confluenceOrder x i = i.val - (equalBlockStart x i).val := by
  classical
  unfold confluenceOrder
  have hb : (Finset.univ.filter fun j => j < i ∧ x j = x i) =
      Finset.Ico (equalBlockStart x i) i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    exact ⟨fun h => ⟨equalBlockStart_le_of_eq h.2, h.1⟩,
      fun h => ⟨h.2, (mem_equalBlock_iff hx h.2.le).2 h.1⟩⟩
  rw [hb, Fin.card_Ico]

private theorem sum_dividedDerivative_block {n : ℕ} {x : Row n}
    (hx : Monotone x) (i : Fin n) (f g : ℝ → ℝ) :
    (∑ k : Fin n, (if k ≤ i ∧ x k = x i then
      dividedDerivative (i.val - k.val) f (x i) *
        dividedDerivative (confluenceOrder x k) g (x k) else 0)) =
      ∑ a ∈ Finset.range (confluenceOrder x i + 1),
        dividedDerivative a f (x i) * dividedDerivative (confluenceOrder x i - a) g (x i) := by
  classical
  let b := equalBlockStart x i
  have hbi : b ≤ i := equalBlockStart_le_of_eq (x := x) (i := i) rfl
  have horder (k : Fin n) := confluenceOrder_eq_sub_blockStart hx k
  have hmem (k : Fin n) : k ∈ Finset.Icc b i ↔ k ≤ i ∧ x k = x i := by
    rw [Finset.mem_Icc]
    exact ⟨fun h => ⟨h.2, (mem_equalBlock_iff hx h.2).2 h.1⟩,
      fun h => ⟨equalBlockStart_le_of_eq h.2, h.1⟩⟩
  simp_rw [← hmem]
  rw [← Finset.sum_filter]
  have H : (Finset.univ.filter fun k => k ∈ Finset.Icc b i) = Finset.Icc b i := by ext; simp
  rw [H]
  refine Finset.sum_bij (fun k _ => i.val - k.val) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
    rw [Finset.mem_range, horder]
    change i.val - k.val < i.val - b.val + 1
    exact Nat.lt_succ_iff.mpr (Nat.sub_le_sub_left (show b.val ≤ k.val from hk₁) _)
  · intro j hj k hk heq
    have hj' : j.val ≤ i.val := (Finset.mem_Icc.mp hj).2
    have hk' : k.val ≤ i.val := (Finset.mem_Icc.mp hk).2
    apply Fin.ext
    omega
  · intro a ha
    have ha' : a < i.val - b.val + 1 := by simpa only [Finset.mem_range, horder] using ha
    have hbi' : b.val ≤ i.val := hbi
    let k : Fin n := ⟨i.val - a, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
    refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · change b.val ≤ i.val - a
      omega
    · exact Nat.sub_le _ _
    · change i.val - (i.val - a) = a
      omega
  · intro k hk
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
    have hki : x k = x i := ((hmem k).1 hk).2
    have hbeg : equalBlockStart x k = b := equalBlockStart_eq_of_eq hki
    have hk₁' : b.val ≤ k.val := hk₁
    have hk₂' : k.val ≤ i.val := hk₂
    rw [hki, horder k, horder i, hbeg]
    congr 2
    change k.val - b.val = i.val - b.val - (i.val - k.val)
    omega

/-- A common smooth factor can be removed from a confluent determinant.
The exact factor is the product of its values, counted with multiplicity. -/
theorem det_dividedDerivative_mul {n : ℕ} {x : Row n} (hx : Monotone x)
    (f : ℝ → ℝ) (g : Fin n → ℝ → ℝ)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hg : ∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g j)) :
    (Matrix.of fun i (j : Fin n) =>
      dividedDerivative (confluenceOrder x i) (fun z => f z * g j z) (x i)).det =
      (∏ i, f (x i)) *
        (Matrix.of fun i (j : Fin n) => dividedDerivative (confluenceOrder x i) (g j) (x i)).det := by
  classical
  let A : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => dividedDerivative (confluenceOrder x i) (g j) (x i)
  let T : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k =>
    if k ≤ i ∧ x k = x i then dividedDerivative (i.val - k.val) f (x i) else 0
  have hT : T.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [T, not_le_of_gt hij]
  have hdet : T.det = ∏ i, f (x i) := by
    rw [Matrix.det_of_isLowerTriangular T hT]
    simp [T, dividedDerivative_zero]
  have hprod : (Matrix.of fun i (j : Fin n) =>
      dividedDerivative (confluenceOrder x i) (fun z => f z * g j z) (x i)) = T * A := by
    ext i j
    rw [Matrix.of_apply, Matrix.mul_apply, dividedDerivative_mul
      (hf.contDiffAt.of_le (by exact_mod_cast le_top))
      ((hg j).contDiffAt.of_le (by exact_mod_cast le_top))]
    simp only [T, A, Matrix.of_apply, ite_mul, zero_mul]
    exact (sum_dividedDerivative_block hx i f (g j)).symm
  rw [hprod, Matrix.det_mul, hdet]

end MatrixBMDrift
