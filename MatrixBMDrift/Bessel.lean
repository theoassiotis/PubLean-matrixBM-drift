module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import MatrixBMDrift.KernelLaw

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal

namespace MatrixBMDrift

abbrev Row (n : ℕ) := Fin n → ℝ

def orderedIn (I : Set ℝ) (n : ℕ) : Set (Row n) :=
  {x | (∀ i, x i ∈ I) ∧ StrictMono x}

def positiveChamber (n : ℕ) : Set (Row n) :=
  orderedIn (Set.Ioi 0) n

def closedChamber (n : ℕ) : Set (Row n) :=
  {x | (∀ i, 0 ≤ x i) ∧ Monotone x}

abbrev Chamber (n : ℕ) := ↥(positiveChamber n)
abbrev ClosedChamber (n : ℕ) := ↥(closedChamber n)

/-- The entire power series representing `z^(-ν/2) I_ν(√z)` on `z > 0`. -/
noncomputable def besselSeries (ν z : ℝ) : ℝ :=
  ∑' m : ℕ,
    z ^ m / ((2 : ℝ) ^ (2 * (m : ℝ) + ν) * (m.factorial : ℝ) *
      Real.Gamma ((m : ℝ) + ν + 1))

noncomputable def besselPhi (ν rate x : ℝ) : ℝ :=
  besselSeries ν (2 * rate * x)

theorem besselPhi_zero (ν x : ℝ) :
    besselPhi ν 0 x = 1 / ((2 : ℝ) ^ ν * Real.Gamma (ν + 1)) := by
  unfold besselPhi besselSeries
  simp only [mul_zero, zero_mul]
  rw [tsum_eq_single 0]
  · simp
  · intro m hm
    simp [zero_pow hm]

/-- Equation (2) with its removable singularity at the starting point zero filled in. -/
noncomputable def besqDensity (ν : ℝ) (t : Time) (x y : ℝ) : ℝ :=
  (2 * (t : ℝ))⁻¹ * (y / (t : ℝ)) ^ ν *
    Real.exp (-(x + y) / (2 * (t : ℝ))) *
    besselSeries ν (x * y / (t : ℝ) ^ 2)

noncomputable def wideBesqDensity (ν rate : ℝ) (t : Time) (x y : ℝ) : ℝ :=
  Real.exp (-rate * (t : ℝ)) * (besselPhi ν rate y / besselPhi ν rate x) *
    besqDensity ν t x y

/-- The index within the block of coordinates equal to `x i`. -/
noncomputable def confluenceOrder {n : ℕ} (x : Row n) (i : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j => j < i ∧ x j = x i)).card

noncomputable def crossBlockVandermonde {n : ℕ} (x : Row n) : ℝ := by
  classical
  exact ∏ i, ∏ j, if i < j ∧ x i ≠ x j then x j - x i else 1

noncomputable def dividedDerivative (r : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv r f x / (r.factorial : ℝ)

theorem confluenceOrder_eq_zero_of_injective {n : ℕ} {x : Row n}
    (hx : Function.Injective x) (i : Fin n) : confluenceOrder x i = 0 := by
  classical
  unfold confluenceOrder
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨hlt, heq⟩ := (Finset.mem_filter.mp hj).2
  exact (ne_of_lt hlt) (hx heq)

theorem dividedDerivative_zero (f : ℝ → ℝ) (x : ℝ) :
    dividedDerivative 0 f x = f x := by
  simp [dividedDerivative, iteratedDeriv_zero]

/-- The determinant of a scalar kernel divided by both Vandermondes, with repeated
nodes evaluated by divided derivatives within each equal-coordinate block. -/
noncomputable def doubleAlternant {n : ℕ} (f : ℝ → ℝ → ℝ) (u x : Row n) : ℝ :=
  (Matrix.of fun (i j : Fin n) =>
      dividedDerivative (confluenceOrder u i)
        (fun a => dividedDerivative (confluenceOrder x j) (f a) (x j)) (u i)).det /
    (crossBlockVandermonde u * crossBlockVandermonde x)

/-- The central density (1) on the entire closed starting chamber for `t > 0`
and an interior endpoint. -/
noncomputable def centralSpectralDensity {n : ℕ} (ν : ℝ) (t : Time)
    (x y : Row n) : ℝ :=
  crossBlockVandermonde y *
    (Matrix.of fun (i j : Fin n) =>
      dividedDerivative (confluenceOrder x i) (fun z => besqDensity ν t z (y j)) (x i)).det /
    crossBlockVandermonde x

/-- Equation (3), written with confluent determinants for both the drift spectrum
and the initial spectrum. The target endpoint lies in the open chamber. -/
noncomputable def driftSpectralDensity {n : ℕ} (ν : ℝ) (μ : Row n)
    (t : Time) (x y : Row n) : ℝ :=
  Real.exp (-(∑ i, μ i) * (t : ℝ) / 2) *
    (doubleAlternant (fun a z => besselSeries ν (a * z)) μ y /
      doubleAlternant (fun a z => besselSeries ν (a * z)) μ x) *
    centralSpectralDensity ν t x y

theorem crossBlockVandermonde_pos {n : ℕ} {x : Row n} (hx : StrictMono x) :
    0 < crossBlockVandermonde x := by
  classical
  unfold crossBlockVandermonde
  refine Finset.prod_pos (fun i _ => Finset.prod_pos (fun j _ => ?_))
  split
  · rename_i h
    exact sub_pos.mpr (hx h.1)
  · exact zero_lt_one

theorem doubleAlternant_of_strictMono {n : ℕ} (f : ℝ → ℝ → ℝ) {u x : Row n}
    (hu : StrictMono u) (hx : StrictMono x) :
    doubleAlternant f u x =
      (Matrix.of fun (i j : Fin n) => f (u i) (x j)).det /
        (crossBlockVandermonde u * crossBlockVandermonde x) := by
  simp [doubleAlternant, confluenceOrder_eq_zero_of_injective hu.injective,
    confluenceOrder_eq_zero_of_injective hx.injective, dividedDerivative_zero]

theorem centralSpectralDensity_of_strictMono {n : ℕ} (ν : ℝ) (t : Time)
    {x : Row n} (hx : StrictMono x) (y : Row n) :
    centralSpectralDensity ν t x y =
      crossBlockVandermonde y *
        (Matrix.of fun (i j : Fin n) => besqDensity ν t (x i) (y j)).det /
        crossBlockVandermonde x := by
  simp [centralSpectralDensity, confluenceOrder_eq_zero_of_injective hx.injective,
    dividedDerivative_zero]

/-- The density on distinct nodes is the determinant ratio in equation (3). -/
theorem driftSpectralDensity_of_strictMono {n : ℕ} (ν : ℝ) (t : Time) {μ x y : Row n}
    (hμ : StrictMono μ) (hx : StrictMono x) (hy : StrictMono y)
    (hdet : (Matrix.of fun (i j : Fin n) => besselPhi ν (μ i / 2) (x j)).det ≠ 0) :
    driftSpectralDensity ν μ t x y =
      Real.exp (-(∑ i, μ i) * (t : ℝ) / 2) *
        ((Matrix.of fun (i j : Fin n) => besselPhi ν (μ i / 2) (y j)).det /
          (Matrix.of fun (i j : Fin n) => besselPhi ν (μ i / 2) (x j)).det) *
        (Matrix.of fun (i j : Fin n) => besqDensity ν t (x i) (y j)).det := by
  have hφ (a z : ℝ) : besselSeries ν (a * z) = besselPhi ν (a / 2) z := by
    unfold besselPhi
    congr 1
    ring
  rw [driftSpectralDensity, doubleAlternant_of_strictMono _ hμ hy,
    doubleAlternant_of_strictMono _ hμ hx, centralSpectralDensity_of_strictMono ν t hx y]
  simp only [hφ]
  field_simp [(crossBlockVandermonde_pos hμ).ne', (crossBlockVandermonde_pos hx).ne',
    (crossBlockVandermonde_pos hy).ne', hdet]

/-- A zero-based column of the single-unitary determinant in Proposition 2.1. -/
noncomputable def matrixBesselColumn (j : ℕ) (x : ℝ) : ℝ :=
  x ^ j * besselSeries (j : ℝ) x

noncomputable def singleAlternant {n : ℕ} (f : Fin n → ℝ → ℝ) (x : Row n) : ℝ :=
  (Matrix.of fun (i j : Fin n) =>
      dividedDerivative (confluenceOrder x i) (f j) (x i)).det /
    crossBlockVandermonde x

end MatrixBMDrift
