module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fin.Rev
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.WithDensity
public import MatrixBMDrift.Bessel

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder ENNReal NNReal Matrix

namespace MatrixBMDrift

abbrev CMatrix (k n : ℕ) := Matrix (Fin k) (Fin n) ℂ
abbrev PSDMatrix (n : ℕ) := {X : CMatrix n n // X.PosSemidef}

def gram {k n : ℕ} (A : CMatrix k n) : PSDMatrix n :=
  ⟨Aᴴ * A, Matrix.posSemidef_conjTranspose_mul_self A⟩

/-- Mathlib's antitone spectral indexing, reversed to match the paper. -/
noncomputable def ascendingEigenvalues {n : ℕ} (X : PSDMatrix n) : ClosedChamber n :=
  ⟨fun i => X.2.1.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i.rev), by
    constructor
    · intro i
      let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
        Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
      obtain ⟨j, hj⟩ := e.symm.surjective (Fin.cast (Fintype.card_fin n).symm i.rev)
      have hj' := X.2.eigenvalues_nonneg j
      change 0 ≤ X.2.1.eigenvalues₀ (e.symm j) at hj'
      simpa only [hj] using hj'
    · intro i j hij
      exact X.2.1.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)⟩

noncomputable def complexCoordinates {k n : ℕ}
    (x : ((Fin k × Fin n) × Bool) → ℝ) : CMatrix k n :=
  Matrix.of fun i j => ⟨x ((i, j), false), x ((i, j), true)⟩

def realCoordinate {k n : ℕ} (A : CMatrix k n) (i : (Fin k × Fin n) × Bool) : ℝ :=
  if i.2 then (A i.1.1 i.1.2).im else (A i.1.1 i.1.2).re

noncomputable def matrixGaussian (k n : ℕ) (t : Time) : Measure (CMatrix k n) :=
  Measure.map complexCoordinates
    (Measure.pi (fun _ : (Fin k × Fin n) × Bool => gaussianReal 0 t))

/-- Every real and imaginary coordinate has variance `t`, and the coordinate
paths are independent. -/
def IsComplexMatrixBrownian {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    (P : Measure Ω) (B : Time → Ω → CMatrix k n) : Prop :=
  IsProbabilityMeasure P ∧ (∀ t, Measurable (B t)) ∧
    (∀ i, IsBrownianReal (fun t ω => realCoordinate (B t ω) i) P) ∧
    iIndepFun (fun i ω t => realCoordinate (B t ω) i) P

noncomputable def driftEnergy {k n : ℕ} (M : CMatrix k n) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (M i j)

theorem ofReal_driftEnergy {k n : ℕ} (M : CMatrix k n) :
    ((driftEnergy M : ℝ) : ℂ) = (Mᴴ * M).trace := by
  simp only [driftEnergy, Complex.ofReal_sum, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
  exact Finset.sum_comm

noncomputable def driftedGram {Ω : Type*} {k n : ℕ}
    (B : Time → Ω → CMatrix k n) (M : CMatrix k n) (t : Time) (ω : Ω) :
    PSDMatrix n :=
  gram (B t ω + (t : ℝ) • M)

noncomputable def matrixBesselH {k n : ℕ} (M : CMatrix k n) (X : PSDMatrix n) : ℝ :=
  let Y : PSDMatrix k := ⟨M * X.val * Mᴴ, X.2.mul_mul_conjTranspose_same M⟩
  singleAlternant (fun j : Fin k => matrixBesselColumn j.val) (ascendingEigenvalues Y).val

/-- Theorem 1.1 and Remark 1.2. Includes the time-zero state and specifies the
density even when the starting spectrum has repeated or zero coordinates. -/
def theorem11Statement (k n : ℕ) {Ω : Type*} [MeasurableSpace Ω] : Prop :=
  n ≤ k → ∀ (P : Measure Ω) (B : Time → Ω → CMatrix k n) (M : CMatrix k n),
    IsComplexMatrixBrownian P B →
      let X := fun t ω => ascendingEigenvalues (driftedGram B M t ω)
      let μ := ascendingEigenvalues (gram M)
      ∃ Q : MarkovSemigroup (ClosedChamber n),
        HasMarkovLaw P X Q ∧
        (∀ᵐ ω ∂P, (X 0 ω).val = 0) ∧
        (∀ᵐ ω ∂P, ∀ t : Time, 0 < t → (X t ω).val ∈ positiveChamber n) ∧
        ∀ (t : Time), 0 < t → ∀ x : ClosedChamber n,
          HasDensityOn (Measure.map Subtype.val (Q.kernel t x)) volume (positiveChamber n)
              (driftSpectralDensity ((k - n : ℕ) : ℝ) μ.val t x.val)

/-- Proposition 2.1 and equation (6). The central kernel is characterized by
pushing a Gaussian matrix increment through the Gram map. -/
def proposition21Statement (k n : ℕ) {Ω : Type*} [MeasurableSpace Ω] : Prop :=
  n ≤ k → ∀ (P : Measure Ω) (B : Time → Ω → CMatrix k n) (M : CMatrix k n),
    IsComplexMatrixBrownian P B →
      ∃ L Q : MarkovSemigroup (PSDMatrix n),
        (∀ (t : Time) (A : CMatrix k n),
          L.kernel t (gram A) = Measure.map (fun Z => gram (A + Z)) (matrixGaussian k n t)) ∧
        HasMarkovLaw P (driftedGram B M) Q ∧
        (∀ᵐ ω ∂P, (driftedGram B M 0 ω).val = 0) ∧
        (∀ᵐ ω ∂P, ∀ t : Time, 0 < t → (driftedGram B M t ω).val.PosDef) ∧
        (∀ X, 0 < matrixBesselH M X) ∧
        ∀ (t : Time) (X : PSDMatrix n),
          Q.kernel t X =
            (L.kernel t X).withDensity
              (fun Y => ENNReal.ofReal
                (Real.exp (-driftEnergy M * (t : ℝ) / 2) *
                  (matrixBesselH M Y / matrixBesselH M X)))

end MatrixBMDrift
