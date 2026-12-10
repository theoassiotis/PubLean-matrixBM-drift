module

public import InfiniteDyson.FiniteDysonFullGridDensity
public import InfiniteDyson.FiniteGaussianContourDual

/-! The exact finite Gaussian ordered-grid factorial-slice contract. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal BigOperators Classical
namespace InfiniteDyson

/-- The actual mixed-time finite Gaussian correlation determinant. -/
def finiteGaussianSliceDet {n m r : ℕ} (a : Fin n → ℝ) (t : Fin m → Time)
    (ℓ : Fin r → Fin m) (z : Fin r → ℝ) : ℂ :=
  Matrix.det (Matrix.of fun i j => finiteGaussianHeatDualKernel a (t (ℓ i)) (z i)
    (t (ℓ j)) (z j))

/-- Exact ordered-grid factorial slices. The full-row density uses elapsed
variances; the correlation kernel uses absolute observation times. Explicit
integrability prevents totalized Bochner integrals from weakening the input. -/
def FiniteGaussianFactorialSliceInput : Prop :=
  ∀ {n m : ℕ} (a : Fin n → ℝ), StrictMono a →
  ∀ (t : Fin m → Time), StrictMono t → (∀ k, 0 < t k) →
  ∀ (r : ℕ) (ℓ : Fin r → Fin m),
    (∀ z, (finiteGaussianSliceDet a t ℓ z).im = 0 ∧
      0 ≤ (finiteGaussianSliceDet a t ℓ z).re) ∧
    Integrable (fun z => (finiteGaussianSliceDet a t ℓ z).re) ∧
    ∀ (g : (Fin r → ℝ) → ℝ), Measurable g →
      (∃ C : ℝ, ∀ z, ‖g z‖ ≤ C) →
      (∫ z, g z * (finiteGaussianSliceDet a t ℓ z).re) =
        ∫ y : Fin m → Fin n → ℝ,
          finiteGaussianFullGridDensity a (finiteGridElapsed t) y *
            ∑ e : Fin r ↪ Fin m × Fin n,
              if ∀ i, (e i).1 = ℓ i then g (fun i => y (e i).1 (e i).2) else 0


end InfiniteDyson
