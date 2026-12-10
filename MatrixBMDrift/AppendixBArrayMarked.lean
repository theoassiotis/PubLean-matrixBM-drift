module

public import MatrixBMDrift.AppendixBArrayAndreief
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Genuine finite Dirac marks in the continuous virtual-row contraction.
Scalar L¹ bounds for the unmarked measure automatically supply marked L¹;
the pairing update is an explicit finite sum of actual function values. -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators Classical
namespace MatrixBMDrift.AppendixB
open DetStructures.EynardMehta

/-- Actual positive scalar measure with finitely many unit Dirac marks. -/
def arrayMarkedScalarMeasure {ι : Type*} (μ : Measure ℝ) (S : Finset ι) (z : ι → ℝ) :
    Measure ℝ := μ+∑ j∈S,Measure.dirac (z j)

instance arrayMarkedScalarMeasure_sigmaFinite {ι : Type*} (μ : Measure ℝ) [SigmaFinite μ]
    (S : Finset ι) (z : ι → ℝ) : SigmaFinite (arrayMarkedScalarMeasure μ S z) := by
  have hfinite : IsFiniteMeasure (∑ j∈S,Measure.dirac (z j)) := by infer_instance
  unfold arrayMarkedScalarMeasure
  infer_instance

/-- Adding finitely many genuine observation marks creates no new scalar L¹
obligation for finite real-valued functions. -/
theorem integrable_arrayMarkedScalarMeasure {ι : Type*} (μ : Measure ℝ)
    (S : Finset ι) (z : ι → ℝ) (F : ℝ→ℝ) (hF : Integrable F μ) :
    Integrable F (arrayMarkedScalarMeasure μ S z) := by
  rw [arrayMarkedScalarMeasure,integrable_add_measure]
  refine ⟨hF,integrable_finsetSum_measure.mpr ?_⟩
  intro j hj
  exact integrable_dirac (by simp)

/-- Exact scalar integration against actual marks, rather than formal variables. -/
theorem integral_arrayMarkedScalarMeasure {ι : Type*} (μ : Measure ℝ)
    (S : Finset ι) (z : ι → ℝ) (F : ℝ→ℝ) (hF : Integrable F μ) :
    (∫ u,F u ∂arrayMarkedScalarMeasure μ S z) = (∫ u,F u ∂μ)+∑ j∈S,F (z j) := by
  have hi (j : ι) : Integrable F (Measure.dirac (z j)) := integrable_dirac (by simp)
  rw [arrayMarkedScalarMeasure,integral_add_measure hF (integrable_finsetSum_measure.mpr fun j _=>hi j),
    integral_finsetSum_measure fun j _=>hi j]
  simp only [integral_dirac]

/-- A complete single unequal-width marked contraction: the virtual row stays
literal, and every observation mark is a finite-rank update to the scalar pairing.
No marked-integrability or determinant-evaluation premise is inserted. -/
theorem integral_marked_virtual_andreief {ι : Type*} {n : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] (S : Finset ι) (z : ι → ℝ)
    (f : Fin n → ℝ → ℝ) (g : Fin (n+1) → ℝ → ℝ) (v : Fin (n+1) → ℝ)
    (hfg : ∀ i j, Integrable (fun u=>f i u*g j u) μ) :
    (∫ x : Fin n → ℝ, (Matrix.of (fun i j=>f i (x j))).det *
      (borderRow (Matrix.of (fun i j=>g j (x i))) v).det
      ∂Measure.pi (fun _ : Fin n=>arrayMarkedScalarMeasure μ S z)) =
      (n.factorial : ℝ)*(borderRow (Matrix.of (fun i j=>
        (∫ u,f i u*g j u ∂μ)+∑ a∈S,f i (z a)*g j (z a))) v).det := by
  rw [integral_virtual_andreief _ f g v
    (fun i j=>integrable_arrayMarkedScalarMeasure μ S z _ (hfg i j))]
  have hm : (Matrix.of (fun (i : Fin n) (j : Fin (n+1))=>
      ∫ u,f i u*g j u ∂arrayMarkedScalarMeasure μ S z)) =
      Matrix.of (fun (i : Fin n) (j : Fin (n+1))=>
        (∫ u,f i u*g j u ∂μ)+∑ a∈S,f i (z a)*g j (z a)) := by
    ext i j
    exact integral_arrayMarkedScalarMeasure μ S z _ (hfg i j)
  rw [hm]

end MatrixBMDrift.AppendixB
