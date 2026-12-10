module

public import MatrixBMDrift.GeneralSpatialSupplied
public import MatrixBMDrift.GeneralSpatialForwardBasis

/-! The general Section-4 strict-start spatial factorial formula, with all
local integrability, terminal absolute products, and moment nondegeneracy
proved from the original admissibility and entrance hypotheses. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix InfiniteDyson
open scoped BigOperators ENNReal Classical
namespace MatrixBMDrift.AppendixB
namespace GeneralSpatialDiffusionData
variable {j : ℕ} {D : DiffusionFamily} {rate : Row (j+1)} (H : GeneralSpatialDiffusionData D rate)
include H

/-- Absolute terminal integrability and strict positivity of the actual
moment determinant, without receiving analytic premises. -/
theorem terminalProducts_and_pairing_pos
    (t : Time) (ht : 0<t) (start : Chamber (j+1)) :
    GeneralSpatialTerminalProducts (generalSpatialWeights D rate) (generalSpatialTerminalTest D rate t start) ∧
    0 < (generalSpatialPairing (generalSpatialWeights D rate) j (generalSpatialTerminalTest D rate t start)).det := by
  obtain ⟨C,hTri,hDiag,hBasis⟩ := H.terminalRatioBasis_exists
  exact H.terminalProducts_and_pairing_pos_of_ratioBasis C hTri hDiag hBasis H.localProducts t ht start

/-- All orders for the exact Gibbs-evolved law from a deterministic strict
positive top row. Only the literal density representative's measurability
is explicit, since the original density hypotheses specify it almost everywhere. -/
theorem expectedFactorialMeasure_strictStart
    (t : Time) (ht : 0<t) (start : Chamber (j+1))
    (hg : ∀ k, Measurable (generalSpatialTerminalTest D rate t start k))
    (Q : MarkovSemigroup (Row (j+1)))
    (hQ : HasInteriorDensity Q (generalConditionedDensity D.eigenfunction D.p rate)) (k : ℕ) :
    let J := arrayLevelMarks (j+1)
    let K := generalDiffusionSpatialMarkedKernel D rate t start
    (∀ᵐ u ∂spaceTimeReference J k, 0 ≤ markedKernelDeterminant K u) ∧
    InfiniteDyson.expectedFactorialMeasure (arrayConfigurationLaw (generalSpatialArrayLaw D rate t start)
      (arrayLevelMarksEquiv (j+1))) J k =
      (spaceTimeReference J k).withDensity (fun u => ENNReal.ofReal (markedKernelDeterminant K u)) := by
  have h := H.terminalProducts_and_pairing_pos t ht start
  exact H.expectedFactorialMeasure t ht start hg H.localProducts h.1 h.2.ne' Q hQ k

/-- All orders for the actual general Section-4 reflected array started
from the deterministic-top Gibbs law. -/
theorem expectedFactorialMeasure_strictStart_supplied
    {Ω : Type*} [MeasurableSpace Ω]
    (hYW : ∀ i, let b := wideDrift D.a D.b (D.eigenfunction (rate i))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z))
    (dualP : ℝ → Time → ℝ → ℝ → ℝ)
    (hdual : ∀ i, IsKilledDualDensity D.a (wideDrift D.a D.b (D.eigenfunction (rate i))) (dualP (rate i)))
    (P : Measure Ω) (X W LP UP : Time → Ω → HalfArray (j+1))
    (start : Chamber (j+1))
    (hInit : P.map (X 0) = gibbsLaw (by omega) D.a D.b D.eigenfunction rate (Measure.dirac start.val))
    (hRef : IsReflectedHalfArray P X W LP UP D.a (levelDrift D.a D.b D.eigenfunction rate))
    (t : Time) (ht : 0<t)
    (hg : ∀ k, Measurable (generalSpatialTerminalTest D rate t start k)) (k : ℕ) :
    let J := arrayLevelMarks (j+1)
    let K := generalDiffusionSpatialMarkedKernel D rate t start
    (∀ᵐ u ∂spaceTimeReference J k, 0 ≤ markedKernelDeterminant K u) ∧
    InfiniteDyson.expectedFactorialMeasure (arrayConfigurationLaw (P.map (X t))
      (arrayLevelMarksEquiv (j+1))) J k =
      (spaceTimeReference J k).withDensity (fun u => ENNReal.ofReal (markedKernelDeterminant K u)) := by
  have h := H.terminalProducts_and_pairing_pos t ht start
  exact H.expectedFactorialMeasure_supplied hYW dualP hdual P X W LP UP start hInit hRef
    t ht hg H.localProducts h.1 h.2.ne' k

end GeneralSpatialDiffusionData
end MatrixBMDrift.AppendixB
