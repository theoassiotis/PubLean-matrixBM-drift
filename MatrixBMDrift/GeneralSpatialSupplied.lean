module
public import MatrixBMDrift.GeneralSpatialDeterminantal
public import MatrixBMDrift.GeneralSpatialSpectralTerminal
/-! The general spatial adapter applied to the actual reflected Section-4
array with deterministic strict positive top start. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix InfiniteDyson
open scoped BigOperators ENNReal Classical
namespace MatrixBMDrift.AppendixB
namespace GeneralSpatialDiffusionData
variable {j : ℕ} {D : DiffusionFamily} {rate : Row (j+1)} (H : GeneralSpatialDiffusionData D rate)
include H

/-- The original Section-4 full-array evolution supplies the exact general
Gibbs transition law used by the spatial kernel. -/
theorem supplied_arrayLaw_eq
    {Ω : Type*} [MeasurableSpace Ω]
    (hYW : ∀ i, let b := wideDrift D.a D.b (D.eigenfunction (rate i))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z))
    (dualP : ℝ → Time → ℝ → ℝ → ℝ)
    (hdual : ∀ i, IsKilledDualDensity D.a (wideDrift D.a D.b (D.eigenfunction (rate i))) (dualP (rate i)))
    (P : Measure Ω) (X W LP UP : Time → Ω → HalfArray (j+1))
    (start : Chamber (j+1))
    (hInit : P.map (X 0) = gibbsLaw (by omega) D.a D.b D.eigenfunction rate (Measure.dirac start.val))
    (hRef : IsReflectedHalfArray P X W LP UP D.a (levelDrift D.a D.b D.eigenfunction rate)) :
    ∃ Q : MarkovSemigroup (Row (j+1)),
      HasInteriorDensity Q (generalConditionedDensity D.eigenfunction D.p rate) ∧
      ∀ t : Time, 0 < t → P.map (X t) = generalSpatialArrayLaw D rate t start := by
  letI := hRef.1
  have hSupp : (Measure.dirac start.val) (positiveChamber (j+1))ᶜ = 0 := by simp [start.property]
  obtain ⟨Q,_rows,_hMarkov,hQ,_hRows,hEvolution⟩ := section4General_supplied_array_law_of_rate
    (by omega) D H.interval H.smooth H.zero H.entrance rate H.strict H.nonnegative H.admissible
    hYW dualP hdual P X W LP UP hRef (Measure.dirac start.val) hSupp hInit
  refine ⟨Q,hQ,?_⟩
  intro t ht
  rw [hEvolution t,Measure.dirac_bind (Q.kernel t).measurable]
  unfold generalSpatialArrayLaw
  rw [H.topLaw_eq_kernel t ht start Q hQ]

/-- All-order spatial factorial formula for the actual general Section-4
array, retaining only the explicit local and terminal receiving products. -/
theorem expectedFactorialMeasure_supplied
    {Ω : Type*} [MeasurableSpace Ω]
    (hYW : ∀ i, let b := wideDrift D.a D.b (D.eigenfunction (rate i))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z))
    (dualP : ℝ → Time → ℝ → ℝ → ℝ)
    (hdual : ∀ i, IsKilledDualDensity D.a (wideDrift D.a D.b (D.eigenfunction (rate i))) (dualP (rate i)))
    (P : Measure Ω) (X W LP UP : Time → Ω → HalfArray (j+1))
    (start : Chamber (j+1))
    (hInit : P.map (X 0) = gibbsLaw (by omega) D.a D.b D.eigenfunction rate (Measure.dirac start.val))
    (hRef : IsReflectedHalfArray P X W LP UP D.a (levelDrift D.a D.b D.eigenfunction rate))
    (t : Time) (ht : 0 < t)
    (hg : ∀ k, Measurable (generalSpatialTerminalTest D rate t start k))
    (hlocal : GeneralSpatialLocalProducts (generalSpatialWeights D rate) j)
    (hterminal : GeneralSpatialTerminalProducts (generalSpatialWeights D rate) (generalSpatialTerminalTest D rate t start))
    (hG : (generalSpatialPairing (generalSpatialWeights D rate) j (generalSpatialTerminalTest D rate t start)).det ≠ 0)
    (k : ℕ) :
    let J := arrayLevelMarks (j+1)
    let K := generalDiffusionSpatialMarkedKernel D rate t start
    (∀ᵐ u ∂spaceTimeReference J k, 0 ≤ markedKernelDeterminant K u) ∧
    InfiniteDyson.expectedFactorialMeasure (arrayConfigurationLaw (P.map (X t)) (arrayLevelMarksEquiv (j+1))) J k =
      (spaceTimeReference J k).withDensity (fun u => ENNReal.ofReal (markedKernelDeterminant K u)) := by
  obtain ⟨Q,hQ,hLaw⟩ := H.supplied_arrayLaw_eq hYW dualP hdual P X W LP UP start hInit hRef
  dsimp only
  rw [hLaw t ht]
  exact H.expectedFactorialMeasure t ht start hg hlocal hterminal hG Q hQ k

/-- A literal finite ratio expansion of the physical virtual carries
supplies all absolute terminal products and moment invertibility. This
version isolates the outstanding general entrance-ratio analysis. -/
theorem expectedFactorialMeasure_of_ratioBasis
    (C : Matrix (Fin (j+1)) (Fin (j+1)) ℝ) (hTri : C.IsUpperTriangular) (hDiag : ∀ i, 0 < C i i)
    (hBasis : GeneralSpatialTerminalRatioBasis D rate C)
    (hlocal : GeneralSpatialLocalProducts (generalSpatialWeights D rate) j)
    (t : Time) (ht : 0 < t) (start : Chamber (j+1))
    (hg : ∀ k, Measurable (generalSpatialTerminalTest D rate t start k))
    (Q : MarkovSemigroup (Row (j+1)))
    (hQ : HasInteriorDensity Q (generalConditionedDensity D.eigenfunction D.p rate)) (k : ℕ) :
    let J := arrayLevelMarks (j+1)
    let K := generalDiffusionSpatialMarkedKernel D rate t start
    (∀ᵐ u ∂spaceTimeReference J k, 0 ≤ markedKernelDeterminant K u) ∧
    InfiniteDyson.expectedFactorialMeasure (arrayConfigurationLaw (generalSpatialArrayLaw D rate t start)
      (arrayLevelMarksEquiv (j+1))) J k =
      (spaceTimeReference J k).withDensity (fun u => ENNReal.ofReal (markedKernelDeterminant K u)) := by
  have h := H.terminalProducts_and_pairing_pos_of_ratioBasis C hTri hDiag hBasis hlocal t ht start
  exact H.expectedFactorialMeasure t ht start hg hlocal h.1 h.2.ne' Q hQ k

/-- The finite ratio certificate also applies directly to the actual reflected
array started from the deterministic-top Gibbs law. -/
theorem expectedFactorialMeasure_supplied_of_ratioBasis
    {Ω : Type*} [MeasurableSpace Ω]
    (hYW : ∀ i, let b := wideDrift D.a D.b (D.eigenfunction (rate i))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z))
    (dualP : ℝ → Time → ℝ → ℝ → ℝ)
    (hdual : ∀ i, IsKilledDualDensity D.a (wideDrift D.a D.b (D.eigenfunction (rate i))) (dualP (rate i)))
    (P : Measure Ω) (X W LP UP : Time → Ω → HalfArray (j+1))
    (start : Chamber (j+1))
    (hInit : P.map (X 0) = gibbsLaw (by omega) D.a D.b D.eigenfunction rate (Measure.dirac start.val))
    (hRef : IsReflectedHalfArray P X W LP UP D.a (levelDrift D.a D.b D.eigenfunction rate))
    (C : Matrix (Fin (j+1)) (Fin (j+1)) ℝ) (hTri : C.IsUpperTriangular) (hDiag : ∀ i, 0 < C i i)
    (hBasis : GeneralSpatialTerminalRatioBasis D rate C)
    (hlocal : GeneralSpatialLocalProducts (generalSpatialWeights D rate) j)
    (t : Time) (ht : 0 < t)
    (hg : ∀ k, Measurable (generalSpatialTerminalTest D rate t start k)) (k : ℕ) :
    let J := arrayLevelMarks (j+1)
    let K := generalDiffusionSpatialMarkedKernel D rate t start
    (∀ᵐ u ∂spaceTimeReference J k, 0 ≤ markedKernelDeterminant K u) ∧
    InfiniteDyson.expectedFactorialMeasure (arrayConfigurationLaw (P.map (X t))
      (arrayLevelMarksEquiv (j+1))) J k =
      (spaceTimeReference J k).withDensity (fun u => ENNReal.ofReal (markedKernelDeterminant K u)) := by
  have h := H.terminalProducts_and_pairing_pos_of_ratioBasis C hTri hDiag hBasis hlocal t ht start
  exact H.expectedFactorialMeasure_supplied hYW dualP hdual P X W LP UP start hInit hRef
    t ht hg hlocal h.1 h.2.ne' k

end GeneralSpatialDiffusionData
end MatrixBMDrift.AppendixB
