module

public import MatrixBMDrift.BesqSection4KMDensity
public import MatrixBMDrift.BesqDualSpectral
public import MatrixBMDrift.BesqInteriorConditioning
public import MatrixBMDrift.DualEigenfunction
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerWeightedDoobIntertwining

/-! Actual wide-BESQ unequal lower-weight eigenintegrals, using ordered
Andreief and the canonical killed-dual scalar spectral theorem. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift

/-- The literal unequal-width lower weight for the BESQ coefficients. -/
def wideBesqUnequalWeight {n : ℕ} (ν : ℝ) (rate : Row n) (θ : ℝ) : Row n → ℝ :=
  dualWeight (fun x => 2*x) (fun _ => 2*(ν+1)) (besselPhi ν) rate θ

/-- Existing fibre positivity and exact normalizers supply every static
premise for the actual unequal weighted Doob consumer. -/
theorem wideBesqUnequal_static_inputs {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row n) (hrate : orderedParametersBelow rate θ) :
    let bθ := wideDrift (fun x => 2*x) (fun _ => 2*(ν+1)) (besselPhi ν θ)
    let L := physicalWeightedFibreKernel isOpen_Ioi (isClosed_unequalInterlacing n)
      (actualPhysicalDualSpeed (Ioi 0) (fun x => 2*x) bθ 1 1)
    let h := fun x : interiorStrictChamber (Ioi 0) n =>
      ENNReal.ofReal (wideBesqUnequalWeight ν rate θ x.val)
    Measurable h ∧ (∀ x, 0 < h x ∧ h x < ∞) ∧
      ∀ y, 0 < kernelNormalizer L (h ∘ liveYProjection) y ∧
        kernelNormalizer L (h ∘ liveYProjection) y < ∞ := by
  obtain ⟨D,hI,ha,hb,hp,hψ,hD⟩ := exists_besq_admissibleInteriorDiffusionFamily
    (2*(ν+1)) (by linarith)
  have hνeq : (2*(ν+1))/2-1 = ν := by ring
  rw [hνeq] at hp hψ
  have hE : EntranceZeroNaturalInfinity D.a D.b := by
    rw [ha,hb]
    exact entranceZeroNaturalInfinity_bessel hν
  have hs := upstreamUnequal_static_inputs hI hD.1 (hD.2 0 le_rfl) hE hrate
    (fun i => hD.2 (rate i) (hrate.2.2 i).1) (hD.2 θ hrate.1)
  simpa only [ha,hb,hψ,wideBesqUnequalWeight] using hs

/-- Ordered Andreief lifts the actual scalar killed-dual spectral identity
to the literal determinant weight, with real integrability included. -/
theorem wideBesqUnequal_ordered_spectral_integral {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row n) (hrate : orderedParametersBelow rate θ)
    (x : Row n) (hx : ∀ i, 0 < x i) {t : Time} (ht : 0 < t) :
    let p := wideBesqKilledDualDensity hν hrate.1
    let H := wideBesqUnequalWeight ν rate θ
    IntegrableOn (fun y => (Matrix.of fun i j : Fin n => p t (x i) (y j)).det * H y)
      (positiveChamber n) ∧
      (∫ y in positiveChamber n, (Matrix.of fun i j : Fin n => p t (x i) (y j)).det * H y) =
        Real.exp ((∑ i, (rate i - θ)) * (t : ℝ)) * H x := by
  let D := besqInteriorDiffusionFamily ν hν (fun _ _ => 0)
  have hs := dualWeight_ordered_spectral_integral D rate θ
    (wideBesqKilledDualDensity hν hrate.1) t x (fun i j =>
      wideBesqKilledDual_spectral_integral hν (hrate.2.2 j).1 (hrate.2.2 j).2 (hx i) ht)
  simpa only [D,besqInteriorDiffusionFamily,wideBesqUnequalWeight] using hs

/-- The actual killed dual KM kernel has the exact all-time nonnegative
lower-weight eigenintegral needed by both normalized unequal consumers. -/
theorem wideBesqUnequal_KM_eigenintegral {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row n) (hrate : orderedParametersBelow rate θ) (t : Time)
    (x : interiorStrictChamber (Ioi 0) n) :
    (∫⁻ y, ENNReal.ofReal (wideBesqUnequalWeight ν rate θ y.val)
      ∂actualFellerKMKernel (wideBesqDualFamily hν hrate.1) (wideBesqDual_regularOn hν hrate.1)
        constructedScalarFiltration_null_initial zero_lt_one (by norm_num : (0 : ℝ) < 1/2) t x) =
      fellerDoobEigenvalue (∑ i, (rate i - θ)) t *
        ENNReal.ofReal (wideBesqUnequalWeight ν rate θ x.val) := by
  obtain ⟨hh,hPos,hNorm⟩ := wideBesqUnequal_static_inputs hν rate hrate
  by_cases ht : 0 < t
  · exact actualFellerKMKernel_lintegral_of_ordered_spectral
      (wideBesqDualFamily hν hrate.1) (wideBesqDual_regularOn hν hrate.1)
      zero_lt_one (by norm_num : (0 : ℝ) < 1/2) ht x (wideBesqUnequalWeight ν rate θ) hh
      (fun y hy => (ENNReal.ofReal_pos.mp (hPos ⟨y,by
        rw [← positiveChamber_eq_interiorStrictChamber]
        exact hy⟩).1).le)
      _ (Real.exp_pos _).le
      (wideBesqUnequal_ordered_spectral_integral hν rate hrate x.val x.property.2 ht)
  · have hz : t = 0 := le_antisymm (not_lt.mp ht) bot_le
    subst t
    rw [actualFellerKMKernel_zero,Kernel.id_apply,lintegral_dirac' _ hh]
    simp [fellerDoobEigenvalue]

end MatrixBMDrift
