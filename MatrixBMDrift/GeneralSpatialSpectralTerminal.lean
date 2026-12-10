module
public import MatrixBMDrift.GeneralSpatialDiffusionData
/-! A finite ratio-basis certificate discharges the general spatial terminal
products and actual moment nondegeneracy by checked scalar spectral integrals. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory Matrix
open scoped BigOperators Classical
namespace MatrixBMDrift.AppendixB

/-- A terminal-only finite ratio expansion of the actual recursively
integrated physical birth columns, with their literal path signs removed. -/
def GeneralSpatialTerminalRatioBasis {j : ℕ} (D : DiffusionFamily) (rate : Row (j+1))
    (C : Matrix (Fin (j+1)) (Fin (j+1)) ℝ) : Prop :=
  ∀ (i : Fin (j+1)) y, 0 < y →
    (-1:ℝ)^(j-i.val) * generalSpatialCarry (generalSpatialWeights D rate) i (2*j) y =
      ∑ p, C i p * (D.eigenfunction (rate p) y / D.eigenfunction (rate (Fin.last j)) y)

private theorem generalSpatialPairing_apply (w : ℕ → ℝ → ℝ) (j : ℕ)
    (g : Fin (j+1) → ℝ → ℝ) (i k : Fin (j+1)) :
    generalSpatialPairing w j g i k = ∫ y, (-1:ℝ)^(j-i.val) *
      (generalSpatialCarry w i (2*j) y * g k y) ∂besqSpatialVolume := by
  change (besqSpatialSign (besqSpatialBirth i) * besqSpatialSign (Fin.last (2*j))) *
    (∫ y, generalSpatialCarry w i (2*j) y * g k y ∂besqSpatialVolume) = _
  have hi : 2*i.val/2=i.val := by omega
  have hj : 2*j/2=j := by omega
  have hs : (-1:ℝ)^i.val * (-1)^j = (-1)^(j-i.val) := by
    have he : j=i.val+(j-i.val) := by omega
    rw [show (-1:ℝ)^j = (-1)^i.val * (-1)^(j-i.val) by rw [← pow_add,← he],
      ← mul_assoc,← mul_pow]
    norm_num
  simp only [besqSpatialSign,besqSpatialBirth,Fin.val_last,hi,hj,hs]
  exact (integral_const_mul _ _).symm

namespace GeneralSpatialDiffusionData
variable {j : ℕ} {D : DiffusionFamily} {rate : Row (j+1)} (H : GeneralSpatialDiffusionData D rate)
include H

/-- The only basis hypothesis here is the explicit finite scalar expansion;
all integrability and the actual nonzero moment determinant are conclusions. -/
theorem terminalProducts_and_pairing_pos_of_ratioBasis
    (C : Matrix (Fin (j+1)) (Fin (j+1)) ℝ) (hTri : C.IsUpperTriangular) (hDiag : ∀ i, 0 < C i i)
    (hBasis : GeneralSpatialTerminalRatioBasis D rate C)
    (hlocal : GeneralSpatialLocalProducts (generalSpatialWeights D rate) j)
    (t : Time) (ht : 0 < t) (start : Chamber (j+1)) :
    GeneralSpatialTerminalProducts (generalSpatialWeights D rate) (generalSpatialTerminalTest D rate t start) ∧
    0 < (generalSpatialPairing (generalSpatialWeights D rate) j (generalSpatialTerminalTest D rate t start)).det := by
  let w := generalSpatialWeights D rate
  let g := generalSpatialTerminalTest D rate t start
  let M : Matrix (Fin (j+1)) (Fin (j+1)) ℝ := Matrix.of fun p k =>
    Real.exp (rate p*(t:ℝ)) * D.eigenfunction (rate p) (start.val k)
  have hPair (p k : Fin (j+1)) := generalSpatial_ratio_terminal_pair H t ht start p k
  have he (i k : Fin (j+1)) (y : ℝ) (hy : 0 < y) :
      (-1:ℝ)^(j-i.val) * (generalSpatialCarry w i (2*j) y * g k y) =
        ∑ p, C i p * ((D.eigenfunction (rate p) y / D.eigenfunction (rate (Fin.last j)) y) * g k y) := by
    rw [← mul_assoc,hBasis i y hy,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)
  have hI (i k p : Fin (j+1)) := (hPair p k).1.const_mul (C i p)
  have hSigned (i k : Fin (j+1)) : Integrable (fun y => (-1:ℝ)^(j-i.val) *
      (generalSpatialCarry w i (2*j) y * g k y)) besqSpatialVolume := by
    apply (integrable_finsetSum Finset.univ (fun p _ => hI i k p)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact (he i k y hy).symm
  constructor
  · intro i k
    apply (hSigned i k).abs.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hc : 0 < generalSpatialCarry w i (2*j) y := by
      change 0 < generalSpatialCarryFrom w (2*i.val) (2*j-2*i.val) y
      exact generalSpatialCarryFrom_pos w H.weights_positive (hlocal i) _ le_rfl hy
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_mul,abs_of_pos hc]
  · have hG : generalSpatialPairing w j g = C*M := by
      ext i k
      rw [generalSpatialPairing_apply]
      rw [show (∫ y, (-1:ℝ)^(j-i.val) * (generalSpatialCarry w i (2*j) y * g k y)
          ∂besqSpatialVolume) = ∫ y, ∑ p, C i p *
          ((D.eigenfunction (rate p) y / D.eigenfunction (rate (Fin.last j)) y) * g k y)
          ∂besqSpatialVolume from integral_congr_ae
            ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => he i k y hy)]
      rw [integral_finsetSum _ (fun p _ => hI i k p),Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro p _
      rw [integral_const_mul,(hPair p k).2]
      rfl
    rw [hG,Matrix.det_mul,Matrix.det_of_isUpperTriangular hTri]
    exact mul_pos (Finset.prod_pos fun i _ => hDiag i) (generalSpatial_spectralMoment_det_pos H t start)

end GeneralSpatialDiffusionData
end MatrixBMDrift.AppendixB
