module

public import MatrixBMDrift.AppendixBBesqSpatialKernelBlocks
public import MatrixBMDrift.BesqInteriorConditioning

/-! Literal positive strict-start terminal tests for the fixed-time BESQ
spatial ensemble. Scalar eigenfunction convolutions supply every moment;
strict Bessel determinant positivity supplies invertibility. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Matrix
open scoped BigOperators
namespace MatrixBMDrift.AppendixB

/-- The terminal test at a positive scalar starting position. -/
def besqStrictStartTerminalScalar (ν θ : ℝ) (t : Time) (z y : ℝ) : ℝ :=
  besqDensity ν t z y * besselPhi ν θ y

/-- The scalar spectral identity with actual real L1. -/
theorem besqStrictStart_scalar_spectral {ν r z : ℝ} (hν : 0 ≤ ν) (hr : 0 ≤ r)
    (hz : 0 < z) (t : Time) (ht : 0 < t) :
    IntegrableOn (fun y => besqDensity ν t z y * besselPhi ν r y) (Ioi (0:ℝ)) ∧
    (∫ y in Ioi (0:ℝ), besqDensity ν t z y * besselPhi ν r y) =
      Real.exp (r*(t:ℝ)) * besselPhi ν r z := by
  obtain ⟨D,hI,_ha,_hb,hp,hψ,hD⟩ :=
    exists_besq_admissibleInteriorDiffusionFamily (2*(ν+1)) (by linarith)
  have he : 2*(ν+1)/2-1 = ν := by ring
  rw [he] at hp hψ
  have H := (hD.2 r hr).scalar_spectral_integral (x := z) (hI.symm ▸ hz) ht
  simpa only [hI,hp,hψ,IntegrableOn] using H

/-- One ratio column against the actual transition test. -/
theorem besqStrictStartTerminal_ratio_pair {ν r θ z : ℝ} (hν : 0 ≤ ν)
    (hr : 0 ≤ r) (hθ : 0 ≤ θ) (hz : 0 < z) (t : Time) (ht : 0 < t) :
    IntegrableOn (fun y => besqArrayRatio ν r θ y * besqStrictStartTerminalScalar ν θ t z y)
      (Ioi (0:ℝ)) ∧
    (∫ y in Ioi (0:ℝ), besqArrayRatio ν r θ y * besqStrictStartTerminalScalar ν θ t z y) =
      Real.exp (r*(t:ℝ)) * besselPhi ν r z := by
  have he (y : ℝ) (hy : y ∈ Ioi (0:ℝ)) :
      besqArrayRatio ν r θ y * besqStrictStartTerminalScalar ν θ t z y =
        besqDensity ν t z y * besselPhi ν r y := by
    unfold besqArrayRatio besqStrictStartTerminalScalar
    field_simp [(besselPhi_pos hν hθ hy.le).ne']
  have H := besqStrictStart_scalar_spectral hν hr hz t ht
  exact ⟨H.1.congr ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => (he y hy).symm),
    (setIntegral_congr_fun measurableSet_Ioi he).trans H.2⟩

/-- The strict-start spectral moment determinant is genuinely positive,
including a zero smallest drift. -/
theorem det_besqStrictStartRatioMoment_pos {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (r : Row n) (hr : StrictMono r) (hr0 : ∀ i, 0 ≤ r i) (z : Chamber n) (t : Time) :
    0 < (Matrix.of fun i k : Fin n => Real.exp (r i*(t:ℝ)) * besselPhi ν (r i) (z.val k)).det := by
  change 0 < (Matrix.of fun i k : Fin n => Real.exp (r i*(t:ℝ)) *
    (Matrix.of fun i k : Fin n => besselPhi ν (r i) (z.val k)) i k).det
  rw [Matrix.det_mul_column]
  exact mul_pos (Finset.prod_pos fun _ _ => Real.exp_pos _)
    (det_besselPhi_pos_of_nonneg_rates hν r z.val hr z.property.2 hr0 z.property.1)

/-- The actual forward-birth/transition-test moment matrix. -/
def besqStrictStartTerminalPairing (ν : ℝ) (rate : ℕ → ℝ) (j : ℕ)
    (t : Time) (z : Row (j+1)) : Matrix (Fin (j+1)) (Fin (j+1)) ℝ :=
  Matrix.of fun i k => ∫ y in Ioi (0:ℝ), besqArrayOddForward ν rate j i.val y *
    besqStrictStartTerminalScalar ν (rate j) t (z k) y

/-- All actual strict-start terminal moments are L1 and their determinant
is positive, using the same triangular forward basis as at zero entrance. -/
theorem besqStrictStartTerminalPairing_pos {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (j : ℕ) (hRate : ∀ i ≤ j, 0 ≤ rate i)
    (hStrict : ∀ i k, i < k → k ≤ j → rate i < rate k)
    (t : Time) (ht : 0 < t) (z : Chamber (j+1)) :
    (∀ i k : Fin (j+1), IntegrableOn (fun y => besqArrayOddForward ν rate j i.val y *
      besqStrictStartTerminalScalar ν (rate j) t (z.val k) y) (Ioi (0:ℝ))) ∧
      0 < (besqStrictStartTerminalPairing ν rate j t z.val).det := by
  obtain ⟨C,hTri,hDiag,hC⟩ := exists_besqArrayOddForward_basis hν rate j hRate hStrict
  let M : Matrix (Fin (j+1)) (Fin (j+1)) ℝ := Matrix.of fun i k =>
    Real.exp (rate i.val*(t:ℝ)) * besselPhi ν (rate i.val) (z.val k)
  have hPair (p k : Fin (j+1)) := besqStrictStartTerminal_ratio_pair hν
    (hRate p.val (by omega)) (hRate j le_rfl) (z.property.1 k) t ht
  have he (i k : Fin (j+1)) (y : ℝ) (hy : y ∈ Ioi (0:ℝ)) :
      besqArrayOddForward ν rate j i.val y * besqStrictStartTerminalScalar ν (rate j) t (z.val k) y =
        ∑ p, C i p * (besqArrayRatio ν (rate p.val) (rate j) y *
          besqStrictStartTerminalScalar ν (rate j) t (z.val k) y) := by
    rw [hC i y hy,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)
  have hInt (i k p : Fin (j+1)) := (hPair p k).1.const_mul (C i p)
  constructor
  · intro i k
    apply (integrable_finsetSum Finset.univ fun p _ => hInt i k p).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact (he i k y hy).symm
  · have hG : besqStrictStartTerminalPairing ν rate j t z.val = C*M := by
      ext i k
      change (∫ y in Ioi (0:ℝ), besqArrayOddForward ν rate j i.val y *
        besqStrictStartTerminalScalar ν (rate j) t (z.val k) y) = (C*M) i k
      rw [setIntegral_congr_fun measurableSet_Ioi (he i k),
        integral_finsetSum _ (fun p _ => hInt i k p),Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro p _
      rw [integral_const_mul,(hPair p k).2]
      rfl
    rw [hG,Matrix.det_mul,Matrix.det_of_isUpperTriangular hTri]
    exact mul_pos (Finset.prod_pos fun i _ => hDiag i)
      (det_besqStrictStartRatioMoment_pos hν (fun i : Fin (j+1) => rate i.val)
        (fun i k hik => hStrict i.val k.val hik (by omega))
        (fun i => hRate i.val (by omega)) z t)

end MatrixBMDrift.AppendixB
