module
public import MatrixBMDrift.Section5BesqArrayOriginPushLayers
public import MatrixBMDrift.Section5BesqArrayOriginPushIntegrals
public import MatrixBMDrift.Section5BesqArrayOriginPushTerminal

/-! Exact uniform-prefactor and power-weight domination for the full
positive-time BESQ zero-entrance Gibbs density. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory InterlacingDiffusions
open InterlacingDiffusions.Stochastic LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift.AppendixB

theorem zeroEntranceArrayDensity_eq_interaction {n : ℕ} (hn : 0<n)
    (δ : ℝ) (hδ : 2≤δ) (μ : Row n) (hμ : StrictMono μ) (hμ0 : ∀ i, 0≤μ i) (t : Time)
    {x : HalfArray n} (hx : InHalfArray x) :
    zeroEntranceArrayDensity hn δ μ t x =
      zeroEntranceArrayConstant δ μ t * zeroEntranceArrayTerminal hn δ μ t x *
        gibbsInteractionProduct (fun u=>2*u) (fun _=>δ) (besselPhi (δ/2-1))
          (fun i=>μ i/2) x := by
  have hν : 0≤δ/2-1 := by linarith
  have htop := topRow_mem_positiveChamber hn hx.1
  have hH := (determinantH_besselPhi_pos hν (fun i=>μ i/2) (topRow hn x)
    (hμ.div_const (by norm_num)) htop.2 (fun i=>div_nonneg (hμ0 i) (by norm_num)) htop.1).ne'
  have hterm : zeroEntranceArrayTerminal hn δ μ t x =
      (∏ j, besselPhi (δ/2-1) (μ ⟨n-1,by omega⟩/2) (topRow hn x j)) *
        (Matrix.of fun i j : Fin n =>
          dividedDerivative i.val (fun u=>besqDensity (δ/2-1) t u (topRow hn x j)) 0).det := by
    unfold zeroEntranceArrayTerminal
    simpa only [Matrix.of_apply,mul_comm] using Matrix.det_mul_row
      (fun j=>besselPhi (δ/2-1) (μ ⟨n-1,by omega⟩/2) (topRow hn x j))
      (Matrix.of fun i j : Fin n =>
        dividedDerivative i.val (fun u=>besqDensity (δ/2-1) t u (topRow hn x j)) 0)
  rw [zeroEntranceArrayDensity, section5_driftSpectralDensity_zero_eq_alternants hν hμ t htop,
    gibbsDensity_eq_product]
  rw [hterm]
  unfold determinantH at hH ⊢
  unfold zeroEntranceArrayConstant
  dsimp only at hH
  generalize hdet : (Matrix.of fun i j : Fin n =>
    besselPhi (δ/2-1) (μ i/2) (topRow hn x j)).det = H at *
  field_simp [hH]

/-- Full actual density domination by its top factor and bare BESQ powers.
It holds at weak contacts and assumes no uniform-density or moment bound. -/
theorem zeroEntranceArrayDensity_abs_le_power {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : Row n) (hμ : StrictMono μ) (hμ0 : ∀ i, 0 ≤ μ i) (t : Time)
    {x : HalfArray n} (hx : InHalfArray x) :
    |zeroEntranceArrayDensity hn δ μ t x| ≤
      ((∏ i : Fin n, (1/2:ℝ)^i.val)/(∏ i : Fin n, doubleBesselZeroCoefficient (δ/2-1) i.val)) *
      |zeroEntranceArrayTerminal hn δ μ t x| *
      (∏ j ∈ Finset.range (n-1), besqGibbsPowerLayerWeight (δ/2-1) x j) := by
  have hν : 0 ≤ δ/2-1 := by linarith
  have hdim : 2*((δ/2-1)+1) = δ := by ring
  have hpow := besq_gibbsInteractionProduct_nonneg_le_power hν (fun i => μ i/2)
    ((hμ.div_const (by norm_num)).monotone) (fun i => div_nonneg (hμ0 i) (by norm_num)) hx
  rw [hdim] at hpow
  rw [zeroEntranceArrayDensity_eq_interaction hn δ hδ μ hμ hμ0 t hx,
    abs_mul,abs_mul,abs_of_pos (zeroEntranceArrayConstant_pos δ hδ μ hμ t),abs_of_nonneg hpow.1]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (zeroEntranceArrayConstant_le_normalized δ hδ μ hμ hμ0 t) (abs_nonneg _))
    hpow.2 hpow.1 (mul_nonneg
      ((zeroEntranceArrayConstant_pos δ hδ μ hμ t).le.trans
        (zeroEntranceArrayConstant_le_normalized δ hδ μ hμ hμ0 t)) (abs_nonneg _))

end MatrixBMDrift.AppendixB
