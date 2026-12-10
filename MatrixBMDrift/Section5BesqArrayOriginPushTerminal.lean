module

public import MatrixBMDrift.AppendixBBesqSpatialTerminal
public import MatrixBMDrift.Section5BesqEntranceCollapseScaling

/-! Scalar and determinant dilation of the actual BESQ zero-entrance
terminal block. The powers of time record its density dimension. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory Matrix
open scoped BigOperators NNReal ENNReal Topology

namespace MatrixBMDrift

/-- The BESQ entrance gamma kernel is invariant under simultaneous space
and time dilation, with its density scaling. -/
theorem besqDensity_zero_time_dilation (ν : ℝ) {t : Time} (ht : 0 < t) (y : ℝ) :
    (t : ℝ) * besqDensity ν t 0 ((t : ℝ)*y) = besqDensity ν 1 0 y := by
  have ht' : 0 < (t : ℝ) := ht
  unfold besqDensity
  simp only [zero_add,zero_mul,zero_div,NNReal.coe_one,div_one,mul_one,one_pow,
    mul_div_cancel_left₀ _ ht'.ne']
  have he : -((t : ℝ)*y)/(2*(t : ℝ)) = -y/2 := by field_simp
  rw [he]
  field_simp

/-- The k-th literal start derivative adds k further inverse powers of time.
The argument uses exactly the derivative recursion (47). -/
theorem iteratedDeriv_besqDensity_zero_time_dilation {ν : ℝ} (hν : 0 ≤ ν)
    {t : Time} (ht : 0 < t) (k : ℕ) {y : ℝ} (hy : 0 < y) :
    (t : ℝ)^(k+1) * iteratedDeriv k (fun x => besqDensity ν t x ((t : ℝ)*y)) 0 =
      iteratedDeriv k (fun x => besqDensity ν 1 x y) 0 := by
  have ht' : 0 < (t : ℝ) := ht
  induction k generalizing ν with
  | zero => simpa only [iteratedDeriv_zero,zero_add,pow_one] using besqDensity_zero_time_dilation ν ht y
  | succ k ih =>
    rw [section5_iteratedDeriv_besqDensity_start_succ hν t ht k 0 (mul_pos ht' hy),
      section5_iteratedDeriv_besqDensity_start_succ hν 1 zero_lt_one k 0 hy]
    let f (ρ : ℝ) := iteratedDeriv k (fun x => besqDensity ρ t x ((t : ℝ)*y)) 0
    calc
      (t : ℝ)^(k+1+1) * ((2*(t : ℝ))⁻¹ * (f (ν+1)-f ν)) =
          (2 : ℝ)⁻¹ * ((t : ℝ)^(k+1) * f (ν+1) - (t : ℝ)^(k+1) * f ν) := by
        rw [pow_succ]
        field_simp
      _ = _ := by rw [ih (by linarith : 0 ≤ ν+1),ih hν]; simp

namespace AppendixB

/-- The full scalar terminal weight dilates with the actual rescaled
spectral parameter and the density/start-jet power of time. -/
theorem besqArrayTerminalScalar_time_dilation {ν : ℝ} (hν : 0 ≤ ν)
    {t : Time} (ht : 0 < t) (θ : ℝ) (k : ℕ) {y : ℝ} (hy : 0 < y) :
    (t : ℝ)^(k+1) * besqArrayTerminalScalar ν θ t k ((t : ℝ)*y) =
      besqArrayTerminalScalar ν ((t : ℝ)*θ) 1 k y := by
  have hφ : besselPhi ν θ ((t : ℝ)*y) = besselPhi ν ((t : ℝ)*θ) y := by
    unfold besselPhi
    congr 1
    ring
  rw [besqArrayTerminalScalar,besqArrayTerminalScalar,hφ]
  unfold dividedDerivative
  rw [← mul_assoc, ← mul_div_assoc,iteratedDeriv_besqDensity_zero_time_dilation hν ht k hy]

/-- Determinant dilation of the exact terminal block, in ordinary top-row
coordinates. The resulting rate remains in the original monotone ray. -/
theorem det_besqArrayTerminalScalar_time_dilation {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    {t : Time} (ht : 0 < t) (θ : ℝ) {y : Row n} (hy : ∀ j, 0 < y j) :
    (∏ i : Fin n, (t : ℝ)^(i.val+1)) *
      (Matrix.of fun i j : Fin n => besqArrayTerminalScalar ν θ t i.val ((t : ℝ)*y j)).det =
    (Matrix.of fun i j : Fin n => besqArrayTerminalScalar ν ((t : ℝ)*θ) 1 i.val (y j)).det := by
  rw [← Matrix.det_mul_column]
  congr 1
  ext i j
  exact besqArrayTerminalScalar_time_dilation hν ht θ i.val (hy j)

/-- The physical zero-entrance coefficient contains a fixed ratio of the
two strict Vandermondes. No factor is singular as rates coalesce. -/
theorem zeroEntranceArrayConstant_eq_normalized {n : ℕ} (δ : ℝ)
    (μ : Row n) (hμ : StrictMono μ) (t : Time) :
    zeroEntranceArrayConstant δ μ t =
      Real.exp (-(∑ i, μ i)*(t : ℝ)/2) *
        (∏ i : Fin n, (1/2 : ℝ)^i.val) /
        ∏ i : Fin n, doubleBesselZeroCoefficient (δ/2-1) i.val := by
  have hV := crossBlockVandermonde_const_mul (by norm_num : (1/2 : ℝ) ≠ 0) μ
  have hRatio : crossBlockVandermonde (fun i => μ i/2) =
      (∏ i : Fin n, (1/2 : ℝ)^i.val) * crossBlockVandermonde μ := by
    simp only [confluenceOrder_eq_zero_of_injective hμ.injective,pow_zero,Finset.prod_const_one,one_mul] at hV
    convert hV using 2
    funext i
    ring
  rw [zeroEntranceArrayConstant,hRatio]
  by_cases hC : (∏ i : Fin n, doubleBesselZeroCoefficient (δ/2-1) i.val) = 0
  · simp [hC]
  · field_simp [hC,(crossBlockVandermonde_pos hμ).ne']

/-- The explicit density prefactor is uniformly bounded as adjacent rates
coalesce, including when the entire rate row is rescaled to zero. -/
theorem zeroEntranceArrayConstant_le_normalized {n : ℕ} (δ : ℝ) (hδ : 2 ≤ δ)
    (μ : Row n) (hμ : StrictMono μ) (hμ0 : ∀ i, 0 ≤ μ i) (t : Time) :
    zeroEntranceArrayConstant δ μ t ≤
      (∏ i : Fin n, (1/2 : ℝ)^i.val) /
        ∏ i : Fin n, doubleBesselZeroCoefficient (δ/2-1) i.val := by
  rw [zeroEntranceArrayConstant_eq_normalized δ μ hμ t]
  apply div_le_div_of_nonneg_right _ (Finset.prod_nonneg fun i _ =>
    (doubleBesselZeroCoefficient_pos (by linarith : 0 ≤ δ/2-1) i.val).le)
  have hExp : Real.exp (-(∑ i, μ i)*(t : ℝ)/2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Finset.sum_nonneg fun i _ => hμ0 i)) t.coe_nonneg)
      (by norm_num))
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => by positivity) hExp

end AppendixB
end MatrixBMDrift
