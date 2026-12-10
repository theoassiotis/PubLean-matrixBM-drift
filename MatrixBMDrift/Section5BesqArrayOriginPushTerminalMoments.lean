module

public import MatrixBMDrift.Section5BesqArrayOriginPushTerminal
public import MatrixBMDrift.Section5BesqArrayOriginPushPower
import CauchyMoments.InterlacingVandermonde

/-! The rescaled terminal block has an integrable polynomial-moment
envelope uniform over bounded nonnegative rates. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Matrix MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace MatrixBMDrift

/-- Polynomial moments of the shifted-index literal zero-start jets,
weighted by the reference Bessel eigenfunction. -/
theorem integrableOn_pow_mul_besq_zero_jet_besselPhi {ν R : ℝ}
    (hν : 0 ≤ ν) (hR : 0 ≤ R) (m k l : ℕ) :
    IntegrableOn (fun y => y^m * (iteratedDeriv k (fun x =>
      besqDensity (ν+l) 1 x y) 0 * besselPhi ν R y)) (Ioi (0 : ℝ)) := by
  induction k generalizing l with
  | zero =>
    let shape : ℝ := (l : ℝ)+ν+1
    let r : ℝ := 1/2
    let c := Real.Gamma (shape+(m : ℝ)) / (Real.Gamma shape * r^m)
    have hs : 0 < shape := by dsimp [shape]; positivity
    have hr : 0 < r := by norm_num [r]
    have hf := (section5_integrable_gammaBesselMoment hν hR hr (l+m)).const_mul c
    apply Integrable.congr hf
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    simp only [iteratedDeriv_zero]
    rw [besqDensity_zero_eq_gammaPDFReal (ν+l) 1 zero_lt_one hy]
    have hRate : (2 * ((1 : Time) : ℝ))⁻¹ = r := by norm_num [r]
    rw [hRate]
    change c * (gammaPDFReal ((↑(l+m) : ℝ)+ν+1) r y * besselPhi ν R y) =
      y^m * (gammaPDFReal (ν+(l:ℝ)+1) r y * besselPhi ν R y)
    rw [show ν+(l:ℝ)+1 = shape by dsimp [shape]; ring, ← mul_assoc (y^m), gammaPDFReal_mul_pow hs hr hy m,
      show (↑(l+m) : ℝ)+ν+1 = shape+(m:ℝ) by push_cast; dsimp [shape]; ring]
    ring
  | succ k ih =>
    have hf := ((ih (l+1)).sub (ih l)).const_mul ((2 : ℝ)⁻¹)
    apply Integrable.congr hf
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hshift : ν+(l:ℝ)+1 = ν+(↑(l+1) : ℝ) := by push_cast; ring
    rw [section5_iteratedDeriv_besqDensity_start_succ (by positivity : 0 ≤ ν+(l:ℝ)) 1 zero_lt_one k 0 hy,
      hshift]
    simp only [NNReal.coe_one,mul_one,Pi.sub_apply]
    ring

namespace AppendixB

/-- A product of polynomial column weights times the absolute literal
terminal determinant at one dominating rate. -/
def besqArrayTerminalMomentEnvelope {n : ℕ} (ν R : ℝ) (m : ℕ) (y : Row n) : ℝ :=
  |(Matrix.of fun i j : Fin n => (1+(y j)^m) * besqArrayTerminalScalar ν R 1 i.val (y j)).det|

/-- The finite polynomial moment envelope is integrable over the actual
positive ordered row measure. -/
theorem integrableOn_besqArrayTerminalMomentEnvelope {n : ℕ} {ν R : ℝ} (hν : 0 ≤ ν)
    (hR : 0 ≤ R) (m : ℕ) :
    IntegrableOn (besqArrayTerminalMomentEnvelope (n := n) ν R m) (positiveChamber n) := by
  classical
  let f (i _ : Fin n) (y : ℝ) := (1+y^m) * besqArrayTerminalScalar ν R 1 i.val y
  have hf (i j : Fin n) : IntegrableOn (f i j) (Ioi (0 : ℝ)) := by
    have hJet := (section5_besq_zero_jet_pair hν hR 1 zero_lt_one i.val 0).1
    have hPow := integrableOn_pow_mul_besq_zero_jet_besselPhi hν hR m i.val 0
    have hSum := (hJet.add hPow).const_mul (i.val.factorial : ℝ)⁻¹
    apply Integrable.congr hSum
    exact ae_of_all _ fun y => by
      simp only [f,besqArrayTerminalScalar,dividedDerivative,Nat.cast_zero,add_zero,Pi.add_apply]
      ring
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hDet := CauchyMoments.integrable_determinant_independent_rows
    (fun _ : Fin n => μ) (fun j i => f i j) (fun j i => hf i j)
  have hAbs : Integrable (besqArrayTerminalMomentEnvelope (n := n) ν R m) (Measure.pi fun _ : Fin n => μ) := by
    apply hDet.abs.congr
    exact ae_of_all _ fun y => by
      unfold besqArrayTerminalMomentEnvelope f
      rw [← Matrix.det_transpose]
      rfl
  have hRestr := hAbs.integrableOn (s := InterlacingDiffusions.strictChamber n)
  rw [IntegrableOn,show (Measure.pi (fun _ : Fin n => μ)).restrict (InterlacingDiffusions.strictChamber n) =
    (volume : Measure (Row n)).restrict (positiveChamber n) from restrict_pi_orderedIn (Ioi 0) n] at hRestr
  exact hRestr

/-- A single integrable envelope controls any coordinate polynomial moment
of the absolute terminal determinant, uniformly over the rate interval. -/
theorem besqArrayTerminalScalar_det_mul_pow_le_envelope {n : ℕ} {ν R θ : ℝ}
    (hν : 0 ≤ ν) (hθ : 0 ≤ θ) (hθR : θ ≤ R) (m : ℕ)
    {y : Row n} (hy : ∀ j, 0 < y j) (j : Fin n) :
    |(Matrix.of fun i l : Fin n => besqArrayTerminalScalar ν θ 1 i.val (y l)).det| * (y j)^m ≤
      besqArrayTerminalMomentEnvelope ν R m y := by
  classical
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i l =>
    dividedDerivative i.val (fun z => besqDensity ν 1 z (y l)) 0
  have hdet (r : ℝ) :
      (Matrix.of fun i l : Fin n => besqArrayTerminalScalar ν r 1 i.val (y l)).det =
        (∏ l, besselPhi ν r (y l)) * A.det := by
    simpa only [A,Matrix.of_apply,besqArrayTerminalScalar,mul_comm] using
      Matrix.det_mul_row (fun l => besselPhi ν r (y l)) A
  have hEnv : besqArrayTerminalMomentEnvelope ν R m y =
      (∏ l, (1+(y l)^m) * besselPhi ν R (y l)) * |A.det| := by
    unfold besqArrayTerminalMomentEnvelope
    have hD : (Matrix.of fun i l : Fin n => (1+(y l)^m) * besqArrayTerminalScalar ν R 1 i.val (y l)) =
        Matrix.of (fun i l => ((1+(y l)^m) * besselPhi ν R (y l)) * A i l) := by
      ext i l
      simp only [A,Matrix.of_apply,besqArrayTerminalScalar]
      ring
    rw [hD,Matrix.det_mul_row,abs_mul,abs_of_nonneg (Finset.prod_nonneg fun l _ =>
      mul_nonneg (by positivity [hy l]) (besselPhi_pos hν (hθ.trans hθR) (hy l).le).le)]
  have hφP (r : ℝ) (hr : 0 ≤ r) : 0 ≤ ∏ l, besselPhi ν r (y l) :=
    Finset.prod_nonneg fun l _ => (besselPhi_pos hν hr (hy l).le).le
  have hProd : (∏ l, besselPhi ν θ (y l)) ≤ ∏ l, besselPhi ν R (y l) :=
    Finset.prod_le_prod₀ (fun l _ => (besselPhi_pos hν hθ (hy l).le).le)
      (fun l _ => besselPhi_monotone_rate hν (hy l).le hθ hθR)
  have hPoly : (y j)^m ≤ ∏ l, (1+(y l)^m) := by
    refine (le_add_of_nonneg_left zero_le_one).trans ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    exact le_mul_of_one_le_left (by positivity [hy j])
      (Finset.one_le_prod₀ fun l _ => le_add_of_nonneg_right (pow_nonneg (hy l).le _))
  rw [hdet,abs_mul,abs_of_nonneg (hφP θ hθ),hEnv,Finset.prod_mul_distrib]
  calc
    _ = ((y j)^m * ∏ l, besselPhi ν θ (y l)) * |A.det| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul hPoly hProd (hφP θ hθ) (Finset.prod_nonneg fun l _ => by positivity [hy l])) (abs_nonneg _)

end AppendixB
end MatrixBMDrift
