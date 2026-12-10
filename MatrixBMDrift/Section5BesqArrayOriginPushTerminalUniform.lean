module

public import MatrixBMDrift.Section5BesqArrayOriginPushTerminalMoments
public import MatrixBMDrift.AppendixBArrayEntrance

/-! The top determinant supplies a uniform absolute-time contact budget
after the matched polynomial from the lower pairs is integrated out. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

open Set Filter MeasureTheory Matrix
open scoped NNReal ENNReal BigOperators Topology

namespace MatrixBMDrift.AppendixB

/-- Positive-chamber measurable extension of the absolute terminal determinant. -/
theorem measurable_besqArrayTerminal_abs_indicator {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    {t : Time} (ht : 0 < t) :
    Measurable ((positiveChamber n).indicator (fun y : Row n => ENNReal.ofReal
      |(Matrix.of fun i j : Fin n => besqArrayTerminalScalar ν θ t i.val (y j)).det|)) := by
  classical
  have hc (i j : Fin n) : Continuous (fun y : positiveChamber n => besqArrayTerminalScalar ν θ t i.val (y.val j)) := by
    let f (y : positiveChamber n) : Ioi (0 : ℝ) := ⟨y.val j,y.property.1 j⟩
    have hf : Continuous f := ((continuous_apply j).comp continuous_subtype_val).subtype_mk _
    exact ((continuousOn_zero_divided_jet hν t ht i.val).domRestrict.comp hf).mul
      ((contDiff_besselPhi hν θ).continuous.comp ((continuous_apply j).comp continuous_subtype_val))
  have hC := (continuous_pi fun i => continuous_pi fun j => hc i j).matrix_det.abs
  have hm := hC.measurable.ennreal_ofReal.dite (g := fun _ => (0 : ℝ≥0∞)) measurable_const
    (measurableSet_positiveChamber n)
  convert hm using 1
  funext y
  by_cases hy : y ∈ positiveChamber n <;> simp [hy,Matrix.of_apply] <;> rfl

/-- The weighted terminal block carries exactly the inverse top-row
density dimension after the polynomial from the lower pairs is included. -/
theorem besqArrayTerminal_weighted_time_dilation {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    {t : Time} (ht : 0 < t) (θ : ℝ) {y : Row n} (hy : ∀ j, 0 < y j) (k : Fin n) :
    (t : ℝ)^n *
      (|(Matrix.of fun i j : Fin n => besqArrayTerminalScalar ν θ t i.val ((t : ℝ)*y j)).det| *
        ((t : ℝ)*y k)^(∑ i : Fin n, i.val)) =
      |(Matrix.of fun i j : Fin n => besqArrayTerminalScalar ν ((t : ℝ)*θ) 1 i.val (y j)).det| *
        (y k)^(∑ i : Fin n, i.val) := by
  have ht' : 0 < (t : ℝ) := ht
  have hA := congrArg abs (det_besqArrayTerminalScalar_time_dilation hν ht θ hy)
  rw [abs_mul,abs_of_pos (Finset.prod_pos fun _ _ => pow_pos ht' _)] at hA
  have hPow : (∏ i : Fin n, (t : ℝ)^(i.val+1)) = (t : ℝ)^n * (t : ℝ)^(∑ i : Fin n, i.val) := by
    simp only [pow_succ,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,Finset.prod_pow_eq_pow_sum]
    rw [mul_comm]
  rw [hPow] at hA
  rw [← hA,mul_pow]
  ring

/-- A single finite upper bound for all positive times at most one. The
top-coordinate moment precisely compensates the lower pair volumes. -/
theorem lintegral_besqArrayTerminal_weighted_le_envelope {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (hθ : 0 ≤ θ) {t : Time} (ht : 0 < t) (ht1 : t ≤ 1) (k : Fin n) :
    (∫⁻ y in positiveChamber n, ENNReal.ofReal
      (|(Matrix.of fun i j : Fin n => besqArrayTerminalScalar ν θ t i.val (y j)).det| *
        (y k)^(∑ i : Fin n, i.val))) ≤
      ∫⁻ y in positiveChamber n,
        ENNReal.ofReal (besqArrayTerminalMomentEnvelope ν θ (∑ i : Fin n, i.val) y) := by
  classical
  let m := ∑ i : Fin n, i.val
  let G (y : Row n) := |(Matrix.of fun i j : Fin n => besqArrayTerminalScalar ν θ t i.val (y j)).det| * (y k)^m
  let H (y : Row n) := ENNReal.ofReal (besqArrayTerminalMomentEnvelope ν θ m y)
  let S := positiveChamber n
  let F := S.indicator (fun y => ENNReal.ofReal (G y))
  let a := ENNReal.ofReal ((t : ℝ)^n)
  have ht' : 0 < (t : ℝ) := ht
  have hSM : MeasurableSet S := measurableSet_positiveChamber n
  have hG : Continuous (fun y : S => G y.val) := by
    have hc (i j : Fin n) : Continuous (fun y : S => besqArrayTerminalScalar ν θ t i.val (y.val j)) := by
      let f (y : S) : Ioi (0 : ℝ) := ⟨y.val j,y.property.1 j⟩
      have hf : Continuous f := ((continuous_apply j).comp continuous_subtype_val).subtype_mk _
      exact ((continuousOn_zero_divided_jet hν t ht i.val).domRestrict.comp hf).mul
        ((contDiff_besselPhi hν θ).continuous.comp ((continuous_apply j).comp continuous_subtype_val))
    exact (continuous_pi fun i => continuous_pi fun j => hc i j).matrix_det.abs.mul
      (((continuous_apply k).comp continuous_subtype_val).pow m)
  have hF : Measurable F := by
    have hm := hG.measurable.ennreal_ofReal.dite (g := fun _ => (0 : ℝ≥0∞)) measurable_const hSM
    convert hm using 1
    funext y
    by_cases hy : y ∈ S <;> simp [F,hy]
  have hs : Measurable (fun y : Row n => (t : ℝ) • y) := by fun_prop
  have hMap : Measure.map (fun y : Row n => (t : ℝ) • y) volume = a⁻¹ • volume := by
    rw [Measure.map_addHaar_smul volume ht'.ne']
    simp only [a,Module.finrank_pi,Fintype.card_fin,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg ht'.le _)),
      ENNReal.ofReal_inv_of_pos (pow_pos ht' n)]
  have hChange :
      (∫⁻ y : Row n, a * F ((t : ℝ) • y)) = ∫⁻ y : Row n, F y := by
    have hComp : Measurable (fun y : Row n => F ((t : ℝ) • y)) := hF.comp hs
    rw [lintegral_const_mul a hComp,← lintegral_map hF hs,hMap,
      lintegral_smul_measure,smul_eq_mul,← mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (pow_pos ht' n)).ne' ENNReal.ofReal_ne_top,one_mul]
  change (∫⁻ y in S, ENNReal.ofReal (G y)) ≤ ∫⁻ y in S, H y
  rw [← lintegral_indicator hSM, ← lintegral_indicator hSM]
  change (∫⁻ y : Row n, F y) ≤ _
  rw [← hChange]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ S
  · have hty : (t : ℝ) • y ∈ S := (positiveChamber_smul_iff ht' y).mpr hy
    change a * S.indicator (fun z => ENNReal.ofReal (G z)) ((t : ℝ) • y) ≤ S.indicator H y
    rw [indicator_of_mem hty,indicator_of_mem hy,← ENNReal.ofReal_mul (pow_nonneg ht'.le _)]
    apply ENNReal.ofReal_le_ofReal
    have hx := besqArrayTerminal_weighted_time_dilation hν ht θ hy.1 k
    change (t : ℝ)^n * G ((t : ℝ) • y) ≤ _
    rw [show (t : ℝ)^n * G ((t : ℝ) • y) = _ from hx]
    exact besqArrayTerminalScalar_det_mul_pow_le_envelope hν (mul_nonneg ht'.le hθ)
      (mul_le_of_le_one_left hθ (by exact_mod_cast ht1)) m hy.1 k
  · have hty : (t : ℝ) • y ∉ S := mt (positiveChamber_smul_iff ht' y).mp hy
    simp only [F,indicator_of_notMem hty,indicator_of_notMem hy,mul_zero,le_refl]

/-- The explicit upper bound in the terminal contact budget is finite. -/
theorem lintegral_besqArrayTerminalMomentEnvelope_lt_top {n : ℕ} {ν θ : ℝ}
    (hν : 0 ≤ ν) (hθ : 0 ≤ θ) (m : ℕ) :
    (∫⁻ y in positiveChamber n, ENNReal.ofReal (besqArrayTerminalMomentEnvelope ν θ m y)) < ∞ :=
  (integrableOn_besqArrayTerminalMomentEnvelope hν hθ m).setLIntegral_lt_top

end MatrixBMDrift.AppendixB
