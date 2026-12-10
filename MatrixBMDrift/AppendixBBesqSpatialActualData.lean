module

public import MatrixBMDrift.AppendixBBesqSpatialForwardAction
public import MatrixBMDrift.AppendixBBesqSpatialPropagationData
public import MatrixBMDrift.AppendixBBesqSpatialCarrier
public import MatrixBMDrift.AppendixBVirtualPhysicalSigns

/-! Concrete spectral, birth and sign data for the BESQ spatial kernel. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Matrix
open scoped BigOperators ENNReal

namespace MatrixBMDrift.AppendixB

/-- Each virtual source is born at its primal level. -/
def besqSpatialBirth {j : ℕ} (i : Fin (j+1)) : Fin (2*j+1) :=
  ⟨2*i.val,by omega⟩

/-- Accumulated signs of the real physical links. -/
def besqSpatialSign {m : ℕ} (a : Fin (m+1)) : ℝ :=
  (-1:ℝ)^(a.val/2)

theorem besqSpatialSign_sq {m : ℕ} (a : Fin (m+1)) :
    besqSpatialSign a * besqSpatialSign a = 1 := by
  rw [besqSpatialSign, ← mul_pow]
  norm_num

/-- Forward sources read at the global physical level. -/
def besqSpatialCarry (ν : ℝ) (rate : ℕ → ℝ) (i a : ℕ) : ℝ → ℝ :=
  besqArrayPositiveCarry ν rate i (a-2*i)

/-- The physical scalar terminal test, zero outside the positive carrier. -/
def besqSpatialTerminalTest (ν : ℝ) (rate : ℕ → ℝ) (j : ℕ) (t : Time) (k : ℕ) : ℝ → ℝ :=
  spatialPropagation_positiveExtension (besqArrayTerminalScalar ν (rate j) t k)

theorem besqSpatialGibbsParameter_nonneg {n : ℕ} (r : Row n) (hr : ∀ i, 0 ≤ r i) :
    ∀ i, 0 ≤ gibbsParameter r i := by
  intro i
  unfold gibbsParameter
  split_ifs with h
  · exact hr ⟨i,h⟩
  · exact le_rfl

theorem besqSpatialGibbsParameter_strict {j : ℕ} (r : Row (j+1)) (hr : StrictMono r)
    (i k : ℕ) (hik : i < k) (hk : k ≤ j) :
    gibbsParameter r i < gibbsParameter r k := by
  have hi : i < j+1 := by omega
  have hk' : k < j+1 := by omega
  simpa only [gibbsParameter, dite_eq_left hi, dite_eq_left hk'] using hr
    (show (⟨i,hi⟩ : Fin (j+1)) < ⟨k,hk'⟩ from hik)

theorem besqSpatialPhysicalWeight_shift (ν : ℝ) (rate : ℕ → ℝ) (i k : ℕ) :
    besqArrayPhysicalWeight ν rate 0 (2*i+k) = besqArrayPhysicalWeight ν rate i k := by
  have hmod : (2*i+k)%2 = k%2 := by omega
  have hdiv : (2*i+k)/2 = i+k/2 := by omega
  simp only [besqArrayPhysicalWeight, hmod, hdiv, zero_add]

theorem besqSpatialPhysicalWeight_measurable {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (hr : ∀ i, 0 ≤ rate i) (l : ℕ) :
    Measurable (besqArrayPhysicalWeight ν rate 0 l) := by
  rcases Nat.even_or_odd' l with ⟨m, rfl | rfl⟩
  · rw [spatialPropagation_weight_even]
    exact spatialPropagation_equalWeight_measurable hν
  · rw [spatialPropagation_weight_odd]
    exact spatialPropagation_unequalWeight_measurable hν (hr _)

theorem besqSpatialPhysicalWeight_continuousOn {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (hr : ∀ i, 0 ≤ rate i) (l : ℕ) :
    ContinuousOn (besqArrayPhysicalWeight ν rate 0 l) (Ioi (0:ℝ)) := by
  rcases Nat.even_or_odd' l with ⟨m, rfl | rfl⟩
  · rw [spatialPropagation_weight_even]
    exact (spatialPropagation_equalWeight_continuousOn hν).congr
      (fun z hz => spatialPropagation_positiveExtension_of_pos _ hz)
  · rw [spatialPropagation_weight_odd]
    exact (spatialPropagation_unequalWeight_continuousOn hν (hr _)).congr
      (fun z hz => spatialPropagation_positiveExtension_of_pos _ hz)

theorem besqSpatialPhysicalWeight_pos {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (hr : ∀ i, 0 ≤ rate i) (l : ℕ) {u : ℝ} (hu : 0 < u) :
    0 < besqArrayPhysicalWeight ν rate 0 l u := by
  rcases Nat.even_or_odd' l with ⟨m, rfl | rfl⟩
  · rw [spatialPropagation_weight_even, spatialPropagation_positiveExtension_of_pos _ hu]
    exact spatialPropagation_equalWeight_pos hν (hr _) (hr _) hu
  · rw [spatialPropagation_weight_odd, spatialPropagation_positiveExtension_of_pos _ hu]
    exact spatialPropagation_unequalWeight_pos hν (hr _) hu

/-- Actual carry data on the whole path from a given birth to the terminal
mark, now in the global physical coordinates. -/
theorem besqSpatialForwardData {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (j : ℕ) (i : Fin (j+1))
    (hRate : ∀ r ≤ j, 0 ≤ rate r)
    (hStrict : ∀ r s, r < s → s ≤ j → rate r < rate s) :
    PositiveThresholdForwardData
      (fun k => besqArrayPhysicalWeight ν rate 0 ((besqSpatialBirth i).val+k))
      (fun k => besqSpatialCarry ν rate i.val ((besqSpatialBirth i).val+k))
      (2*j-(besqSpatialBirth i).val) := by
  have H := spatialPropagation_actual_forwardData hν rate j i.val (by omega) hRate hStrict
  have hSub : 2*j-2*i.val = 2*(j-i.val) := by omega
  have hw : (fun k => besqArrayPhysicalWeight ν rate 0 (2*i.val+k)) =
      besqArrayPhysicalWeight ν rate i.val := funext (besqSpatialPhysicalWeight_shift ν rate i.val)
  have hf : (fun k => besqSpatialCarry ν rate i.val (2*i.val+k)) =
      besqArrayPositiveCarry ν rate i.val := by
    funext k
    rw [besqSpatialCarry, Nat.add_sub_cancel_left]
  change PositiveThresholdForwardData (fun k => besqArrayPhysicalWeight ν rate 0 (2*i.val+k))
    (fun k => besqSpatialCarry ν rate i.val (2*i.val+k)) (2*j-2*i.val)
  rw [hw,hf,hSub]
  exact H

theorem besqSpatialCarry_birth (ν : ℝ) (rate : ℕ → ℝ) (i : ℕ)
    {x : ℝ} (hx : 0 < x) : besqSpatialCarry ν rate i (2*i) x = 1 := by
  rw [besqSpatialCarry, Nat.sub_self]
  exact spatialPropagation_carry_birth ν rate i hx

theorem besqSpatialTerminalTest_measurable {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (j : ℕ) (t : Time) (ht : 0 < t) (k : ℕ) :
    Measurable (besqSpatialTerminalTest ν rate j t k) :=
  spatialPropagation_terminalScalar_measurable hν t ht k

theorem besqSpatialCarry_terminal_eq {ν : ℝ} (rate : ℕ → ℝ) (j : ℕ) (i : Fin (j+1))
    {x : ℝ} (hx : 0 < x) :
    besqSpatialCarry ν rate i.val (2*j) x = besqArrayPositiveOdd ν rate j i.val x := by
  have hSub : 2*j-2*i.val = 2*(j-i.val) := by omega
  have hSum : i.val+(j-i.val) = j := by omega
  rw [besqSpatialCarry, hSub, spatialPropagation_carry_even, hSum,
    spatialPropagation_positiveExtension_of_pos _ hx]

/-- The true terminal absolute pairing for every birth. -/
theorem besqSpatialTerminal_abs_pair {ν : ℝ} (hν : 0 ≤ ν) (rate : ℕ → ℝ)
    (j : ℕ) (i : Fin (j+1)) (hRate : ∀ r ≤ j, 0 ≤ rate r)
    (hStrict : ∀ r s, r < s → s ≤ j → rate r < rate s)
    (t : Time) (ht : 0 < t) (k : ℕ) :
    Integrable (fun y => besqSpatialCarry ν rate i.val (2*j) y *
      |besqSpatialTerminalTest ν rate j t k y|) besqSpatialVolume := by
  apply (spatialPropagation_positiveOdd_terminal_absolute hν rate j i.val (by omega)
    hRate hStrict t ht k).congr
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi]
    with y hy
  change 0 < y at hy
  rw [besqSpatialCarry_terminal_eq rate j i hy, besqSpatialTerminalTest,
    spatialPropagation_positiveExtension_of_pos _ hy]

/-- The unsigned moment matrix sampled from the actual source and terminal
columns. The physical signs recover the original terminal moment matrix. -/
def besqSpatialPositivePairing (ν : ℝ) (rate : ℕ → ℝ) (j : ℕ) (t : Time) :
    Matrix (Fin (j+1)) (Fin (j+1)) ℝ :=
  Matrix.of fun i k => ∫ y, besqSpatialCarry ν rate i.val (2*j) y *
    besqSpatialTerminalTest ν rate j t k.val y ∂besqSpatialVolume

theorem besqSpatialSignedPairing_eq {ν : ℝ} (rate : ℕ → ℝ) (j : ℕ) (t : Time) :
    virtualSignedPairing besqSpatialSign besqSpatialBirth (Fin.last (2*j))
      (besqSpatialPositivePairing ν rate j t) = besqArrayTerminalPairing ν rate j t := by
  ext i k
  change (besqSpatialSign (besqSpatialBirth i) * besqSpatialSign (Fin.last (2*j))) *
    (∫ y, besqSpatialCarry ν rate i.val (2*j) y * besqSpatialTerminalTest ν rate j t k.val y
      ∂besqSpatialVolume) =
      ∫ y, besqArrayOddForward ν rate j i.val y * besqArrayTerminalScalar ν (rate j) t k.val y
        ∂besqSpatialVolume
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with y hy
  change 0 < y at hy
  have hi : 2*i.val/2 = i.val := by omega
  have hj : 2*j/2 = j := by omega
  have hs : ((-1:ℝ)^i.val) * (-1)^j = (-1)^(j-i.val) := by
    have hj' : j = i.val+(j-i.val) := by omega
    have hp : (-1:ℝ)^j = (-1)^i.val * (-1)^(j-i.val) := by rw [← pow_add, ← hj']
    calc
      _ = ((-1:ℝ)^i.val) * ((-1)^i.val * (-1)^(j-i.val)) :=
        congrArg (fun z => (-1:ℝ)^i.val*z) hp
      _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num
  rw [besqSpatialCarry_terminal_eq rate j i hy, besqSpatialTerminalTest,
    spatialPropagation_positiveExtension_of_pos _ hy]
  simp only [besqSpatialSign, besqSpatialBirth, Fin.val_last, hi, hj, hs, besqArrayPositiveOdd]
  rw [← mul_assoc, ← mul_assoc, ← mul_pow]
  norm_num

end MatrixBMDrift.AppendixB
