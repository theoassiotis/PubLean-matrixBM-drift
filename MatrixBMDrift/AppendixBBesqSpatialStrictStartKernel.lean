module

public import MatrixBMDrift.AppendixBBesqSpatialStrictStartTerminal

/-! The actual fixed-time spatial kernel for a deterministic positive strict
top start: the physical transfers are unchanged, only terminal tests change. -/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory Matrix
open scoped BigOperators ENNReal Classical
namespace MatrixBMDrift.AppendixB

def besqStrictStartTerminalTest (ν : ℝ) (rate : ℕ → ℝ) (j : ℕ)
    (t : Time) (z : Row (j+1)) (k : Fin (j+1)) : ℝ → ℝ :=
  spatialPropagation_positiveExtension (besqStrictStartTerminalScalar ν (rate j) t (z k))

theorem besqStrictStartTerminalTest_measurable {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (j : ℕ) (t : Time) (z : Row (j+1)) (k : Fin (j+1)) :
    Measurable (besqStrictStartTerminalTest ν rate j t z k) := by
  apply spatialPropagation_positiveExtension_measurable
  exact (continuous_besqDensity hν t (z k)).continuousOn.mul
    (contDiff_besselPhi hν (rate j)).continuous.continuousOn

theorem besqStrictStartTerminal_abs_pair {ν : ℝ} (hν : 0 ≤ ν) (rate : ℕ → ℝ)
    (j : ℕ) (i : Fin (j+1)) (hRate : ∀ r ≤ j, 0 ≤ rate r)
    (hStrict : ∀ r s, r < s → s ≤ j → rate r < rate s)
    (t : Time) (ht : 0 < t) (z : Chamber (j+1)) (k : Fin (j+1)) :
    Integrable (fun y => besqSpatialCarry ν rate i.val (2*j) y *
      |besqStrictStartTerminalTest ν rate j t z.val k y|) besqSpatialVolume := by
  have H := (besqStrictStartTerminalPairing_pos hν rate j hRate hStrict t ht z).1 i k
  have H' := (H.const_mul ((-1:ℝ)^(j-i.val))).abs
  apply H'.congr
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with y hy
  rw [besqSpatialCarry_terminal_eq rate j i hy, besqStrictStartTerminalTest,
    spatialPropagation_positiveExtension_of_pos _ hy]
  have hpos := spatialPropagation_positiveOdd_pos hν rate j i.val (by omega) hRate hStrict hy
  change |(-1:ℝ)^(j-i.val) * (besqArrayOddForward ν rate j i.val y *
    besqStrictStartTerminalScalar ν (rate j) t (z.val k) y)| = _
  rw [← mul_assoc]
  change |besqArrayPositiveOdd ν rate j i.val y *
    besqStrictStartTerminalScalar ν (rate j) t (z.val k) y| = _
  rw [abs_mul,abs_of_pos hpos]

def besqStrictStartPositivePairing (ν : ℝ) (rate : ℕ → ℝ) (j : ℕ)
    (t : Time) (z : Row (j+1)) : Matrix (Fin (j+1)) (Fin (j+1)) ℝ :=
  Matrix.of fun i k => ∫ y, besqSpatialCarry ν rate i.val (2*j) y *
    besqStrictStartTerminalTest ν rate j t z k y ∂besqSpatialVolume

theorem besqStrictStartSignedPairing_eq {ν : ℝ} (rate : ℕ → ℝ) (j : ℕ) (t : Time) (z : Row (j+1)) :
    virtualSignedPairing besqSpatialSign besqSpatialBirth (Fin.last (2*j))
      (besqStrictStartPositivePairing ν rate j t z) = besqStrictStartTerminalPairing ν rate j t z := by
  ext i k
  change (besqSpatialSign (besqSpatialBirth i) * besqSpatialSign (Fin.last (2*j))) *
    (∫ y, besqSpatialCarry ν rate i.val (2*j) y * besqStrictStartTerminalTest ν rate j t z k y
      ∂besqSpatialVolume) =
      ∫ y, besqArrayOddForward ν rate j i.val y * besqStrictStartTerminalScalar ν (rate j) t (z k) y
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
  rw [besqSpatialCarry_terminal_eq rate j i hy, besqStrictStartTerminalTest,
    spatialPropagation_positiveExtension_of_pos _ hy]
  simp only [besqSpatialSign, besqSpatialBirth, Fin.val_last, hi, hj, hs, besqArrayPositiveOdd]
  rw [← mul_assoc, ← mul_assoc, ← mul_pow]
  norm_num


def besqStrictStartUnsignedBackward (ν : ℝ) (rate : ℕ → ℝ) (j : ℕ)
    (t : Time) (z : Row (j+1)) (a : Fin (2*j+1)) (k : Fin (j+1)) (x : ℝ) : ℝ :=
  spatialRawBackward (besqArrayPhysicalWeight ν rate 0) (2*j)
    (besqStrictStartTerminalTest ν rate j t z k) a.val x

def besqStrictStartSignedBackward (ν : ℝ) (rate : ℕ → ℝ) (j : ℕ)
    (t : Time) (z : Row (j+1)) : Fin (2*j+1) → Fin (j+1) → ℝ → ℝ :=
  virtualSignedBackward besqSpatialSign (Fin.last (2*j)) (besqStrictStartUnsignedBackward ν rate j t z)

def besqStrictStartSpatialKernel (ν : ℝ) (rate : ℕ → ℝ) (j : ℕ)
    (t : Time) (z : Row (j+1)) (a : Fin (2*j+1)) (x : ℝ) (b : Fin (2*j+1)) (y : ℝ) : ℝ :=
  virtualExtendedKernel
    (virtualBiorthogonalColumn (besqStrictStartSignedBackward ν rate j t z)
      (besqStrictStartTerminalPairing ν rate j t z))
    (besqSpatialSignedForward ν rate j) (besqSpatialSignedPropagation ν rate j) a b x y

theorem besqStrictStartUnsigned_rawLaws {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (hRate : ∀ r, 0 ≤ rate r) (j : ℕ)
    (hStrict : ∀ r s, r < s → s ≤ j → rate r < rate s)
    (t : Time) (ht : 0 < t) (z : Chamber (j+1)) :
    RawVirtualKernelProductLaws besqSpatialVolume besqSpatialBirth
      (besqStrictStartUnsignedBackward ν rate j t z.val)
      (besqSpatialUnsignedForward ν rate j) (besqSpatialUnsignedPropagation ν rate j)
      (besqStrictStartPositivePairing ν rate j t z.val) := by
  exact spatialRawKernelProductLaws_of_zero_birth (besqArrayPhysicalWeight ν rate 0)
    (besqSpatialPhysicalWeight_measurable hν rate hRate)
    (besqSpatialPhysicalWeight_continuousOn hν rate hRate)
    besqSpatialBirth (fun i => besqSpatialCarry ν rate i.val)
    (fun i => besqSpatialForwardData hν rate j i (fun k _ => hRate k) hStrict)
    (besqStrictStartTerminalTest ν rate j t z.val)
    (fun k => besqStrictStartTerminalTest_measurable hν rate j t z.val k)
    (fun i k => besqStrictStartTerminal_abs_pair hν rate j i (fun k _ => hRate k)
      hStrict t ht z k) 0 rfl

theorem besqStrictStartSpatialKernel_productLaws {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (hRate : ∀ r, 0 ≤ rate r) (j : ℕ)
    (hStrict : ∀ r s, r < s → s ≤ j → rate r < rate s)
    (t : Time) (ht : 0 < t) (z : Chamber (j+1)) :
    VirtualKernelProductLaws besqSpatialVolume besqSpatialBirth
      (virtualBiorthogonalColumn (besqStrictStartSignedBackward ν rate j t z.val)
        (besqStrictStartTerminalPairing ν rate j t z.val))
      (besqSpatialSignedForward ν rate j) (besqSpatialSignedPropagation ν rate j) := by
  have H := (besqStrictStartUnsigned_rawLaws hν rate hRate j hStrict t ht z).withSigns
    besqSpatialSign besqSpatialSign_sq (Fin.last (2*j))
  rw [besqStrictStartSignedPairing_eq] at H
  exact H.normalize (isUnit_iff_ne_zero.mpr
    (besqStrictStartTerminalPairing_pos hν rate j (fun i _ => hRate i) hStrict t ht z).2.ne')

theorem besqStrictStartSignedBackward_at_terminal (ν : ℝ) (rate : ℕ → ℝ) (j : ℕ)
    (t : Time) (z : Row (j+1)) (k : Fin (j+1)) {y : ℝ} (hy : 0 < y) :
    besqStrictStartSignedBackward ν rate j t z (Fin.last (2*j)) k y =
      besqStrictStartTerminalScalar ν (rate j) t (z k) y := by
  rw [besqStrictStartSignedBackward,virtualSignedBackward,besqSpatialSign_sq,one_mul]
  simp [besqStrictStartUnsignedBackward,spatialRawBackward,hy,besqStrictStartTerminalTest]

theorem besqStrictStartSpatialKernel_zero_of_nonpositive_left (ν : ℝ) (rate : ℕ → ℝ)
    (j : ℕ) (t : Time) (z : Row (j+1)) (a b : Fin (2*j+1)) {x y : ℝ} (hx : x ≤ 0) :
    besqStrictStartSpatialKernel ν rate j t z a x b y = 0 := by
  unfold besqStrictStartSpatialKernel virtualExtendedKernel virtualKernelCorrection virtualBiorthogonalColumn
  simp [besqStrictStartSignedBackward,virtualSignedBackward,besqStrictStartUnsignedBackward,
    spatialRawBackward,besqSpatialSignedPropagation,virtualSignedPropagation,
    besqSpatialUnsignedPropagation,spatialRawPropagation,spatialChain,not_lt.mpr hx]

theorem measurable_besqStrictStartSpatialKernel_fixed {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (hRate : ∀ r, 0 ≤ rate r) (j : ℕ)
    (hStrict : ∀ r s, r < s → s ≤ j → rate r < rate s)
    (t : Time) (z : Row (j+1)) (a b : Fin (2*j+1)) :
    Measurable (fun p : ℝ×ℝ => besqStrictStartSpatialKernel ν rate j t z a p.1 b p.2) := by
  have hm := besqSpatialPhysicalWeight_measurable hν rate hRate
  have hB (k : Fin (j+1)) : Measurable (besqStrictStartSignedBackward ν rate j t z a k) :=
    measurable_const.mul (measurable_spatialRawBackward _ hm _ _ _
      (besqStrictStartTerminalTest_measurable hν rate j t z k))
  have hF (i : Fin (j+1)) : Measurable (besqSpatialSignedForward ν rate j b i) :=
    measurable_const.mul (measurable_spatialBornForward (N := 2*j)
      (besqArrayPhysicalWeight ν rate 0) (fun k => (besqSpatialBirth k).val)
      (fun k => besqSpatialCarry ν rate k.val)
      (fun k => besqSpatialForwardData hν rate j k (fun p _ => hRate p) hStrict)
      b.val (by omega) i)
  have hP : Measurable (fun p : ℝ×ℝ => besqSpatialSignedPropagation ν rate j a b p.1 p.2) :=
    measurable_const.mul (measurable_uncurry_spatialRawPropagation _ hm a.val b.val)
  simp_rw [besqStrictStartSpatialKernel,virtualExtendedKernel_biorthogonal_eq_sum]
  apply Measurable.sub _ hP
  apply Finset.measurable_sum
  intro k _
  apply Finset.measurable_sum
  intro i _
  exact ((hB k).comp measurable_fst |>.mul measurable_const).mul ((hF i).comp measurable_snd)

end MatrixBMDrift.AppendixB
