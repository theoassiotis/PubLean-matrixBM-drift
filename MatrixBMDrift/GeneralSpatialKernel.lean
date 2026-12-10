module

public import MatrixBMDrift.AppendixBBesqSpatialKernelBlocks
public import MatrixBMDrift.AppendixBBesqSpatialMarks

/-! Terminal-independent physical spatial kernel from the minimal local
positive-forward products and actual terminal moments. The carry is defined
by the literal threshold integrals; no transfer identity is assumed. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Matrix
open scoped BigOperators Classical
namespace MatrixBMDrift.AppendixB

/-- A positive physical carry, born as the literal virtual function one. -/
def generalSpatialCarryFrom (w : ℕ → ℝ → ℝ) (b : ℕ) : ℕ → ℝ → ℝ
  | 0 => spatialPropagation_positiveExtension (fun _ => 1)
  | k+1 => positiveThresholdForward (generalSpatialCarryFrom w b k) (w (b+k))

/-- Read a physical carry in the global array level coordinates. -/
def generalSpatialCarry (w : ℕ → ℝ → ℝ) {j : ℕ} (i : Fin (j+1)) (a : ℕ) : ℝ → ℝ :=
  generalSpatialCarryFrom w (2*i.val) (a-2*i.val)

/-- Precisely the local products needed to define a finite physical path
with genuine L1, before any terminal function is chosen. -/
def GeneralSpatialLocalProducts (w : ℕ → ℝ → ℝ) (j : ℕ) : Prop :=
  ∀ i : Fin (j+1), ∀ k < 2*j-2*i.val, ∀ y > 0,
    IntegrableOn (fun x => generalSpatialCarryFrom w (2*i.val) k x * w (2*i.val+k) x)
      (Ioo (0:ℝ) y)

theorem generalSpatialCarryFrom_measurable (w : ℕ → ℝ → ℝ)
    (hm : ∀ k, Measurable (w k)) (b k : ℕ) : Measurable (generalSpatialCarryFrom w b k) := by
  induction k with
  | zero => exact measurable_const.indicator measurableSet_Ioi
  | succ k ih => exact positiveThresholdForward_measurable ih (hm (b+k))

theorem generalSpatialCarryFrom_pos (w : ℕ → ℝ → ℝ)
    (hw : ∀ k x, 0 < x → 0 < w k x) {b N : ℕ}
    (hlocal : ∀ k < N, ∀ y > 0, IntegrableOn
      (fun x => generalSpatialCarryFrom w b k x * w (b+k) x) (Ioo (0:ℝ) y))
    (k : ℕ) (hk : k ≤ N) {x : ℝ} (hx : 0 < x) :
    0 < generalSpatialCarryFrom w b k x := by
  induction k generalizing x with
  | zero => simp [generalSpatialCarryFrom,spatialPropagation_positiveExtension,hx]
  | succ k ih =>
    exact positiveThresholdForward_pos (fun x hx => ih (by omega) hx)
      (hw (b+k)) hx (hlocal k (by omega) x hx)

theorem generalSpatialForwardData (w : ℕ → ℝ → ℝ)
    (hm : ∀ k, Measurable (w k)) (hw : ∀ k x, 0 < x → 0 < w k x)
    (j : ℕ) (hlocal : GeneralSpatialLocalProducts w j) (i : Fin (j+1)) :
    PositiveThresholdForwardData (fun k => w (2*i.val+k))
      (fun k => generalSpatialCarry w i (2*i.val+k)) (2*j-2*i.val) where
  source_measurable k _ := by
    simpa only [generalSpatialCarry,Nat.add_sub_cancel_left] using
      generalSpatialCarryFrom_measurable w hm (2*i.val) k
  source_positive k hk x hx := by
    simp only [generalSpatialCarry,Nat.add_sub_cancel_left]
    exact generalSpatialCarryFrom_pos w hw (hlocal i) k hk hx
  weight_measurable k _ := hm _
  weight_positive k _ x hx := hw _ x hx
  local_integrable k hk y hy := by
    simpa only [generalSpatialCarry,Nat.add_sub_cancel_left] using hlocal i k hk y hy
  forward_eq k _ := by
    simp only [generalSpatialCarry,Nat.add_sub_cancel_left,generalSpatialCarryFrom]

theorem generalSpatialCarry_birth (w : ℕ → ℝ → ℝ) {j : ℕ} (i : Fin (j+1))
    {x : ℝ} (hx : 0 < x) : generalSpatialCarry w i (2*i.val) x = 1 := by
  simp [generalSpatialCarry,generalSpatialCarryFrom,spatialPropagation_positiveExtension,hx]

/-- Genuine absolute terminal products, one for every birth and terminal
column; these are the only global L1 inputs of the physical receiver. -/
def GeneralSpatialTerminalProducts {j : ℕ} (w : ℕ → ℝ → ℝ)
    (g : Fin (j+1) → ℝ → ℝ) : Prop :=
  ∀ i k : Fin (j+1), Integrable (fun y => generalSpatialCarry w i (2*j) y * |g k y|) besqSpatialVolume

def generalSpatialUnsignedForward (w : ℕ → ℝ → ℝ) (j : ℕ)
    (a : Fin (2*j+1)) (i : Fin (j+1)) : ℝ → ℝ :=
  spatialBornForward (fun i => (besqSpatialBirth i).val) (generalSpatialCarry w) a.val i

def generalSpatialUnsignedBackward (w : ℕ → ℝ → ℝ) (j : ℕ)
    (g : Fin (j+1) → ℝ → ℝ) (a : Fin (2*j+1)) (i : Fin (j+1)) : ℝ → ℝ :=
  spatialRawBackward w (2*j) (g i) a.val

def generalSpatialUnsignedPropagation (w : ℕ → ℝ → ℝ) (j : ℕ)
    (a b : Fin (2*j+1)) : ℝ → ℝ → ℝ := spatialRawPropagation w a.val b.val

def generalSpatialPositivePairing (w : ℕ → ℝ → ℝ) (j : ℕ)
    (g : Fin (j+1) → ℝ → ℝ) : Matrix (Fin (j+1)) (Fin (j+1)) ℝ :=
  spatialTerminalMomentMatrix (generalSpatialCarry w) (2*j) g

def generalSpatialPairing (w : ℕ → ℝ → ℝ) (j : ℕ)
    (g : Fin (j+1) → ℝ → ℝ) : Matrix (Fin (j+1)) (Fin (j+1)) ℝ :=
  virtualSignedPairing besqSpatialSign besqSpatialBirth (Fin.last (2*j))
    (generalSpatialPositivePairing w j g)

def generalSpatialForward (w : ℕ → ℝ → ℝ) (j : ℕ) :=
  virtualSignedForward besqSpatialSign besqSpatialBirth (generalSpatialUnsignedForward w j)

def generalSpatialBackward (w : ℕ → ℝ → ℝ) (j : ℕ) (g : Fin (j+1) → ℝ → ℝ) :=
  virtualSignedBackward besqSpatialSign (Fin.last (2*j)) (generalSpatialUnsignedBackward w j g)

def generalSpatialPropagation (w : ℕ → ℝ → ℝ) (j : ℕ) :=
  virtualSignedPropagation besqSpatialSign (generalSpatialUnsignedPropagation w j)

/-- Explicit extended kernel: cumulative physical thresholds plus the
finite inverse of its actual terminal moment matrix. -/
def generalSpatialKernel (w : ℕ → ℝ → ℝ) (j : ℕ) (g : Fin (j+1) → ℝ → ℝ)
    (a : Fin (2*j+1)) (x : ℝ) (b : Fin (2*j+1)) (y : ℝ) : ℝ :=
  virtualExtendedKernel (virtualBiorthogonalColumn (generalSpatialBackward w j g)
    (generalSpatialPairing w j g)) (generalSpatialForward w j) (generalSpatialPropagation w j)
      a b x y

/-- Every raw scalar law follows from local forward L1 and terminal absolute
L1. Chapman, backward propagation and pair identities are conclusions. -/
theorem generalSpatialKernel_rawLaws (w : ℕ → ℝ → ℝ)
    (hm : ∀ k, Measurable (w k)) (hc : ∀ k, ContinuousOn (w k) (Ioi (0:ℝ)))
    (hw : ∀ k x, 0 < x → 0 < w k x) (j : ℕ) (hlocal : GeneralSpatialLocalProducts w j)
    (g : Fin (j+1) → ℝ → ℝ) (hg : ∀ k, Measurable (g k))
    (hterminal : GeneralSpatialTerminalProducts w g) :
    RawVirtualKernelProductLaws besqSpatialVolume besqSpatialBirth
      (generalSpatialBackward w j g) (generalSpatialForward w j) (generalSpatialPropagation w j)
      (generalSpatialPairing w j g) := by
  exact (spatialRawKernelProductLaws_of_zero_birth w hm hc besqSpatialBirth
    (generalSpatialCarry w) (generalSpatialForwardData w hm hw j hlocal) g hg hterminal 0 rfl).withSigns
      besqSpatialSign besqSpatialSign_sq (Fin.last (2*j))

theorem generalSpatialKernel_productLaws (w : ℕ → ℝ → ℝ)
    (hm : ∀ k, Measurable (w k)) (hc : ∀ k, ContinuousOn (w k) (Ioi (0:ℝ)))
    (hw : ∀ k x, 0 < x → 0 < w k x) (j : ℕ) (hlocal : GeneralSpatialLocalProducts w j)
    (g : Fin (j+1) → ℝ → ℝ) (hg : ∀ k, Measurable (g k))
    (hterminal : GeneralSpatialTerminalProducts w g) (hG : (generalSpatialPairing w j g).det ≠ 0) :
    VirtualKernelProductLaws besqSpatialVolume besqSpatialBirth
      (virtualBiorthogonalColumn (generalSpatialBackward w j g) (generalSpatialPairing w j g))
      (generalSpatialForward w j) (generalSpatialPropagation w j) :=
  (generalSpatialKernel_rawLaws w hm hc hw j hlocal g hg hterminal).normalize (isUnit_iff_ne_zero.mpr hG)


theorem generalSpatialForward_at_birth (w : ℕ → ℝ → ℝ) (j : ℕ)
    (i : Fin (j+1)) {x : ℝ} (hx : 0 < x) :
    generalSpatialForward w j (besqSpatialBirth i) i x = 1 := by
  rw [generalSpatialForward,virtualSignedForward,besqSpatialSign_sq,one_mul]
  change spatialBornForward (fun k : Fin (j+1) => 2*k.val) (generalSpatialCarry w)
    (2*i.val) i x = 1
  simp only [spatialBornForward,le_refl,hx,and_self,ite_true]
  exact generalSpatialCarry_birth w i hx

theorem generalSpatialBackward_at_terminal (w : ℕ → ℝ → ℝ) (j : ℕ)
    (g : Fin (j+1) → ℝ → ℝ) (k : Fin (j+1)) {y : ℝ} (hy : 0 < y) :
    generalSpatialBackward w j g (Fin.last (2*j)) k y = g k y := by
  rw [generalSpatialBackward,virtualSignedBackward,besqSpatialSign_sq,one_mul]
  simp [generalSpatialUnsignedBackward,spatialRawBackward,hy]

private theorem generalSpatialSign_adjacent {m : ℕ} (a : Fin m) :
    besqSpatialSign a.castSucc * besqSpatialSign a.succ =
      if a.val % 2 = 0 then 1 else -1 := by
  unfold besqSpatialSign
  simp only [Fin.val_castSucc,Fin.val_succ]
  by_cases h : a.val%2=0
  · have he : (a.val+1)/2 = a.val/2 := by omega
    rw [he,ite_eq_left h,← mul_pow]
    norm_num
  · have he : (a.val+1)/2 = a.val/2+1 := by omega
    rw [he,ite_eq_right h,pow_succ,← mul_assoc,← mul_pow]
    norm_num

theorem generalSpatialPropagation_adjacent (w : ℕ → ℝ → ℝ)
    (hw : ∀ k x, 0 < x → 0 ≤ w k x) (j : ℕ) (a : Fin (2*j))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    generalSpatialPropagation w j a.castSucc a.succ x y =
      (if a.val%2=0 then w a.val x else -w a.val x) * (if x ≤ y then 1 else 0) := by
  rw [generalSpatialPropagation,virtualSignedPropagation,generalSpatialSign_adjacent]
  have ha : a.castSucc.val < a.succ.val := by simp
  have hz : a.succ.val-a.castSucc.val-1 = 0 := by simp
  simp only [generalSpatialUnsignedPropagation,spatialRawPropagation,ha,hz,ite_true,
    spatialChain,hx,hy,and_self,spatialChainNN,spatialThresholdNN]
  rw [show a.castSucc.val = a.val from rfl]
  by_cases hxy : x ≤ y
  · rw [ite_eq_left hxy,ite_eq_left hxy,ENNReal.toReal_ofReal (hw a.val x hx)]
    by_cases he : a.val%2=0 <;> simp [he]
  · simp [hxy]

theorem generalSpatialKernel_zero_of_nonpositive_left (w : ℕ → ℝ → ℝ) (j : ℕ)
    (g : Fin (j+1) → ℝ → ℝ) (a b : Fin (2*j+1)) {x y : ℝ} (hx : x ≤ 0) :
    generalSpatialKernel w j g a x b y = 0 := by
  unfold generalSpatialKernel virtualExtendedKernel virtualKernelCorrection virtualBiorthogonalColumn
  simp [generalSpatialBackward,virtualSignedBackward,generalSpatialUnsignedBackward,
    spatialRawBackward,generalSpatialPropagation,virtualSignedPropagation,
    generalSpatialUnsignedPropagation,spatialRawPropagation,spatialChain,not_lt.mpr hx]

theorem measurable_generalSpatialKernel_fixed (w : ℕ → ℝ → ℝ)
    (hm : ∀ k, Measurable (w k)) (hw : ∀ k x, 0 < x → 0 < w k x)
    (j : ℕ) (hlocal : GeneralSpatialLocalProducts w j)
    (g : Fin (j+1) → ℝ → ℝ) (hg : ∀ k, Measurable (g k)) (a b : Fin (2*j+1)) :
    Measurable (fun p : ℝ×ℝ => generalSpatialKernel w j g a p.1 b p.2) := by
  have hB (k : Fin (j+1)) : Measurable (generalSpatialBackward w j g a k) :=
    measurable_const.mul (measurable_spatialRawBackward _ hm _ _ _ (hg k))
  have hF (i : Fin (j+1)) : Measurable (generalSpatialForward w j b i) :=
    measurable_const.mul (measurable_spatialBornForward (N := 2*j) w
      (fun k => (besqSpatialBirth k).val) (generalSpatialCarry w)
      (generalSpatialForwardData w hm hw j hlocal) b.val (by omega) i)
  have hP : Measurable (fun p : ℝ×ℝ => generalSpatialPropagation w j a b p.1 p.2) :=
    measurable_const.mul (measurable_uncurry_spatialRawPropagation _ hm a.val b.val)
  simp_rw [generalSpatialKernel,virtualExtendedKernel_biorthogonal_eq_sum]
  apply Measurable.sub _ hP
  apply Finset.measurable_sum
  intro k _
  apply Finset.measurable_sum
  intro i _
  exact ((hB k).comp measurable_fst |>.mul measurable_const).mul ((hF i).comp measurable_snd)

end MatrixBMDrift.AppendixB
