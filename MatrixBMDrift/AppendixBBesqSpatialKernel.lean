module

public import MatrixBMDrift.AppendixBBesqSpatialActualData
public import MatrixBMDrift.AppendixBBesqSpatialRawLaws

/-! The concrete extended kernel of the spatial alternating BESQ array.
Its physical propagators are the cumulative adjacent threshold transfers
and its finite correction is the inverse pairing of actual terminal jets. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Matrix
open scoped BigOperators ENNReal Classical

namespace MatrixBMDrift.AppendixB

def besqSpatialUnsignedForward (ν : ℝ) (rate : ℕ → ℝ) (j : ℕ)
    (a : Fin (2*j+1)) (i : Fin (j+1)) (x : ℝ) : ℝ :=
  spatialBornForward (fun k => (besqSpatialBirth k).val)
    (fun k => besqSpatialCarry ν rate k.val) a.val i x

def besqSpatialUnsignedBackward (ν : ℝ) (rate : ℕ → ℝ) (j : ℕ) (t : Time)
    (a : Fin (2*j+1)) (k : Fin (j+1)) (x : ℝ) : ℝ :=
  spatialRawBackward (besqArrayPhysicalWeight ν rate 0) (2*j)
    (besqSpatialTerminalTest ν rate j t k.val) a.val x

def besqSpatialUnsignedPropagation (ν : ℝ) (rate : ℕ → ℝ) (j : ℕ)
    (a b : Fin (2*j+1)) (x y : ℝ) : ℝ :=
  spatialRawPropagation (besqArrayPhysicalWeight ν rate 0) a.val b.val x y

def besqSpatialSignedForward (ν : ℝ) (rate : ℕ → ℝ) (j : ℕ) :
    Fin (2*j+1) → Fin (j+1) → ℝ → ℝ :=
  virtualSignedForward besqSpatialSign besqSpatialBirth (besqSpatialUnsignedForward ν rate j)

def besqSpatialSignedBackward (ν : ℝ) (rate : ℕ → ℝ) (j : ℕ) (t : Time) :
    Fin (2*j+1) → Fin (j+1) → ℝ → ℝ :=
  virtualSignedBackward besqSpatialSign (Fin.last (2*j)) (besqSpatialUnsignedBackward ν rate j t)

def besqSpatialSignedPropagation (ν : ℝ) (rate : ℕ → ℝ) (j : ℕ) :
    Fin (2*j+1) → Fin (2*j+1) → ℝ → ℝ → ℝ :=
  virtualSignedPropagation besqSpatialSign (besqSpatialUnsignedPropagation ν rate j)

/-- The concrete signed extended kernel, with literal source, terminal
and causal components. -/
def besqSpatialKernel (ν : ℝ) (rate : ℕ → ℝ) (j : ℕ) (t : Time)
    (a : Fin (2*j+1)) (x : ℝ) (b : Fin (2*j+1)) (y : ℝ) : ℝ :=
  virtualExtendedKernel
    (virtualBiorthogonalColumn (besqSpatialSignedBackward ν rate j t)
      (besqArrayTerminalPairing ν rate j t))
    (besqSpatialSignedForward ν rate j)
    (besqSpatialSignedPropagation ν rate j) a b x y

/-- The real physical cumulative laws with the exact unnormalized pairings. -/
theorem besqSpatialUnsigned_rawLaws {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (hRate : ∀ r, 0 ≤ rate r) (j : ℕ)
    (hStrict : ∀ r s, r < s → s ≤ j → rate r < rate s) (t : Time) (ht : 0 < t) :
    RawVirtualKernelProductLaws besqSpatialVolume besqSpatialBirth
      (besqSpatialUnsignedBackward ν rate j t)
      (besqSpatialUnsignedForward ν rate j)
      (besqSpatialUnsignedPropagation ν rate j)
      (besqSpatialPositivePairing ν rate j t) := by
  let w := besqArrayPhysicalWeight ν rate 0
  exact spatialRawKernelProductLaws_of_zero_birth w
    (besqSpatialPhysicalWeight_measurable hν rate hRate)
    (besqSpatialPhysicalWeight_continuousOn hν rate hRate)
    besqSpatialBirth (fun i => besqSpatialCarry ν rate i.val)
    (fun i => besqSpatialForwardData hν rate j i (fun k _ => hRate k) hStrict)
    (fun k => besqSpatialTerminalTest ν rate j t k.val)
    (fun k => besqSpatialTerminalTest_measurable hν rate j t ht k.val)
    (fun i k => besqSpatialTerminal_abs_pair hν rate j i (fun k _ => hRate k)
      hStrict t ht k.val) 0 rfl

/-- The actual signed real links and terminal data satisfy all five
integrable scalar transfer identities in the biorthogonal normalization. -/
theorem besqSpatialKernel_productLaws {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (hRate : ∀ r, 0 ≤ rate r) (j : ℕ)
    (hStrict : ∀ r s, r < s → s ≤ j → rate r < rate s) (t : Time) (ht : 0 < t) :
    VirtualKernelProductLaws besqSpatialVolume besqSpatialBirth
      (virtualBiorthogonalColumn (besqSpatialSignedBackward ν rate j t)
        (besqArrayTerminalPairing ν rate j t))
      (besqSpatialSignedForward ν rate j) (besqSpatialSignedPropagation ν rate j) := by
  have hRaw := (besqSpatialUnsigned_rawLaws hν rate hRate j hStrict t ht).withSigns
    besqSpatialSign besqSpatialSign_sq (Fin.last (2*j))
  rw [besqSpatialSignedPairing_eq rate j t] at hRaw
  exact hRaw.normalize (isUnit_iff_ne_zero.mpr
    (besqArrayTerminalPairing_pos hν rate j (fun i _ => hRate i) hStrict t ht).2.ne')

theorem besqSpatialSignedForward_at_birth (ν : ℝ) (rate : ℕ → ℝ) (j : ℕ)
    (i : Fin (j+1)) {x : ℝ} (hx : 0 < x) :
    besqSpatialSignedForward ν rate j (besqSpatialBirth i) i x = 1 := by
  rw [besqSpatialSignedForward, virtualSignedForward, besqSpatialSign_sq, one_mul]
  change spatialBornForward (fun k : Fin (j+1) => 2*k.val) (fun k =>
    besqSpatialCarry ν rate k.val) (2*i.val) i x = 1
  simp only [spatialBornForward, le_refl, hx, and_self, ite_true]
  exact besqSpatialCarry_birth ν rate i.val hx

theorem besqSpatialSignedBackward_at_terminal (ν : ℝ) (rate : ℕ → ℝ) (j : ℕ)
    (t : Time) (k : Fin (j+1)) {y : ℝ} (hy : 0 < y) :
    besqSpatialSignedBackward ν rate j t (Fin.last (2*j)) k y =
      besqArrayTerminalScalar ν (rate j) t k.val y := by
  rw [besqSpatialSignedBackward, virtualSignedBackward, besqSpatialSign_sq, one_mul]
  simp [besqSpatialUnsignedBackward, spatialRawBackward, hy, besqSpatialTerminalTest]

private theorem besqSpatialSign_adjacent {m : ℕ} (a : Fin m) :
    besqSpatialSign a.castSucc * besqSpatialSign a.succ =
      if a.val % 2 = 0 then 1 else -1 := by
  unfold besqSpatialSign
  simp only [Fin.val_castSucc, Fin.val_succ]
  by_cases h : a.val%2=0
  · have he : (a.val+1)/2 = a.val/2 := by omega
    rw [he, ite_eq_left h, ← mul_pow]
    norm_num
  · have he : (a.val+1)/2 = a.val/2+1 := by omega
    rw [he, ite_eq_right h, pow_succ, ← mul_assoc, ← mul_pow]
    norm_num

/-- The adjacent propagation is the literal paper's equal threshold and
the negative unequal threshold. Their weak versions differ from the
strict versions only on the discarded adjacent ties. -/
theorem besqSpatialSignedPropagation_adjacent {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (hRate : ∀ r, 0 ≤ rate r) (j : ℕ) (a : Fin (2*j))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    besqSpatialSignedPropagation ν rate j a.castSucc a.succ x y =
      (if a.val%2=0 then
        besqArrayEqualWeight ν (rate (a.val/2)) (rate (a.val/2+1)) x
      else
        -besqArrayUnequalWeight ν (rate (a.val/2+1)) x) * (if x ≤ y then 1 else 0) := by
  rw [besqSpatialSignedPropagation, virtualSignedPropagation, besqSpatialSign_adjacent]
  have ha : a.castSucc.val < a.succ.val := by simp
  have hz : a.succ.val-a.castSucc.val-1 = 0 := by simp
  simp only [besqSpatialUnsignedPropagation, spatialRawPropagation, ha, hz, ite_true,
    spatialChain, hx, hy, and_self, spatialChainNN, spatialThresholdNN]
  rw [show a.castSucc.val = a.val from rfl]
  by_cases hxy : x ≤ y
  · rw [ite_eq_left hxy, ite_eq_left hxy, ENNReal.toReal_ofReal
      (besqSpatialPhysicalWeight_pos hν rate hRate a.val hx).le]
    unfold besqArrayPhysicalWeight
    rw [spatialPropagation_positiveExtension_of_pos _ hx]
    by_cases he : a.val % 2 = 0 <;> simp [he]
  · simp [hxy]

theorem besqSpatialKernel_zero_of_nonpositive_left (ν : ℝ) (rate : ℕ → ℝ) (j : ℕ)
    (t : Time) (a b : Fin (2*j+1)) {x y : ℝ} (hx : x ≤ 0) :
    besqSpatialKernel ν rate j t a x b y = 0 := by
  unfold besqSpatialKernel virtualExtendedKernel virtualKernelCorrection virtualBiorthogonalColumn
  simp [besqSpatialSignedBackward, virtualSignedBackward, besqSpatialUnsignedBackward,
    spatialRawBackward, besqSpatialSignedPropagation, virtualSignedPropagation,
    besqSpatialUnsignedPropagation, spatialRawPropagation, spatialChain, not_lt.mpr hx]

/-- Measurability at each pair of levels, hence a jointly measurable
marked kernel after assigning the finite spatial marks. -/
theorem measurable_besqSpatialKernel_fixed {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (hRate : ∀ r, 0 ≤ rate r) (j : ℕ)
    (hStrict : ∀ r s, r < s → s ≤ j → rate r < rate s) (t : Time) (ht : 0 < t)
    (a b : Fin (2*j+1)) :
    Measurable (fun p : ℝ×ℝ => besqSpatialKernel ν rate j t a p.1 b p.2) := by
  have hm := besqSpatialPhysicalWeight_measurable hν rate hRate
  have hB (k : Fin (j+1)) : Measurable (besqSpatialSignedBackward ν rate j t a k) :=
    measurable_const.mul (measurable_spatialRawBackward _ hm _ _ _
      (besqSpatialTerminalTest_measurable hν rate j t ht k.val))
  have hF (i : Fin (j+1)) : Measurable (besqSpatialSignedForward ν rate j b i) :=
    measurable_const.mul (measurable_spatialBornForward (N := 2*j)
      (besqArrayPhysicalWeight ν rate 0) (fun k => (besqSpatialBirth k).val)
      (fun k => besqSpatialCarry ν rate k.val)
      (fun k => besqSpatialForwardData hν rate j k (fun p _ => hRate p) hStrict)
      b.val (by omega) i)
  have hP : Measurable (fun p : ℝ×ℝ => besqSpatialSignedPropagation ν rate j a b p.1 p.2) :=
    measurable_const.mul (measurable_uncurry_spatialRawPropagation _ hm a.val b.val)
  simp_rw [besqSpatialKernel, virtualExtendedKernel_biorthogonal_eq_sum]
  apply Measurable.sub _ hP
  apply Finset.measurable_sum
  intro k _
  apply Finset.measurable_sum
  intro i _
  exact ((hB k).comp measurable_fst |>.mul measurable_const).mul ((hF i).comp measurable_snd)

end MatrixBMDrift.AppendixB
