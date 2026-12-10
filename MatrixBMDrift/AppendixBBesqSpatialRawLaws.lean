module

public import MatrixBMDrift.AppendixBBesqSpatialRawPairing

/-! # Complete unsigned virtual laws from positive spatial carry data

All pair, propagation, and Chapman products below are genuine real L1
identities on the positive scalar carrier. The global positive anchor is
independent of the source births and is used only for backward absolute L1.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Matrix

namespace MatrixBMDrift.AppendixB

/-- The single terminal moment matrix for the raw spatial backward columns. -/
def spatialTerminalMomentMatrix {n : ℕ} (F : Fin n → ℕ → ℝ → ℝ)
    (N : ℕ) (g : Fin n → ℝ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ y, F i N y * g j y ∂besqSpatialVolume

/-- Birth-shifted positive carry data and actual absolute terminal moments
give the full raw virtual product laws on every level of the finite path.
No pair identity, backward identity, or Chapman identity is an input. -/
theorem spatialRawKernelProductLaws {n N : ℕ}
    (w : ℕ → ℝ → ℝ) (hm : ∀ i, Measurable (w i))
    (hc : ∀ i, ContinuousOn (w i) (Ioi (0:ℝ)))
    (birth : Fin n → Fin (N+1)) (F : Fin n → ℕ → ℝ → ℝ)
    (H : ∀ i, PositiveThresholdForwardData (fun k => w ((birth i).val+k))
      (fun k => F i ((birth i).val+k)) (N-(birth i).val))
    (g : Fin n → ℝ → ℝ) (hg : ∀ j, Measurable (g j))
    (hterminal : ∀ i j, Integrable (fun y => F i N y * |g j y|) besqSpatialVolume)
    (A : ℕ → ℝ → ℝ) (HA : PositiveThresholdForwardData w A N)
    (hanchor : ∀ j, Integrable (fun y => A N y * |g j y|) besqSpatialVolume) :
    RawVirtualKernelProductLaws besqSpatialVolume birth
      (fun a i => spatialRawBackward w N (g i) a.val)
      (fun a => spatialBornForward (fun i => (birth i).val) F a.val)
      (fun s t => spatialRawPropagation w s.val t.val)
      (spatialTerminalMomentMatrix F N g) := by
  constructor
  · intro t i hi v
    have hb : ¬ (birth i).val ≤ t.val := hi
    simp [spatialBornForward, hb]
  · intro s t hst u v
    exact spatialRawPropagation_causal w s.val t.val hst u v
  · intro a i j
    exact spatialBornForward_backward_pair w hm hc N (fun i => (birth i).val)
      (fun i => Nat.le_of_lt_succ (birth i).isLt) F H a.val
      (Nat.le_of_lt_succ a.isLt) i (g j) (hg j) (hterminal i j)
  · intro s a hsa i u
    exact HA.spatialRawBackward_propagation hm hc s.val a.val hsa
      (Nat.le_of_lt_succ a.isLt) (g i) (hg i) (hanchor i) u
  · intro a t hat i v
    exact spatialBornForward_propagation w hm hc N (fun i => (birth i).val) F H
      a.val t.val hat (Nat.le_of_lt_succ t.isLt) i v
  · intro s a t hsa hat u v
    exact spatialRawPropagation_chapman w hm hc s.val a.val t.val hsa hat u v

/-- The bundled raw receiver, under its virtual-kernel API name. -/
alias spatialRawVirtualKernelProductLaws := spatialRawKernelProductLaws

/-- An invertible actual terminal moment matrix normalizes the cumulative
backward columns and yields the complete virtual kernel product contract. -/
theorem spatialBiorthogonalKernelProductLaws {n N : ℕ}
    (w : ℕ → ℝ → ℝ) (hm : ∀ i, Measurable (w i))
    (hc : ∀ i, ContinuousOn (w i) (Ioi (0:ℝ)))
    (birth : Fin n → Fin (N+1)) (F : Fin n → ℕ → ℝ → ℝ)
    (H : ∀ i, PositiveThresholdForwardData (fun k => w ((birth i).val+k))
      (fun k => F i ((birth i).val+k)) (N-(birth i).val))
    (g : Fin n → ℝ → ℝ) (hg : ∀ j, Measurable (g j))
    (hterminal : ∀ i j, Integrable (fun y => F i N y * |g j y|) besqSpatialVolume)
    (A : ℕ → ℝ → ℝ) (HA : PositiveThresholdForwardData w A N)
    (hanchor : ∀ j, Integrable (fun y => A N y * |g j y|) besqSpatialVolume)
    (hG : IsUnit (spatialTerminalMomentMatrix F N g).det) :
    VirtualKernelProductLaws besqSpatialVolume birth
      (virtualBiorthogonalColumn
        (fun a i => spatialRawBackward w N (g i) a.val)
        (spatialTerminalMomentMatrix F N g))
      (fun a => spatialBornForward (fun i => (birth i).val) F a.val)
      (fun s t => spatialRawPropagation w s.val t.val) :=
  (spatialRawKernelProductLaws w hm hc birth F H g hg hterminal A HA hanchor).normalize hG

/-- A source born at zero itself supplies the independent-anchor receiver.
Thus a family of actual terminal moments suffices without separate anchor data. -/
theorem spatialRawKernelProductLaws_of_zero_birth {n N : ℕ}
    (w : ℕ → ℝ → ℝ) (hm : ∀ i, Measurable (w i))
    (hc : ∀ i, ContinuousOn (w i) (Ioi (0:ℝ)))
    (birth : Fin n → Fin (N+1)) (F : Fin n → ℕ → ℝ → ℝ)
    (H : ∀ i, PositiveThresholdForwardData (fun k => w ((birth i).val+k))
      (fun k => F i ((birth i).val+k)) (N-(birth i).val))
    (g : Fin n → ℝ → ℝ) (hg : ∀ j, Measurable (g j))
    (hterminal : ∀ i j, Integrable (fun y => F i N y * |g j y|) besqSpatialVolume)
    (i₀ : Fin n) (hi₀ : (birth i₀).val = 0) :
    RawVirtualKernelProductLaws besqSpatialVolume birth
      (fun a i => spatialRawBackward w N (g i) a.val)
      (fun a => spatialBornForward (fun i => (birth i).val) F a.val)
      (fun s t => spatialRawPropagation w s.val t.val)
      (spatialTerminalMomentMatrix F N g) := by
  have HA : PositiveThresholdForwardData w (F i₀) N := by
    simpa only [hi₀, Nat.zero_add, Nat.sub_zero] using H i₀
  exact spatialRawKernelProductLaws w hm hc birth F H g hg hterminal (F i₀) HA (hterminal i₀)

end MatrixBMDrift.AppendixB
