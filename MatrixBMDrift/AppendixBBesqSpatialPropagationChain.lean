module

public import MatrixBMDrift.AppendixBBesqSpatialPropagation

/-! Finite physical backward chains receive a single absolute terminal pairing.
The forward data are scalar identities, positivity, measurability, and local L1;
no backward identities or global intermediate moments are assumed. -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace MatrixBMDrift.AppendixB

/-- Successive backward physical links, with the last link applied first. -/
def positiveThresholdBackwardChain (w : ℕ → ℝ → ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, g => g
  | n+1, g => positiveThresholdBackwardChain w n (positiveThresholdBackward (w n) g)

/-- The same finite path can be read from its first physical link. -/
theorem positiveThresholdBackwardChain_head (w : ℕ → ℝ → ℝ) (n : ℕ) (g : ℝ → ℝ) :
    positiveThresholdBackwardChain w (n+1) g =
      positiveThresholdBackward (w 0)
        (positiveThresholdBackwardChain (fun k => w (k+1)) n g) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    change positiveThresholdBackwardChain w (n+1)
      (positiveThresholdBackward (w (n+1)) g) = _
    rw [ih]
    rfl

/-- Finite forward input data, independently checkable from scalar formulas. -/
structure PositiveThresholdForwardData (w F : ℕ → ℝ → ℝ) (n : ℕ) : Prop where
  source_measurable : ∀ k ≤ n, Measurable (F k)
  source_positive : ∀ k ≤ n, ∀ x > 0, 0 < F k x
  weight_measurable : ∀ k < n, Measurable (w k)
  weight_positive : ∀ k < n, ∀ x > 0, 0 < w k x
  local_integrable : ∀ k < n, ∀ y > 0,
    IntegrableOn (fun x => F k x * w k x) (Ioo (0:ℝ) y)
  forward_eq : ∀ k < n, F (k+1) = positiveThresholdForward (F k) (w k)

namespace PositiveThresholdForwardData

/-- Discarding the final link retains all earlier scalar input data. -/
theorem truncate {w F : ℕ → ℝ → ℝ} {n : ℕ}
    (H : PositiveThresholdForwardData w F (n+1)) : PositiveThresholdForwardData w F n where
  source_measurable k hk := H.source_measurable k (hk.trans (Nat.le_succ n))
  source_positive k hk := H.source_positive k (hk.trans (Nat.le_succ n))
  weight_measurable k hk := H.weight_measurable k (hk.trans (Nat.lt_succ_self n))
  weight_positive k hk := H.weight_positive k (hk.trans (Nat.lt_succ_self n))
  local_integrable k hk := H.local_integrable k (hk.trans (Nat.lt_succ_self n))
  forward_eq k hk := H.forward_eq k (hk.trans (Nat.lt_succ_self n))

/-- A consecutive window of forward scalar data. -/
theorem window {w F : ℕ → ℝ → ℝ} {N a n : ℕ}
    (H : PositiveThresholdForwardData w F N) (h : a+n ≤ N) :
    PositiveThresholdForwardData (fun k => w (a+k)) (fun k => F (a+k)) n where
  source_measurable k hk := H.source_measurable (a+k) (by omega)
  source_positive k hk := H.source_positive (a+k) (by omega)
  weight_measurable k hk := H.weight_measurable (a+k) (by omega)
  weight_positive k hk := H.weight_positive (a+k) (by omega)
  local_integrable k hk := H.local_integrable (a+k) (by omega)
  forward_eq k hk := by simpa only [Nat.add_assoc] using H.forward_eq (a+k) (by omega)

/-- Every intermediate backward column is measurable. -/
theorem backward_measurable {w F : ℕ → ℝ → ℝ} {n : ℕ}
    (H : PositiveThresholdForwardData w F n) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (positiveThresholdBackwardChain w n g) := by
  induction n generalizing g with
  | zero => exact hg
  | succ n ih =>
    exact ih H.truncate
      (positiveThresholdBackward_measurable (H.weight_measurable n (Nat.lt_succ_self n)) hg)

/-- Every signed physical backward chain is L1 against its initial source,
and the exact signed pairing is the original terminal pairing. -/
theorem backward_pairing {w F : ℕ → ℝ → ℝ} {n : ℕ}
    (H : PositiveThresholdForwardData w F n) {g : ℝ → ℝ} (hg : Measurable g)
    (hterminal : IntegrableOn (fun y => F n y * |g y|) (Ioi (0:ℝ))) :
    IntegrableOn (fun x => F 0 x * positiveThresholdBackwardChain w n g x)
      (Ioi (0:ℝ)) ∧
    (∫ x in Ioi (0:ℝ), F 0 x * positiveThresholdBackwardChain w n g x) =
      ∫ y in Ioi (0:ℝ), F n y * g y := by
  induction n generalizing g with
  | zero =>
    constructor
    · change IntegrableOn (fun x => F 0 x * g x) (Ioi (0:ℝ))
      apply hterminal.mono' ((H.source_measurable 0 (by omega)).aestronglyMeasurable.mul
        hg.aestronglyMeasurable)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      change ‖F 0 x * g x‖ ≤ F 0 x * |g x|
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (H.source_positive 0 (by omega) x hx).le]
    · rfl
  | succ n ih =>
    have hn : n < n+1 := Nat.lt_succ_self n
    have ht : IntegrableOn
        (fun y => positiveThresholdForward (F n) (w n) y * |g y|) (Ioi (0:ℝ)) := by
      rw [← H.forward_eq n hn]
      exact hterminal
    have hb := positiveThresholdBackward_absolute_integrable
      (H.source_measurable n (by omega)) (H.weight_measurable n hn) hg
      (fun x hx => (H.source_positive n (by omega) x hx).le)
      (fun x hx => (H.weight_positive n hn x hx).le) (H.local_integrable n hn) ht
    have hstep := positiveThresholdTransfer_backward_pairing
      (H.source_measurable n (by omega)) (H.weight_measurable n hn) hg
      (fun x hx => (H.source_positive n (by omega) x hx).le)
      (fun x hx => (H.weight_positive n hn x hx).le) (H.local_integrable n hn) ht
    have hi := ih H.truncate (positiveThresholdBackward_measurable (H.weight_measurable n hn) hg) hb
    refine ⟨hi.1, hi.2.trans ?_⟩
    change (∫ x in Ioi (0:ℝ), F n x * positiveThresholdBackward (w n) g x) = _
    rw [H.forward_eq n hn]
    exact hstep.2

/-- The positive chain applied to the absolute terminal column has exactly
the same finite total mass as the terminal absolute forward pairing. -/
theorem backward_absolute_pairing {w F : ℕ → ℝ → ℝ} {n : ℕ}
    (H : PositiveThresholdForwardData w F n) {g : ℝ → ℝ} (hg : Measurable g)
    (hterminal : IntegrableOn (fun y => F n y * |g y|) (Ioi (0:ℝ))) :
    IntegrableOn (fun x => F 0 x * positiveThresholdBackwardChain w n (fun y => |g y|) x)
      (Ioi (0:ℝ)) ∧
    (∫ x in Ioi (0:ℝ), F 0 x * positiveThresholdBackwardChain w n (fun y => |g y|) x) =
      ∫ y in Ioi (0:ℝ), F n y * |g y| := by
  apply H.backward_pairing (by simpa only [Real.norm_eq_abs] using hg.norm)
  simpa only [abs_abs] using hterminal

/-- The first physical integral of every finite backward path is genuinely
absolutely integrable at each positive start, rather than just almost everywhere. -/
theorem backward_integrable {w F : ℕ → ℝ → ℝ} {n : ℕ}
    (H : PositiveThresholdForwardData w F (n+1)) {g : ℝ → ℝ} (hg : Measurable g)
    (hterminal : IntegrableOn (fun y => F (n+1) y * |g y|) (Ioi (0:ℝ)))
    {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun y => positiveThresholdTransfer (w 0) x y *
      positiveThresholdBackwardChain (fun k => w (k+1)) n g y) (Ioi (0:ℝ)) ∧
    positiveThresholdBackwardChain w (n+1) g x =
      ∫ y in Ioi (0:ℝ), positiveThresholdTransfer (w 0) x y *
        positiveThresholdBackwardChain (fun k => w (k+1)) n g y := by
  have HT : PositiveThresholdForwardData (fun k => w (k+1)) (fun k => F (k+1)) n := by
    simpa only [Nat.add_comm 1] using H.window (a := 1) (n := n) (by omega)
  have hi := (HT.backward_pairing hg hterminal).1.abs
  have ht : IntegrableOn (fun y => F 1 y *
      |positiveThresholdBackwardChain (fun k => w (k+1)) n g y|) (Ioi (0:ℝ)) := by
    apply hi.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [abs_mul, abs_of_nonneg (H.source_positive 1 (by omega) y hy).le]
  have hfirst : IntegrableOn (fun y => positiveThresholdForward (F 0) (w 0) y *
      |positiveThresholdBackwardChain (fun k => w (k+1)) n g y|) (Ioi (0:ℝ)) := by
    rw [← H.forward_eq 0 (by omega)]
    exact ht
  refine ⟨(positiveThresholdTransfer_backward_integrable
    (H.source_positive 0 (by omega)) (H.weight_positive 0 (by omega))
    (HT.backward_measurable hg) (H.local_integrable 0 (by omega)) hfirst hx).1, ?_⟩
  rw [positiveThresholdBackwardChain_head]
  rfl

end PositiveThresholdForwardData
end MatrixBMDrift.AppendixB
