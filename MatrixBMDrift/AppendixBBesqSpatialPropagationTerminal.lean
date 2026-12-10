module

public import MatrixBMDrift.AppendixBBesqSpatialPropagationData

/-! The actual spectral terminal absolute moment feeds all physical backward
links of a virtual birth path, without supplied backward L1 assumptions. -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace MatrixBMDrift.AppendixB

/-- The actual terminal jet with its nonphysical coordinates set to zero. -/
def besqArrayPhysicalTerminal (ν θ : ℝ) (t : Time) (k : ℕ) : ℝ → ℝ :=
  spatialPropagation_positiveExtension (besqArrayTerminalScalar ν θ t k)

/-- The endpoint of the actual carry path is the signed primal source. -/
theorem spatialPropagation_carry_terminal (ν : ℝ) (rate : ℕ → ℝ)
    {J i : ℕ} (hi : i ≤ J) :
    besqArrayPositiveCarry ν rate i (2*(J-i)) =
      spatialPropagation_positiveExtension (besqArrayPositiveOdd ν rate J i) := by
  rw [spatialPropagation_carry_even, Nat.add_sub_of_le hi]

/-- The sole global moment required by the finite receiver follows from the
actual BESQ spectral terminal jet pairing. -/
theorem spatialPropagation_actual_terminal_integrable {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (J i : ℕ) (hi : i ≤ J)
    (hRate : ∀ p ≤ J, 0 ≤ rate p)
    (hStrict : ∀ p q, p < q → q ≤ J → rate p < rate q)
    (t : Time) (ht : 0 < t) (k : ℕ) :
    IntegrableOn (fun y => besqArrayPositiveCarry ν rate i (2*(J-i)) y *
      |besqArrayPhysicalTerminal ν (rate J) t k y|) (Ioi (0:ℝ)) := by
  rw [spatialPropagation_carry_terminal ν rate hi]
  apply (spatialPropagation_positiveOdd_terminal_absolute hν rate J i hi hRate hStrict t ht k).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [spatialPropagation_positiveExtension_of_pos _ hy]
  unfold besqArrayPhysicalTerminal
  rw [spatialPropagation_positiveExtension_of_pos _ hy]

/-- Full backward physical paths have finite absolute mass, with the exact
mass supplied by the actual absolute terminal jet. -/
theorem spatialPropagation_actual_backward_absolute {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (J i : ℕ) (hi : i ≤ J)
    (hRate : ∀ p ≤ J, 0 ≤ rate p)
    (hStrict : ∀ p q, p < q → q ≤ J → rate p < rate q)
    (t : Time) (ht : 0 < t) (k : ℕ) :
    IntegrableOn (positiveThresholdBackwardChain (besqArrayPhysicalWeight ν rate i)
      (2*(J-i)) (fun y => |besqArrayPhysicalTerminal ν (rate J) t k y|)) (Ioi (0:ℝ)) ∧
    (∫ x in Ioi (0:ℝ), positiveThresholdBackwardChain (besqArrayPhysicalWeight ν rate i)
      (2*(J-i)) (fun y => |besqArrayPhysicalTerminal ν (rate J) t k y|) x) =
        ∫ y in Ioi (0:ℝ), besqArrayPositiveOdd ν rate J i y *
          |besqArrayTerminalScalar ν (rate J) t k y| := by
  have H := (spatialPropagation_actual_forwardData hν rate J i hi hRate hStrict).backward_absolute_pairing
    (g := besqArrayPhysicalTerminal ν (rate J) t k)
    (spatialPropagation_terminalScalar_measurable hν t ht k)
    (spatialPropagation_actual_terminal_integrable hν rate J i hi hRate hStrict t ht k)
  have he (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) :
      besqArrayPositiveCarry ν rate i 0 x *
        positiveThresholdBackwardChain (besqArrayPhysicalWeight ν rate i) (2*(J-i))
          (fun y => |besqArrayPhysicalTerminal ν (rate J) t k y|) x =
      positiveThresholdBackwardChain (besqArrayPhysicalWeight ν rate i) (2*(J-i))
        (fun y => |besqArrayPhysicalTerminal ν (rate J) t k y|) x := by
    rw [spatialPropagation_carry_birth ν rate i hx, one_mul]
  constructor
  · apply H.1.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact he x hx
  · rw [← setIntegral_congr_fun measurableSet_Ioi he, H.2]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    rw [spatialPropagation_carry_terminal ν rate hi,
      spatialPropagation_positiveExtension_of_pos _ hy]
    unfold besqArrayPhysicalTerminal
    rw [spatialPropagation_positiveExtension_of_pos _ hy]

/-- Full signed backward physical paths are L1 and retain the exact actual
signed terminal pairing. -/
theorem spatialPropagation_actual_backward_pairing {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (J i : ℕ) (hi : i ≤ J)
    (hRate : ∀ p ≤ J, 0 ≤ rate p)
    (hStrict : ∀ p q, p < q → q ≤ J → rate p < rate q)
    (t : Time) (ht : 0 < t) (k : ℕ) :
    IntegrableOn (positiveThresholdBackwardChain (besqArrayPhysicalWeight ν rate i)
      (2*(J-i)) (besqArrayPhysicalTerminal ν (rate J) t k)) (Ioi (0:ℝ)) ∧
    (∫ x in Ioi (0:ℝ), positiveThresholdBackwardChain (besqArrayPhysicalWeight ν rate i)
      (2*(J-i)) (besqArrayPhysicalTerminal ν (rate J) t k) x) =
        ∫ y in Ioi (0:ℝ), besqArrayPositiveOdd ν rate J i y *
          besqArrayTerminalScalar ν (rate J) t k y := by
  have H := (spatialPropagation_actual_forwardData hν rate J i hi hRate hStrict).backward_pairing
    (g := besqArrayPhysicalTerminal ν (rate J) t k)
    (spatialPropagation_terminalScalar_measurable hν t ht k)
    (spatialPropagation_actual_terminal_integrable hν rate J i hi hRate hStrict t ht k)
  have he (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) :
      besqArrayPositiveCarry ν rate i 0 x *
        positiveThresholdBackwardChain (besqArrayPhysicalWeight ν rate i) (2*(J-i))
          (besqArrayPhysicalTerminal ν (rate J) t k) x =
      positiveThresholdBackwardChain (besqArrayPhysicalWeight ν rate i) (2*(J-i))
        (besqArrayPhysicalTerminal ν (rate J) t k) x := by
    rw [spatialPropagation_carry_birth ν rate i hx, one_mul]
  constructor
  · apply H.1.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact he x hx
  · rw [← setIntegral_congr_fun measurableSet_Ioi he, H.2]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    rw [spatialPropagation_carry_terminal ν rate hi,
      spatialPropagation_positiveExtension_of_pos _ hy]
    unfold besqArrayPhysicalTerminal
    rw [spatialPropagation_positiveExtension_of_pos _ hy]

/-- Every suffix of an actual birth path has an absolutely integrable first
physical backward link at each strictly positive start. -/
theorem spatialPropagation_actual_backward_integrable {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (J i : ℕ) (hi : i ≤ J)
    (hRate : ∀ p ≤ J, 0 ≤ rate p)
    (hStrict : ∀ p q, p < q → q ≤ J → rate p < rate q)
    (t : Time) (ht : 0 < t) (k : ℕ) {a n : ℕ}
    (hpath : a+(n+1) = 2*(J-i)) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun y => positiveThresholdTransfer (besqArrayPhysicalWeight ν rate i a) x y *
      positiveThresholdBackwardChain (fun q => besqArrayPhysicalWeight ν rate i (a+(q+1))) n
        (besqArrayPhysicalTerminal ν (rate J) t k) y) (Ioi (0:ℝ)) := by
  have HD := (spatialPropagation_actual_forwardData hν rate J i hi hRate hStrict).window
    (a := a) (n := n+1) hpath.le
  have ht0 : IntegrableOn (fun y => besqArrayPositiveCarry ν rate i (a+(n+1)) y *
      |besqArrayPhysicalTerminal ν (rate J) t k y|) (Ioi (0:ℝ)) := by
    rw [hpath]
    exact spatialPropagation_actual_terminal_integrable hν rate J i hi hRate hStrict t ht k
  exact (HD.backward_integrable (spatialPropagation_terminalScalar_measurable hν t ht k) ht0 hx).1

end MatrixBMDrift.AppendixB
