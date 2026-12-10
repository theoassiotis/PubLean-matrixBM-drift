module

public import MatrixBMDrift.AppendixBBesqSpatialPropagationActual

/-! Actual positive carries of each BESQ virtual birth, indexed consecutively
through the alternating physical levels. -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace MatrixBMDrift.AppendixB

/-- The positive physical weight at the `k`-th link after birth `i`. -/
def besqArrayPhysicalWeight (ν : ℝ) (rate : ℕ → ℝ) (i k : ℕ) : ℝ → ℝ :=
  spatialPropagation_positiveExtension
    (if k % 2 = 0 then besqArrayEqualWeight ν (rate (i+k/2)) (rate (i+k/2+1))
      else besqArrayUnequalWeight ν (rate (i+k/2+1)))

/-- The actual forward birth column, with its path sign removed and its
nonphysical coordinates set to zero. -/
def besqArrayPositiveCarry (ν : ℝ) (rate : ℕ → ℝ) (i k : ℕ) : ℝ → ℝ :=
  spatialPropagation_positiveExtension
    (if k % 2 = 0 then besqArrayPositiveOdd ν rate (i+k/2) i
      else besqArrayPositiveEven ν rate (i+k/2) i)

theorem spatialPropagation_weight_even (ν : ℝ) (rate : ℕ → ℝ) (i m : ℕ) :
    besqArrayPhysicalWeight ν rate i (2*m) = spatialPropagation_positiveExtension
      (besqArrayEqualWeight ν (rate (i+m)) (rate (i+m+1))) := by
  have hmod : (2*m)%2 = 0 := by omega
  have hdiv : (2*m)/2 = m := by omega
  simp only [besqArrayPhysicalWeight, hmod, hdiv, ite_true]

theorem spatialPropagation_weight_odd (ν : ℝ) (rate : ℕ → ℝ) (i m : ℕ) :
    besqArrayPhysicalWeight ν rate i (2*m+1) = spatialPropagation_positiveExtension
      (besqArrayUnequalWeight ν (rate (i+m+1))) := by
  have hmod : (2*m+1)%2 = 1 := by omega
  have hdiv : (2*m+1)/2 = m := by omega
  simp only [besqArrayPhysicalWeight, hmod, hdiv, one_ne_zero, ite_false]

theorem spatialPropagation_carry_even (ν : ℝ) (rate : ℕ → ℝ) (i m : ℕ) :
    besqArrayPositiveCarry ν rate i (2*m) = spatialPropagation_positiveExtension
      (besqArrayPositiveOdd ν rate (i+m) i) := by
  have hmod : (2*m)%2 = 0 := by omega
  have hdiv : (2*m)/2 = m := by omega
  simp only [besqArrayPositiveCarry, hmod, hdiv, ite_true]

theorem spatialPropagation_carry_odd (ν : ℝ) (rate : ℕ → ℝ) (i m : ℕ) :
    besqArrayPositiveCarry ν rate i (2*m+1) = spatialPropagation_positiveExtension
      (besqArrayPositiveEven ν rate (i+m) i) := by
  have hmod : (2*m+1)%2 = 1 := by omega
  have hdiv : (2*m+1)/2 = m := by omega
  simp only [besqArrayPositiveCarry, hmod, hdiv, one_ne_zero, ite_false]

/-- Exact physical forward recurrence at every alternating link. -/
theorem spatialPropagation_carry_step (ν : ℝ) (rate : ℕ → ℝ) (i k : ℕ) :
    besqArrayPositiveCarry ν rate i (k+1) =
      positiveThresholdForward (besqArrayPositiveCarry ν rate i k)
        (besqArrayPhysicalWeight ν rate i k) := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [spatialPropagation_carry_odd, spatialPropagation_carry_even,
      spatialPropagation_weight_even, spatialPropagation_positiveEven_eq,
      spatialPropagation_positiveExtension_forward, spatialPropagation_forward_positiveExtension]
  · have he : 2*m+1+1 = 2*(m+1) := by omega
    rw [he, spatialPropagation_carry_even, spatialPropagation_carry_odd,
      spatialPropagation_weight_odd]
    have he' : i+(m+1) = (i+m)+1 := by omega
    rw [he', spatialPropagation_positiveOdd_succ_eq ν rate (by omega : i ≤ i+m),
      spatialPropagation_positiveExtension_forward, spatialPropagation_forward_positiveExtension]

/-- The physical carry at its birth is the literal virtual function one
on every positive coordinate. -/
theorem spatialPropagation_carry_birth (ν : ℝ) (rate : ℕ → ℝ) (i : ℕ)
    {x : ℝ} (hx : 0 < x) : besqArrayPositiveCarry ν rate i 0 x = 1 := by
  rw [show 0 = 2*0 by omega, spatialPropagation_carry_even]
  simp only [Nat.add_zero, spatialPropagation_positiveExtension_of_pos _ hx,
    spatialPropagation_positiveOdd_birth]

/-- Actual BESQ forward data satisfy every input of the finite absolute
terminal receiver. No backward integrability is assumed here. -/
theorem spatialPropagation_actual_forwardData {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (J i : ℕ) (hi : i ≤ J)
    (hRate : ∀ k ≤ J, 0 ≤ rate k)
    (hStrict : ∀ k l, k < l → l ≤ J → rate k < rate l) :
    PositiveThresholdForwardData (besqArrayPhysicalWeight ν rate i)
      (besqArrayPositiveCarry ν rate i) (2*(J-i)) where
  source_measurable k hk := by
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [spatialPropagation_carry_even]
      exact spatialPropagation_positiveOdd_measurable hν rate (i+m) i (by omega)
        (fun p hp => hRate p (by omega)) (fun p q hpq hq => hStrict p q hpq (by omega))
    · rw [spatialPropagation_carry_odd]
      exact spatialPropagation_positiveEven_measurable hν rate (i+m) i (by omega)
        (fun p hp => hRate p (by omega)) (fun p q hpq hq => hStrict p q hpq (by omega))
  source_positive k hk x hx := by
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [spatialPropagation_carry_even, spatialPropagation_positiveExtension_of_pos _ hx]
      exact spatialPropagation_positiveOdd_pos hν rate (i+m) i (by omega)
        (fun p hp => hRate p (by omega)) (fun p q hpq hq => hStrict p q hpq (by omega)) hx
    · rw [spatialPropagation_carry_odd, spatialPropagation_positiveExtension_of_pos _ hx]
      exact spatialPropagation_positiveEven_pos hν rate (i+m) i (by omega)
        (fun p hp => hRate p (by omega)) (fun p q hpq hq => hStrict p q hpq (by omega)) hx
  weight_measurable k hk := by
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [spatialPropagation_weight_even]
      exact spatialPropagation_equalWeight_measurable hν
    · rw [spatialPropagation_weight_odd]
      exact spatialPropagation_unequalWeight_measurable hν (hRate (i+m+1) (by omega))
  weight_positive k hk x hx := by
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [spatialPropagation_weight_even, spatialPropagation_positiveExtension_of_pos _ hx]
      exact spatialPropagation_equalWeight_pos hν (hRate (i+m) (by omega))
        (hRate (i+m+1) (by omega)) hx
    · rw [spatialPropagation_weight_odd, spatialPropagation_positiveExtension_of_pos _ hx]
      exact spatialPropagation_unequalWeight_pos hν (hRate (i+m+1) (by omega)) hx
  local_integrable k hk y hy := by
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [spatialPropagation_carry_even, spatialPropagation_weight_even]
      apply (spatialPropagation_positiveOdd_equal_integrable hν rate (i+m) i (by omega)
        (fun p hp => hRate p (by omega)) (fun p q hpq hq => hStrict p q hpq (by omega)) hy).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [spatialPropagation_positiveExtension_of_pos _ hx.1,
        spatialPropagation_positiveExtension_of_pos _ hx.1]
    · rw [spatialPropagation_carry_odd, spatialPropagation_weight_odd]
      apply (spatialPropagation_positiveEven_scale_integrable hν rate (i+m) i (by omega)
        (fun p hp => hRate p (by omega)) (fun p q hpq hq => hStrict p q hpq (by omega)) hy).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [spatialPropagation_positiveExtension_of_pos _ hx.1,
        spatialPropagation_positiveExtension_of_pos _ hx.1]
  forward_eq k _ := spatialPropagation_carry_step ν rate i k

end MatrixBMDrift.AppendixB
