module

public import MatrixBMDrift.AppendixBBesqSpatialPropagationWeights
public import MatrixBMDrift.AppendixBBesqSpatialTerminal

/-! Positive carries of the actual BESQ virtual birth columns. The alternating
unequal-link signs are factored out before using the absolute-terminal receiver. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators

namespace MatrixBMDrift.AppendixB

/-- The actual primal virtual column with its physical path sign removed. -/
def besqArrayPositiveOdd (ν : ℝ) (rate : ℕ → ℝ) (j i : ℕ) (x : ℝ) : ℝ :=
  (-1:ℝ)^(j-i) * besqArrayOddForward ν rate j i x

/-- The actual intermediate virtual column with the same path sign removed. -/
def besqArrayPositiveEven (ν : ℝ) (rate : ℕ → ℝ) (j i : ℕ) (x : ℝ) : ℝ :=
  (-1:ℝ)^(j-i) * besqArrayEvenForward ν rate j i x

@[simp] theorem spatialPropagation_odd_birth (ν : ℝ) (rate : ℕ → ℝ) (i : ℕ) (x : ℝ) :
    besqArrayOddForward ν rate i i x = 1 := by
  cases i <;> simp [besqArrayOddForward]

@[simp] theorem spatialPropagation_positiveOdd_birth (ν : ℝ) (rate : ℕ → ℝ)
    (i : ℕ) (x : ℝ) : besqArrayPositiveOdd ν rate i i x = 1 := by
  simp [besqArrayPositiveOdd]

/-- Removing the path sign turns the equal physical link into positive
forward accumulation, with no residual normalization. -/
theorem spatialPropagation_positiveEven_eq (ν : ℝ) (rate : ℕ → ℝ) (j i : ℕ) :
    besqArrayPositiveEven ν rate j i =
      positiveThresholdForward (besqArrayPositiveOdd ν rate j i)
        (besqArrayEqualWeight ν (rate j) (rate (j+1))) := by
  funext y
  unfold besqArrayPositiveEven besqArrayEvenForward besqArrayEqualForward
    positiveThresholdForward besqArrayPositiveOdd
  simp_rw [mul_assoc]
  exact (integral_const_mul _ _).symm

/-- Removing the path sign turns the unequal physical link into positive
forward accumulation. -/
theorem spatialPropagation_positiveOdd_succ_eq (ν : ℝ) (rate : ℕ → ℝ)
    {j i : ℕ} (hi : i ≤ j) :
    besqArrayPositiveOdd ν rate (j+1) i =
      positiveThresholdForward (besqArrayPositiveEven ν rate j i)
        (besqArrayUnequalWeight ν (rate (j+1))) := by
  funext y
  have hne : i ≠ j+1 := by omega
  have he : j+1-i = (j-i)+1 := by omega
  simp only [besqArrayPositiveOdd, besqArrayOddForward, hne, ite_false, hi, ite_true, he,
    pow_succ, besqArrayPositiveEven, besqArrayEvenForward, besqArrayUnequalForward,
    positiveThresholdForward]
  rw [show (fun x => besqArrayEqualForward ν (rate j) (rate (j+1))
      (besqArrayOddForward ν rate j i) x * -besqArrayUnequalWeight ν (rate (j+1)) x) =
      fun x => -(besqArrayEqualForward ν (rate j) (rate (j+1))
        (besqArrayOddForward ν rate j i) x * besqArrayUnequalWeight ν (rate (j+1)) x) by
          funext x; ring, integral_neg]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  ring

/-- Local L1 of the actual equal-link physical column, extracted from the
already checked ratio expansion. -/
theorem spatialPropagation_odd_equal_integrable {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (j i : ℕ) (hi : i ≤ j)
    (hRate : ∀ k ≤ j+1, 0 ≤ rate k)
    (hStrict : ∀ k l, k < l → l ≤ j+1 → rate k < rate l)
    {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun x => besqArrayOddForward ν rate j i x *
      besqArrayEqualWeight ν (rate j) (rate (j+1)) x) (Ioo (0:ℝ) y) := by
  obtain ⟨C, _, _, hC⟩ := exists_besqArrayOddForward_basis hν rate j
    (fun k hk => hRate k (by omega)) (fun k l hkl hl => hStrict k l hkl (by omega))
  let ii : Fin (j+1) := ⟨i, by omega⟩
  have hI (p : Fin (j+1)) : IntegrableOn (fun x => C ii p *
      (besqArrayRatio ν (rate p.val) (rate j) x *
        besqArrayEqualWeight ν (rate j) (rate (j+1)) x)) (Ioo (0:ℝ) y) :=
    (besqArrayEqualForward_ratio_flux hν (hRate p.val (by omega))
      (hRate j (by omega)) (hRate (j+1) le_rfl) hy).1.const_mul _
  apply (integrable_finsetSum Finset.univ (fun p _ => hI p)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [show besqArrayOddForward ν rate j i x =
      ∑ p, C ii p * besqArrayRatio ν (rate p.val) (rate j) x from hC ii x hx.1,
    Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)

/-- Local L1 of the actual scale-link physical column, including its
singular weight at zero, extracted from the checked two-link ratio theorem. -/
theorem spatialPropagation_even_scale_integrable {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (j i : ℕ) (hi : i ≤ j)
    (hRate : ∀ k ≤ j+1, 0 ≤ rate k)
    (hStrict : ∀ k l, k < l → l ≤ j+1 → rate k < rate l)
    {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun x => besqArrayEvenForward ν rate j i x *
      besqArrayUnequalWeight ν (rate (j+1)) x) (Ioo (0:ℝ) y) := by
  obtain ⟨C, _, _, hC⟩ := exists_besqArrayOddForward_basis hν rate j
    (fun k hk => hRate k (by omega)) (fun k l hkl hl => hStrict k l hkl (by omega))
  let ii : Fin (j+1) := ⟨i, by omega⟩
  have H := (besqArrayForward_finset_ratios Finset.univ hν (hRate j (by omega))
    (hRate (j+1) le_rfl) hy (fun p : Fin (j+1) => rate p.val) (C ii)
    (fun p _ => hRate p.val (by omega))
    (fun p _ => hStrict p.val (j+1) (by omega) le_rfl)
    (besqArrayOddForward ν rate j i) (hC ii)).1.neg
  apply H.congr
  filter_upwards with x
  change -(besqArrayEqualForward ν (rate j) (rate (j+1))
    (besqArrayOddForward ν rate j i) x * -besqArrayUnequalWeight ν (rate (j+1)) x) =
      besqArrayEvenForward ν rate j i x * besqArrayUnequalWeight ν (rate (j+1)) x
  unfold besqArrayEvenForward
  ring

theorem spatialPropagation_positiveOdd_equal_integrable {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (j i : ℕ) (hi : i ≤ j)
    (hRate : ∀ k ≤ j+1, 0 ≤ rate k)
    (hStrict : ∀ k l, k < l → l ≤ j+1 → rate k < rate l)
    {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun x => besqArrayPositiveOdd ν rate j i x *
      besqArrayEqualWeight ν (rate j) (rate (j+1)) x) (Ioo (0:ℝ) y) := by
  have H := (spatialPropagation_odd_equal_integrable hν rate j i hi hRate hStrict hy).const_mul
    ((-1:ℝ)^(j-i))
  simpa only [IntegrableOn, besqArrayPositiveOdd, mul_assoc] using H

theorem spatialPropagation_positiveEven_scale_integrable {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (j i : ℕ) (hi : i ≤ j)
    (hRate : ∀ k ≤ j+1, 0 ≤ rate k)
    (hStrict : ∀ k l, k < l → l ≤ j+1 → rate k < rate l)
    {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun x => besqArrayPositiveEven ν rate j i x *
      besqArrayUnequalWeight ν (rate (j+1)) x) (Ioo (0:ℝ) y) := by
  have H := (spatialPropagation_even_scale_integrable hν rate j i hi hRate hStrict hy).const_mul
    ((-1:ℝ)^(j-i))
  simpa only [IntegrableOn, besqArrayPositiveEven, mul_assoc] using H

private theorem spatialPropagation_positiveEven_pos_of_odd {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (j i : ℕ) (hi : i ≤ j)
    (hRate : ∀ k ≤ j+1, 0 ≤ rate k)
    (hStrict : ∀ k l, k < l → l ≤ j+1 → rate k < rate l)
    (hpos : ∀ x > 0, 0 < besqArrayPositiveOdd ν rate j i x)
    {y : ℝ} (hy : 0 < y) : 0 < besqArrayPositiveEven ν rate j i y := by
  rw [spatialPropagation_positiveEven_eq]
  exact positiveThresholdForward_pos hpos
    (fun x hx => spatialPropagation_equalWeight_pos hν (hRate j (by omega))
      (hRate (j+1) le_rfl) hx) hy
    (spatialPropagation_positiveOdd_equal_integrable hν rate j i hi hRate hStrict hy)

/-- Every active primal birth column is strictly positive after removing
its literal number of unequal-link minus signs. -/
theorem spatialPropagation_positiveOdd_pos {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (j i : ℕ) (hi : i ≤ j)
    (hRate : ∀ k ≤ j, 0 ≤ rate k)
    (hStrict : ∀ k l, k < l → l ≤ j → rate k < rate l)
    {y : ℝ} (hy : 0 < y) : 0 < besqArrayPositiveOdd ν rate j i y := by
  induction j generalizing i y with
  | zero =>
    have he : i = 0 := by omega
    subst i
    simp
  | succ j ih =>
    by_cases he : i = j+1
    · subst i
      simp
    · have hij : i ≤ j := by omega
      rw [spatialPropagation_positiveOdd_succ_eq ν rate hij]
      apply positiveThresholdForward_pos
      · intro x hx
        exact spatialPropagation_positiveEven_pos_of_odd hν rate j i hij
          (fun k hk => hRate k (by omega)) (fun k l hkl hl => hStrict k l hkl (by omega))
          (fun z hz => ih i hij (fun k hk => hRate k (by omega))
            (fun k l hkl hl => hStrict k l hkl (by omega)) hz) hx
      · intro x hx
        exact spatialPropagation_unequalWeight_pos hν (hRate (j+1) (by omega)) hx
      · exact hy
      · exact spatialPropagation_positiveEven_scale_integrable hν rate j i hij
          (fun k hk => hRate k (by omega)) (fun k l hkl hl => hStrict k l hkl (by omega)) hy

/-- Every active intermediate birth column has the same strictly positive
physical carry sign as its adjacent primal column. -/
theorem spatialPropagation_positiveEven_pos {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (j i : ℕ) (hi : i ≤ j)
    (hRate : ∀ k ≤ j+1, 0 ≤ rate k)
    (hStrict : ∀ k l, k < l → l ≤ j+1 → rate k < rate l)
    {y : ℝ} (hy : 0 < y) : 0 < besqArrayPositiveEven ν rate j i y :=
  spatialPropagation_positiveEven_pos_of_odd hν rate j i hi hRate hStrict
    (fun x hx => spatialPropagation_positiveOdd_pos hν rate j i hi
      (fun k hk => hRate k (by omega)) (fun k l hkl hl => hStrict k l hkl (by omega)) hx) hy

/-- The actual active primal column is continuous on the positive carrier,
as follows from its independently established finite ratio expansion. -/
theorem spatialPropagation_odd_continuousOn {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (j i : ℕ) (hi : i ≤ j)
    (hRate : ∀ k ≤ j, 0 ≤ rate k)
    (hStrict : ∀ k l, k < l → l ≤ j → rate k < rate l) :
    ContinuousOn (besqArrayOddForward ν rate j i) (Ioi (0:ℝ)) := by
  obtain ⟨C, _, _, hC⟩ := exists_besqArrayOddForward_basis hν rate j hRate hStrict
  let ii : Fin (j+1) := ⟨i, by omega⟩
  have hc (p : Fin (j+1)) : ContinuousOn (fun x => C ii p *
      besqArrayRatio ν (rate p.val) (rate j) x) (Ioi (0:ℝ)) := by
    apply continuousOn_const.mul
    exact (contDiff_besselPhi hν _).continuous.continuousOn.div
      (contDiff_besselPhi hν _).continuous.continuousOn
      (fun x hx => (besselPhi_pos hν (hRate j le_rfl) hx.le).ne')
  apply (continuousOn_finsetSum Finset.univ (fun p _ => hc p)).congr
  intro x hx
  exact hC ii x hx

theorem spatialPropagation_positiveOdd_measurable {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (j i : ℕ) (hi : i ≤ j)
    (hRate : ∀ k ≤ j, 0 ≤ rate k)
    (hStrict : ∀ k l, k < l → l ≤ j → rate k < rate l) :
    Measurable (spatialPropagation_positiveExtension (besqArrayPositiveOdd ν rate j i)) := by
  apply spatialPropagation_positiveExtension_measurable
  exact continuousOn_const.mul
    (spatialPropagation_odd_continuousOn hν rate j i hi hRate hStrict)

theorem spatialPropagation_positiveEven_measurable {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (j i : ℕ) (hi : i ≤ j)
    (hRate : ∀ k ≤ j+1, 0 ≤ rate k)
    (hStrict : ∀ k l, k < l → l ≤ j+1 → rate k < rate l) :
    Measurable (spatialPropagation_positiveExtension (besqArrayPositiveEven ν rate j i)) := by
  rw [spatialPropagation_positiveEven_eq, spatialPropagation_positiveExtension_forward,
    ← spatialPropagation_forward_positiveExtension]
  exact positiveThresholdForward_measurable
    (spatialPropagation_positiveOdd_measurable hν rate j i hi
      (fun k hk => hRate k (by omega)) (fun k l hkl hl => hStrict k l hkl (by omega)))
    (spatialPropagation_equalWeight_measurable hν)

private theorem spatialPropagation_zeroJet_continuousOn {ν : ℝ} (hν : 0 ≤ ν)
    (t : Time) (ht : 0 < t) (k : ℕ) :
    ContinuousOn (fun y => iteratedDeriv k (fun u => besqDensity ν t u y) 0) (Ioi (0:ℝ)) := by
  induction k generalizing ν with
  | zero => exact (continuous_besqDensity hν t 0).continuousOn
  | succ k ih =>
    have hc : ContinuousOn (fun y => (2*(t:ℝ))⁻¹ *
        (iteratedDeriv k (fun u => besqDensity (ν+1) t u y) 0 -
          iteratedDeriv k (fun u => besqDensity ν t u y) 0)) (Ioi (0:ℝ)) :=
      continuousOn_const.mul ((ih (by linarith : 0 ≤ ν+1)).sub (ih hν))
    apply hc.congr
    intro y hy
    exact section5_iteratedDeriv_besqDensity_start_succ hν t ht k 0 hy

/-- The literal terminal jet has a measurable physical-carrier version. -/
theorem spatialPropagation_terminalScalar_measurable {ν θ : ℝ} (hν : 0 ≤ ν)
    (t : Time) (ht : 0 < t) (k : ℕ) :
    Measurable (spatialPropagation_positiveExtension (besqArrayTerminalScalar ν θ t k)) := by
  apply spatialPropagation_positiveExtension_measurable
  exact ((spatialPropagation_zeroJet_continuousOn hν t ht k).div_const _).mul
    (contDiff_besselPhi hν θ).continuous.continuousOn

/-- Actual terminal absolute L1 for the strictly positive signed physical
carry. This uses the genuine terminal jet, not an assumed envelope. -/
theorem spatialPropagation_positiveOdd_terminal_absolute {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (j i : ℕ) (hi : i ≤ j)
    (hRate : ∀ k ≤ j, 0 ≤ rate k)
    (hStrict : ∀ k l, k < l → l ≤ j → rate k < rate l)
    (t : Time) (ht : 0 < t) (k : ℕ) :
    IntegrableOn (fun y => besqArrayPositiveOdd ν rate j i y *
      |besqArrayTerminalScalar ν (rate j) t k y|) (Ioi (0:ℝ)) := by
  obtain ⟨C, _, _, hC⟩ := exists_besqArrayOddForward_basis hν rate j hRate hStrict
  let ii : Fin (j+1) := ⟨i, by omega⟩
  have hI (p : Fin (j+1)) : IntegrableOn (fun y => C ii p *
      (besqArrayRatio ν (rate p.val) (rate j) y *
        besqArrayTerminalScalar ν (rate j) t k y)) (Ioi (0:ℝ)) :=
    (besqArrayTerminal_ratio_pair hν (hRate p.val (by omega)) (hRate j le_rfl) t ht k).1.const_mul _
  have hi0 : IntegrableOn (fun y => besqArrayOddForward ν rate j i y *
      besqArrayTerminalScalar ν (rate j) t k y) (Ioi (0:ℝ)) := by
    apply (integrable_finsetSum Finset.univ (fun p _ => hI p)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [show besqArrayOddForward ν rate j i y =
      ∑ p, C ii p * besqArrayRatio ν (rate p.val) (rate j) y from hC ii y hy,
      Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)
  have hi1 := (hi0.const_mul ((-1:ℝ)^(j-i))).abs
  apply hi1.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  change |(-1:ℝ)^(j-i) * (besqArrayOddForward ν rate j i y *
    besqArrayTerminalScalar ν (rate j) t k y)| = _
  rw [← mul_assoc]
  change |besqArrayPositiveOdd ν rate j i y * besqArrayTerminalScalar ν (rate j) t k y| = _
  rw [abs_mul, abs_of_nonneg (spatialPropagation_positiveOdd_pos hν rate j i hi hRate hStrict hy).le]

end MatrixBMDrift.AppendixB
