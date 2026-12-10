module

public import InfiniteDyson.BesselGapParity
public import InfiniteDyson.BesselPrefixMoments
public import Mathlib.Probability.StrongLaw

/-! The compact-time gap moment bound in Tsai, arXiv:1405.6692v3,
the end of Proposition 2.5. The checked Bessel prefix moments and the
strong law on each parity control both signed prefixes. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace InfiniteDyson

noncomputable section

private theorem sum_even_odd_integerPrefix (f : ℤ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.Ico (0 : ℤ) (2 * (n : ℤ)), f i) =
      ∑ k ∈ Finset.range n, (f (2 * (k : ℤ)) + f (2 * (k : ℤ) + 1)) := by
  have hstep (b : ℤ) (hb : 0 ≤ b) : (∑ i ∈ Finset.Ico (0 : ℤ) (b + 1), f i) =
      (∑ i ∈ Finset.Ico (0 : ℤ) b, f i) + f b := by
    rw [← Finset.insert_Ico_right_eq_Ico_add_one hb, Finset.sum_insert Finset.right_notMem_Ico, add_comm]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (2 : ℤ) * ((n + 1 : ℕ) : ℤ) = (2 * (n : ℤ) + 1) + 1 by omega,
      hstep _ (by omega), hstep _ (by omega), Finset.sum_range_succ, ih]
    ring

private theorem sum_integerPrefix_le_pair_sums (f : ℤ → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    (∑ i ∈ Finset.Ico (0 : ℤ) (n : ℤ), f i) ≤
      ∑ k ∈ Finset.range n, (f (2 * (k : ℤ)) + f (2 * (k : ℤ) + 1)) := by
  rw [← sum_even_odd_integerPrefix]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    have h := Finset.mem_Ico.mp hi
    exact Finset.mem_Ico.mpr ⟨h.1, by omega⟩
  · exact fun i _ _ => hf i

private theorem sum_negative_integerPrefix (f : ℤ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.Ico (-(n : ℤ)) 0, f i) =
      ∑ i ∈ Finset.Ico (0 : ℤ) (n : ℤ), f (-i - 1) := by
  apply Finset.sum_bij (fun i _ => -i - 1)
  · intro i hi
    have h := Finset.mem_Ico.mp hi
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro i _ j _ h
    omega
  · intro i hi
    have h := Finset.mem_Ico.mp hi
    exact ⟨-i - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i _
    congr 1
    omega

private theorem ae_bounded_prefix_exp_of_parity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℤ → Ω → ℝ}
    (hInd : ∀ p : Fin 2, iIndepFun (fun n : ℤ => Z (2 * n + (p.val : ℤ))) P)
    (hLaw : ∀ i j, IdentDistrib (Z i) (Z j) P P)
    (hInt : ∀ i, Integrable (fun ω => Real.exp (Z i ω)) P) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ m : ℤ, m ≠ 0 →
      (∑ i ∈ gapBlock m, Real.exp (Z i ω)) / (gapBlock m).card ≤ C := by
  let idx (b : Bool) (n : ℕ) : ℤ := if b then n else -(n : ℤ) - 1
  let X (b : Bool) (p : Fin 2) (n : ℕ) (ω : Ω) := Real.exp (Z (2 * idx b n + (p.val : ℤ)) ω)
  have hIdx (b : Bool) : Function.Injective (idx b) := by
    cases b <;> intro n k h <;> simp only [idx, Bool.false_eq_true, ite_false, ite_true] at h <;> omega
  have hSL (b : Bool) (p : Fin 2) : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ n : ℕ,
      (∑ r ∈ Finset.range n, X b p r ω) / (n : ℝ) ≤ C := by
    have hi : Pairwise (fun n k : ℕ => IndepFun (X b p n) (X b p k) P) := by
      intro n k hnk
      exact ((hInd p).indepFun (fun h => hnk (hIdx b h))).comp Real.measurable_exp Real.measurable_exp
    have hl (n : ℕ) : IdentDistrib (X b p n) (X b p 0) P P :=
      (hLaw _ _).comp Real.measurable_exp
    filter_upwards [strong_law_ae_real (X b p) (hInt _) hi hl] with ω hω
    obtain ⟨C, hC⟩ := hω.bddAbove_range
    exact ⟨C, fun n => hC ⟨n, rfl⟩⟩
  filter_upwards [hSL true 0, hSL true 1, hSL false 0, hSL false 1] with ω h₀ h₁ h₂ h₃
  obtain ⟨C₀, hC₀⟩ := h₀
  obtain ⟨C₁, hC₁⟩ := h₁
  obtain ⟨C₂, hC₂⟩ := h₂
  obtain ⟨C₃, hC₃⟩ := h₃
  let f (i : ℤ) := Real.exp (Z i ω)
  have hf (i : ℤ) : 0 ≤ f i := (Real.exp_pos _).le
  refine ⟨max (C₀ + C₁) (C₂ + C₃), ?_⟩
  intro m _hm
  let n := m.natAbs
  have hn : (n : ℤ) = |m| := Int.natCast_natAbs m
  have hnR : (n : ℝ) = |(m : ℝ)| := by
    simpa only [Int.cast_natCast, Int.cast_abs] using congrArg (fun j : ℤ => (j : ℝ)) hn
  rw [gapBlock_card, ← hnR]
  by_cases hp : 0 ≤ m
  · rw [abs_of_nonneg hp] at hn
    have hBlock : gapBlock m = Finset.Ico 0 (n : ℤ) := by simp [gapBlock, hn, hp]
    rw [hBlock]
    change (∑ i ∈ Finset.Ico (0 : ℤ) (n : ℤ), f i) / (n : ℝ) ≤ _
    calc
      _ ≤ (∑ k ∈ Finset.range n, (f (2 * (k : ℤ)) + f (2 * (k : ℤ) + 1))) / (n : ℝ) :=
        div_le_div_of_nonneg_right (sum_integerPrefix_le_pair_sums f hf n) (Nat.cast_nonneg _)
      _ ≤ C₀ + C₁ := by
        rw [Finset.sum_add_distrib, add_div]
        exact add_le_add (by simpa [X, idx, f] using hC₀ n) (by simpa [X, idx, f] using hC₁ n)
      _ ≤ _ := le_max_left _ _
  · have hm : m ≤ 0 := le_of_not_ge hp
    rw [abs_of_nonpos hm] at hn
    have hBlock : gapBlock m = Finset.Ico (-(n : ℤ)) 0 := by simp [gapBlock, hn, hm]
    rw [hBlock]
    change (∑ i ∈ Finset.Ico (-(n : ℤ)) 0, f i) / (n : ℝ) ≤ _
    rw [sum_negative_integerPrefix]
    have hsum := sum_integerPrefix_le_pair_sums (fun i => f (-i - 1)) (fun i => hf _) n
    calc
      _ ≤ (∑ k ∈ Finset.range n, (f (-(2 * (k : ℤ)) - 1) + f (-(2 * (k : ℤ) + 1) - 1))) /
          (n : ℝ) := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
      _ ≤ C₂ + C₃ := by
        rw [Finset.sum_add_distrib, add_div, add_comm]
        apply add_le_add
        · have h (k : ℕ) : -(2 * (k : ℤ) + 1) - 1 = 2 * (-(k : ℤ) - 1) := by omega
          simp_rw [h]
          simpa [X, idx, f] using hC₂ n
        · have h (k : ℕ) : -(2 * (k : ℤ)) - 1 = 2 * (-(k : ℤ) - 1) + 1 := by omega
          simp_rw [h]
          simpa [X, idx, f] using hC₃ n
      _ ≤ _ := le_max_right _ _

/-- A common compact-time upper bound for the signed block averages of
the exponentials of the zero-start Bessel prefix controls. -/
theorem BrownianFamily.ae_bounded_besselPrefix_exp_average
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B) {β : ℝ} (hβ : 0 ≤ β)
    (Q : Particles Ω) (hQa : ∀ i, StronglyAdapted F (Q i))
    (hQ : ∀ i, ∀ᵐ ω ∂P, NonnegativeReciprocalPath β (fun t => B (i + 1) t ω - B i t ω)
      (fun t => Q i t ω) ∧ ∀ t, 0 < t → 0 < Q i t ω) (T : Time) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ m : ℤ, m ≠ 0 →
      (∑ i ∈ gapBlock m, Real.exp (besselPrefixSup (fun t => Q i t ω) 0 T)) / (gapBlock m).card ≤ C := by
  obtain ⟨hind, hlaw⟩ := hB.bessel_prefix_parity β hβ Q (fun i => (hQ i).mono fun _ h => h.1) T
  apply ae_bounded_prefix_exp_of_parity hind hlaw
  intro i
  apply (hB.integrable_exp_besselPrefix hβ i (Q i) (hQa i) (hQ i) T 1).congr
  filter_upwards [hQ i] with ω hω
  simp only [one_mul, besselPrefixSup_zero_eq_compactPrefixAbs hω.1.2.1]

/-- The corresponding first-moment bound on the Bessel prefix masses. -/
theorem BrownianFamily.ae_bounded_besselPrefix_average
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B) {β : ℝ} (hβ : 0 ≤ β)
    (Q : Particles Ω) (hQa : ∀ i, StronglyAdapted F (Q i))
    (hQ : ∀ i, ∀ᵐ ω ∂P, NonnegativeReciprocalPath β (fun t => B (i + 1) t ω - B i t ω)
      (fun t => Q i t ω) ∧ ∀ t, 0 < t → 0 < Q i t ω) (T : Time) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ m : ℤ, m ≠ 0 →
      (∑ i ∈ gapBlock m, besselPrefixSup (fun t => Q i t ω) 0 T) / (gapBlock m).card ≤ C := by
  filter_upwards [hB.ae_bounded_besselPrefix_exp_average hβ Q hQa hQ T] with ω hω
  obtain ⟨C, hC⟩ := hω
  refine ⟨C, fun m hm => ?_⟩
  apply le_trans _ (hC m hm)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun i _ => ?_
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

end

end InfiniteDyson

end
