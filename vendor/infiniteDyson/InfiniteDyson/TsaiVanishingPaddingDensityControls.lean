module

public import InfiniteDyson.TsaiVanishingPaddingDensityStep

/-! A common grid and common control event for all padded gap flows,
Tsai arXiv:1405.6692v3, (6.4), (6.18)–(6.19). -/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology

namespace InfiniteDyson
noncomputable section



theorem RegularGaps.exists_tsai_initial_block_bounds
    {κ ρ p : ℝ} {l : ℤ → ℝ} (h : RegularGaps κ ρ p l)
    (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ k ≥ K, ∀ b : ℤ,
      (7*ρ/8)*(tsaiGapBlock (1/κ) k b).card ≤ ∑ i ∈ tsaiGapBlock (1/κ) k b, l i ∧
      (∑ i ∈ tsaiGapBlock (1/κ) k b, l i) ≤ (9*ρ/8)*(tsaiGapBlock (1/κ) k b).card := by
  obtain ⟨hl, D, M, hgap⟩ := h
  let θ := 1/κ
  let D₀ := max D 0
  let A := 2*(2 : ℝ)^θ*D₀
  have hD₀ : 0 ≤ D₀ := le_max_right _ _
  have hθ : 1 < θ := (lt_div_iff₀ hκ).mpr (by linarith)
  have hθa : θ*(1-κ) = θ-1 := by unfold θ; field_simp
  have hd (i : ℤ) : |gapPrimitive l i-ρ*i| ≤ D₀*|(i : ℝ)|^(1-κ) := by
    by_cases hi : i = 0
    · simp only [hi, gapPrimitive_zero, Int.cast_zero, mul_zero, sub_zero, abs_zero]
      positivity
    · have hg : GapControls κ ρ p (realGaps (gapPrimitive l)) D M := by simpa using hgap
      have hp : ∀ j, 0 < realGaps (gapPrimitive l) j := by simpa using hl
      have hh := hg.particle_deviation hp hi
      rw [gapPrimitive_zero, sub_zero] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (A/(ρ/8))
  refine ⟨max 2 K₀, le_max_left _ _, ?_⟩
  intro k hk b
  have hk₂ : 2 ≤ k := (le_max_left _ _).trans hk
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hKk : (K₀ : ℝ) ≤ k := by exact_mod_cast (le_max_right 2 K₀).trans hk
  have hcap : A/(k : ℝ) ≤ ρ/8 := by
    apply (div_le_iff₀ hk0).mpr
    have h := (div_lt_iff₀ (show 0 < ρ/8 by positivity)).mp (hK₀.trans_le hKk)
    linarith
  have hAbs := abs_tsaiGapBlock_mass_sub_le hθ (by linarith : 0 ≤ 1-κ) hθa hk₂ hD₀ hd b
  have hin := mul_le_mul_of_nonneg_right hcap (Nat.cast_nonneg (α := ℝ) (tsaiGapBlock θ k b).card)
  change |(∑ i ∈ tsaiGapBlock θ k b, l i)-ρ*(tsaiGapBlock θ k b).card| ≤
    (A/(k : ℝ))*(tsaiGapBlock θ k b).card at hAbs
  obtain ⟨h₁, h₂⟩ := abs_le.mp (hAbs.trans hin)
  constructor <;> linarith only [h₁,h₂]

/-- Dyadic padding leaves every gap at most one larger. -/
theorem realGaps_paddedGapPositions_dyadic_le (x : ℤ → ℝ) (n : ℕ)
    (hx : ∀ i, 0 ≤ realGaps x i) (i : ℤ) :
    realGaps (paddedGapPositions x (dyadicGapPadding n)) i ≤ realGaps x i+1 := by
  rw [realGaps_paddedGapPositions]
  have hδ : dyadicGapPadding n ≤ 1 := by
    unfold dyadicGapPadding
    exact pow_le_one₀ (by norm_num) (by norm_num)
  exact max_le (by linarith) (hδ.trans (by linarith [hx i]))

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Every padded flow on one Brownian family shares the time grid,
noise cap, Bessel interval cap, and upper block mass. No common lower
density of those flows is needed for these controls. -/
theorem exists_tsai_common_padding_window_controls
    {F : Filtration Time m} {B : Particles Ω} {β κ ρ p Γ : ℝ} {x : ℤ → ℝ}
    (hB : BrownianFamily P F B) (hβ : 1 ≤ β)
    (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ) (hΓ : 0 < Γ)
    (hx : RegularGaps κ ρ p (realGaps x))
    (T : Time) (hT : 0 < T) (Y : ℕ → Particles Ω)
    (hY : ∀ n, ∃ d : ℝ, LowerDensityGapSolution P F B (Y n) β d
      (paddedGapPositions x (dyadicGapPadding n))) :
    ∃ n : ℕ, 0 < n ∧ ∃ Q : Fin (n+1) → Particles Ω,
      ∀ᵐ ω ∂P, ∃ K : ℕ, 2 ≤ K ∧ ∀ k ≥ K,
        (∀ j : Fin n, ∀ a : ℕ,
          TsaiPaddingWindowControl (fun t i => Y a i t ω) (fun i t => B i t ω)
            (fun i => besselPrefixSup (fun t => Q j.castSucc i t ω) 0 (T/(n : Time)))
            β (1/κ) k (tsaiTimeGrid T n j.castSucc) (tsaiTimeGrid T n j.succ)
            (9*ρ/8+1+tsaiWholeMassCap β T) Γ (2*Real.sqrt (T : ℝ))) ∧
        (∀ a : ℕ, ∀ b : ℤ, (7*ρ/8)*(tsaiGapBlock (1/κ) k b).card ≤
          ∑ i ∈ tsaiGapBlock (1/κ) k b, Y a i 0 ω) := by
  choose D hSol using hY
  obtain ⟨Kinit, hKi, hjinit⟩ := hx.exists_tsai_initial_block_bounds hκ hκ1 hρ
  have hβ0 : 0 ≤ β := by linarith
  have hθ : 1 < 1/κ := (lt_div_iff₀ hκ).mpr (by linarith)
  obtain ⟨δ, hδ, hsmall⟩ := exists_small_bessel_prefix_horizon β hΓ
  obtain ⟨n, hn, hwidth⟩ := exists_tsai_time_grid_fine T hδ
  obtain ⟨Q, hQa, hQ, _⟩ := hB.exists_countable_shifted_bessel_gaps β hβ (tsaiTimeGrid T n)
  have hQ' : ∀ᵐ ω ∂P, ∀ j i, NonnegativeReciprocalPath β
      (fun t => brownianShift B (tsaiTimeGrid T n j) (i+1) t ω -
        brownianShift B (tsaiTimeGrid T n j) i t ω) (fun t => Q j i t ω) ∧
        ∀ t, 0 < t → 0 < Q j i t ω := by
    simpa only [brownianShift] using hQ
  have hBs := hB.ae_tsai_block_controls (a := Γ) hβ0 hθ (tsaiTimeGrid T n) Q hQa
    (fun j i => hQ'.mono (fun _ h => h j i)) (T/(n : Time)) T hT (hsmall _ hwidth)
  have hcmp := ae_all_iff.mpr (fun a : ℕ => ae_all_iff.mpr (fun j : Fin n =>
    (hSol a).ae_elapsed_bessel_comparison hβ0 (tsaiTimeGrid T n j.castSucc)
      (tsaiTimeGrid T n j.succ) (T/(n : Time))
      (tsaiTimeGrid_strictMono hT hn Fin.castSucc_lt_succ).le
      (by rw [tsaiTimeGrid_elapsed T hn j]) (Q j.castSucc)
      (fun i => hQ'.mono (fun _ h => h j.castSucc i))))
  have hwhole := ae_all_iff.mpr (fun a : ℕ => (hSol a).ae_elapsed_bessel_bounds hβ0
    0 T T zero_le (by simp) (Q 0) (fun i => by
      simpa only [tsaiTimeGrid_zero] using hQ'.mono (fun _ h => h 0 i)))
  have hBc := ae_all_iff.mpr (fun i => (hB.1 i).1.cont)
  have hys := ae_all_iff.mpr (fun a => (hSol a).2)
  have heq := ae_all_iff.mpr (fun a => (hSol a).ae_summed_gap_evolution)
  refine ⟨n, hn, Q, ?_⟩
  filter_upwards [hQ', hBs, hBc, hys, heq, hcmp, hwhole] with ω hq hbs hbc hYω hEq hCmp hWhole
  obtain ⟨Ks, hKs⟩ := hbs
  let K := max (Ks+2) Kinit
  refine ⟨K, hKi.trans (le_max_right _ _), ?_⟩
  intro k hk
  have hkS : Ks+2 ≤ k := (le_max_left _ _).trans hk
  have hkI : Kinit ≤ k := (le_max_right _ _).trans hk
  have hk₂ : 2 ≤ k := hKi.trans hkI
  have hK := hKs (k-2) (by omega)
  rw [Nat.sub_add_cancel hk₂] at hK
  refine ⟨?_, ?_⟩
  · intro j a
    let u := tsaiTimeGrid T n j.castSucc
    let v := tsaiTimeGrid T n j.succ
    let q := fun i => besselPrefixSup (fun t => Q j.castSucc i t ω) 0 (T/(n : Time))
    let qw := fun i => besselPrefixSup (fun t => Q 0 i t ω) 0 T
    refine ⟨fun t i => (hYω a).2.1 i t, (hYω a).1, fun t i => ((hYω a).2.2.2.2 i).1 t,
      hEq a, hCmp a j, ?_, ?_, ?_, ?_⟩
    · exact fun i => besselPrefixSup_zero_nonneg (hq j.castSucc i).1.1 (hq j.castSucc i).1.2.1 _
    · exact fun b => (hK b).1 j.castSucc
    · intro t ht b
      have htT : t ≤ T := ht.2.trans (tsaiTimeGrid_le T hn j.succ)
      have hl (i : ℤ) : Y a i t ω ≤ realGaps x i + 1 + qw i := by
        have hle := (hWhole a i).1 t ⟨zero_le, htT⟩
        rw [(hYω a).2.2.1 i] at hle
        dsimp only [qw]
        linarith [realGaps_paddedGapPositions_dyadic_le x a (fun i => (hx.1 i).le) i]
      have hsum := Finset.sum_le_sum (s := tsaiGapBlock (1/κ) k b) (fun i _ => hl i)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
      have hcap := (hK b).2.1 0
      have hin := (hjinit k hkI b).2
      dsimp only [tsaiWholeMassCap] at hcap ⊢
      linarith only [hsum, hcap, hin]
    · intro b i hi t ht
      exact (le_compactPrefixAbs (hbc i) (ht.trans (tsaiTimeGrid_le T hn j.succ))).trans ((hK b).2.2 i hi)
  · intro a b
    have hle := (hjinit k hkI b).1
    apply hle.trans
    apply Finset.sum_le_sum
    intro i _
    rw [(hYω a).2.2.1 i, realGaps_paddedGapPositions]
    exact le_max_left _ _

end
end InfiniteDyson
