module

public import InfiniteDyson.UpperEnvelopeCanonicalIdentity
public import InfiniteDyson.TsaiLowerEnvelope
public import InfiniteDyson.FiniteStrongDysonExistence

/-! Assembly of the gap and displacement inputs of §8.3–8.4 from
regular existence and the two infinite-envelope identifications in the pinned paper. -/

@[expose] public section

open Filter Set MeasureTheory
open scoped BigOperators Topology

namespace InfiniteDyson
noncomputable section

universe u

/-- Tsai's unshifted regular existence on the supplied Brownian space. -/
def TsaiRegularDysonExistenceInput : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (B : Particles Ω) (β κ ρ p : ℝ) (x : ℤ → ℝ),
    1 ≤ β → 0 < κ → κ < 1 → 0 < ρ → 1 < p →
    BrownianFamily P F B → RegularGaps κ ρ p (realGaps x) →
    ∃ Y : Particles Ω, RegularDysonSolution P F B β κ ρ p 0 x Y

/-- The two source identifications against a common canonical solution.
The lower-envelope solutions are on the original Brownian space at their
deterministic tail densities. The padded upper comparison is stated at
rational times, as in `TsaiGreatestPaddingApproximation`. -/
def TsaiRegularEnvelopeLimitInput : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (B : Particles Ω) (β κ ρ p : ℝ)
    (x : ℤ → ℝ) (a : ℕ → FiniteRow),
    1 ≤ β → 0 < κ → κ < 1 → 0 < ρ → 1 < p → BrownianFamily P F B →
    RegularGaps κ ρ p (realGaps x) → RegularApproximation κ ρ p a x →
    ∃ Y : Particles Ω, RegularDysonSolution P F B β κ ρ p 0 x Y ∧
      ∃ (ε : ℕ → ℝ) (E : ℕ → Particles Ω),
        TsaiGreatestPaddingApproximation P F B
          (fun i t ω => realGaps (fun j => Y j t ω) i) β x ε E ∧
        ∃ (N₀ : ℕ) (density : ℕ → ℝ) (L : ℕ → Particles Ω),
          (∀ N ≥ N₀, 0 < density N) ∧
          (∀ N ≥ N₀, RegularDysonSolution P F B β κ (density N) p 0
            (lowerEnvelopePositions a N) (L N)) ∧
          ∀ᵐ ω ∂P, ∀ i T, TendstoUniformlyOn
            (fun N t => realGaps (fun j => L N j t ω) i)
            (fun t => realGaps (fun j => Y j t ω) i) atTop (Iic T)

private theorem abs_finiteGapDisplacement_eq_cumulative
    {a : FiniteRow} (f : ℤ → ℝ) {i : ℤ} (h0 : 0 ∈ a.labels) (hi : i ∈ a.labels) :
    |finiteGapDisplacement a.left a.right (fun j => realGaps f j - realGaps a.positions j) i| =
      |(f i - f 0) - (a.positions i - a.positions 0)| := by
  have h0' := Finset.mem_Icc.mp h0
  have hi' := Finset.mem_Icc.mp hi
  have hsubset : gapBlock i ⊆ Finset.Ico a.left a.right := by
    intro j hj
    have hj' := Finset.mem_Ico.mp hj
    apply Finset.mem_Ico.mpr
    exact ⟨(le_min h0'.1 hi'.1).trans hj'.1, hj'.2.trans_le (max_le h0'.2 hi'.2)⟩
  rw [finiteGapDisplacement, Finset.inter_eq_left.mpr hsubset, gapBlock, Finset.sum_sub_distrib]
  by_cases hi0 : 0 ≤ i
  · rw [min_eq_left hi0, max_eq_right hi0, sum_realGaps_Ico _ hi0, sum_realGaps_Ico _ hi0]
  · have hi0' : i ≤ 0 := le_of_not_ge hi0
    rw [min_eq_right hi0', max_eq_left hi0', sum_realGaps_Ico _ hi0', sum_realGaps_Ico _ hi0']
    rw [show (f 0 - f i) - (a.positions 0 - a.positions i) =
      -((f i - f 0) - (a.positions i - a.positions 0)) by ring, abs_neg]

/-- The two infinite-envelope identifications and regular existence suffice
for the geometric input to the checked particle and Burgers passage. -/
theorem regularGapLimitInput_of_tsai_envelopes
    (hExist : TsaiRegularDysonExistenceInput.{u})
    (hEnvelope : TsaiRegularEnvelopeLimitInput.{u}) : RegularGapLimitInput.{u} := by
  intro Ω m P hP F B β κ ρ p x a XN hβ hκ hκ1 hρ hp hB hx ha hXN
  obtain ⟨Y, hY, ε, E, hPadding, N₀, density, L, hDensity, hL, hLower⟩ :=
    hEnvelope P F B β κ ρ p x a hβ hκ hκ1 hρ hp hB hx ha
  obtain ⟨C, _, _, _, _, _, hCap⟩ := ha.2
  obtain ⟨U, hU, _⟩ := exists_upper_envelope_strong_solutions hB hCap β hβ
  have hConvergence := ae_original_gap_uniform_of_regular_lower_limit_and_greatest_padding
    hCap ha.1 hB hx.strictMono (zero_le_one.trans hβ) hκ hκ1 hρ hU hXN hY
    hPadding hDensity hL hLower
  refine ⟨Y, hY.2.mono (fun ω hω => hω.2.1), ?_,
    ae_cumulative_gap_limit_of_adjacent hConvergence, ?_⟩
  · filter_upwards [hY.2] with ω hYω
    intro i t
    obtain ⟨hI₁, hEq₁⟩ := hYω.2.2.2 (i + 1) t
    obtain ⟨hI₀, hEq₀⟩ := hYω.2.2.2 i t
    simp only [sub_zero] at hI₁ hI₀ hEq₁ hEq₀
    rw [intervalIntegral.integral_sub hI₁ hI₀]
    unfold realGaps
    linarith
  · obtain ⟨C, _, _, hC, hDisp⟩ := ha.displacement_bounds_of_regular_existence hB hβ hκ hκ1 hXN
      (fun ρ₀ hρ₀ y hy => hExist P F B β κ ρ₀ p y hβ hκ hκ1 hρ₀ hp hB hy)
    filter_upwards [hDisp] with ω hω
    intro T
    refine ⟨C T ω, hC T ω, 1, ?_⟩
    filter_upwards [eventually_mem_labels_of_padded_tendsto (ha.1 0)] with N h0
    intro t ht i hi hlarge
    have hi0 : i ≠ 0 := by intro h; subst i; simp at hlarge
    have hiPos : 0 < |(i : ℝ)| := abs_pos.mpr (by exact_mod_cast hi0)
    have hb := hω T N t ht i hi0
    rw [abs_finiteGapDisplacement_eq_cumulative _ h0 hi, show κ - 1 = -(1 - κ) by ring,
      Real.rpow_neg hiPos.le, inv_mul_eq_div] at hb
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hiPos _)).mp hb

/-- Exact Theorem B conditional on the stated Tsai existence, envelope and
regular-class uniqueness inputs. -/
theorem theoremB_of_tsai_envelopes
    (hExist : TsaiRegularDysonExistenceInput.{u})
    (hEnvelope : TsaiRegularEnvelopeLimitInput.{u})
    (hUnique : TsaiRegularDysonUniquenessInput.{u}) : TheoremB.{u} :=
  theoremB_of_regular_gap_limit_and_tsai_uniqueness
    (regularGapLimitInput_of_tsai_envelopes hExist hEnvelope) hUnique

end
end InfiniteDyson
