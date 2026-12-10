module

public import InfiniteDyson.AbsoluteGapDriftCompatibility

/-! Uniform positive lower density of the constructed upper gap limit in
Assiotis–Li, arXiv:2609.26386v1, Proposition 8.15, after (8.18).
The epsilon formulation states the compact-time lower-liminf assertion
directly and does not impose regularity on the upper limit. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- Uniform compact-time lower density at least `ρ`, written without an
ambiguous liminf over signed integer labels. -/
def UniformGapLowerDensity (ρ : ℝ) (l : Time → ℤ → ℝ) : Prop :=
  ∀ T : Time, ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m : ℤ, M ≤ m.natAbs → m ≠ 0 →
    ∀ t ≤ T, ρ-ε ≤ gapAverage (l t) 1 m

/-- The mean gap is monotone in every scalar gap, on either signed block. -/
theorem gapAverage_one_mono {l q : ℤ → ℝ} (h : ∀ i, l i ≤ q i) (m : ℤ) :
    gapAverage l 1 m ≤ gapAverage q 1 m := by
  simp only [gapAverage, Real.rpow_eq_pow, Real.rpow_one]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => h i)) (Nat.cast_nonneg _)

/-- A regular gap path has its stated density as a uniform compact-time
lower density. This is the elementary consequence of its uniform density
error control, independent of any stochastic equation. -/
theorem RegularGapPath.uniformGapLowerDensity
    {x : Time → ℤ → ℝ} {κ ρ p : ℝ} (h : RegularGapPath κ ρ p x) (hκ : 0 < κ) :
    UniformGapLowerDensity ρ (fun t => realGaps (x t)) := by
  intro T ε hε
  obtain ⟨D, A, hDA⟩ := h.2.2 T
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((particle_error_div_tendsto_zero hκ 0 D).eventually_le_const hε)
  refine ⟨M, ?_⟩
  intro m hm hm0 t ht
  have hden : 0 < |(m : ℝ)| := abs_pos.mpr (by exact_mod_cast hm0)
  have hdev := (hDA t ht).particle_deviation (h.1 t) hm0
  have habs : (m.natAbs : ℝ) = |(m : ℝ)| := by
    simpa only [Int.cast_natCast, Int.cast_abs] using
      congrArg (fun k : ℤ => (k : ℝ)) (Int.natCast_natAbs m)
  have herr := hM m.natAbs hm
  simp only [zero_add, habs] at herr
  have hid : |x t m-x t 0-ρ*(m : ℝ)| = |(m : ℝ)| * |gapAverage (realGaps (x t)) 1 m-ρ| := by
    rw [← gapAverage_realGaps_mul_label (h.1 t) hm0, ← sub_mul, abs_mul, mul_comm]
  rw [hid] at hdev
  have he : |gapAverage (realGaps (x t)) 1 m-ρ| ≤ ε := by
    apply le_trans _ herr
    apply (le_div_iff₀ hden).mpr
    nlinarith
  have hh := (abs_le.mp he).1
  linarith

/-- Lower density is preserved by pointwise enlargement of all gaps. -/
theorem UniformGapLowerDensity.mono {ρ : ℝ} {l q : Time → ℤ → ℝ}
    (h : UniformGapLowerDensity ρ l) (hcomp : ∀ t i, l t i ≤ q t i) :
    UniformGapLowerDensity ρ q := by
  intro T ε hε
  obtain ⟨M, hM⟩ := h T ε hε
  exact ⟨M, fun m hm hm0 t ht => (hM m hm hm0 t ht).trans
    (gapAverage_one_mono (hcomp t) m)⟩

/-- The actual upper limit has uniform compact-time lower density at
least the supplied regular lower process's density. Together with the
checked positivity and continuity, this is the source's upper-limit
`underline P` qualification used before greatest-solution comparison. -/
theorem ae_upper_envelope_uniform_lower_density
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F G : Filtration Time m}
    {B Y : Particles Ω} {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    {C β κ ρ p γ : ℝ} {U : ℕ → Particles Ω}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hx : StrictMono x) (hβ : 0 ≤ β) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ)
    (hU : ∀ N, FiniteDysonSolution P F B β (upperEnvelopeRow a C hcap N).labels
      (upperEnvelopeRow a C hcap N).positions (U N))
    (hY : RegularDysonSolution P G B β κ ρ p γ x Y) :
    ∀ᵐ ω ∂P, UniformGapLowerDensity ρ
      (fun t i => (upperEnvelopeGapLimit a C hcap U i t ω).toReal) := by
  filter_upwards [ae_upperEnvelopeGapLimit_dominates_regular hcap hlim hx hβ hκ hκ1 hρ hU hY,
    hY.2] with ω hb hy
  apply (hy.2.1.uniformGapLowerDensity hκ).mono
  intro t i
  have hh := ENNReal.toReal_mono (upperEnvelopeGapLimit_ne_top hcap hlim i t ω) (hb i t)
  rwa [ENNReal.toReal_ofReal (hy.2.1.1 t i).le] at hh

end
end InfiniteDyson
