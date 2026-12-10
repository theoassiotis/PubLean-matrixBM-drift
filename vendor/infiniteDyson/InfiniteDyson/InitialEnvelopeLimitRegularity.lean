module

public import InfiniteDyson.LowerEnvelopeRegularity

/-! Deterministic initial-limit consequences of Assiotis–Li,
arXiv:2609.26386v1, (8.9)–(8.10). These results require no infinite
stochastic existence theorem. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- The positive regular lower envelope already forces strict ordering of
the limiting initial configuration, even if it is not assumed separately. -/
theorem RegularApproximation.strictMono
    {κ ρ p : ℝ} {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    (ha : RegularApproximation κ ρ p a x) : StrictMono x := by
  obtain ⟨C, N₀, density, _, _, htail, _⟩ := ha.2
  have hreg := (htail N₀ le_rfl).2.1
  apply strictMono_int_of_lt_succ
  intro i
  have hpos : 0 < infGaps a N₀ i := (ENNReal.toReal_pos_iff.mp (hreg.1 i)).1
  have hle := (infGaps_monotone a i).ge_of_tendsto (infGaps_tendsto ha.1 i) N₀
  exact sub_pos.mp (ENNReal.ofReal_pos.mp (hpos.trans_le hle))

/-- The same finite-gap cap bounds every real limiting gap. -/
theorem limiting_gap_le_uniform_finite_cap
    {a : ℕ → FiniteRow} {x : ℤ → ℝ} {C : ℝ}
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hcap : ∀ N i, (a N).HasGap i → realGaps (a N).positions i ≤ C) (i : ℤ) :
    realGaps x i ≤ C := by
  have hc := (positions_tendsto_of_padded_tendsto (hlim (i+1))).sub
    (positions_tendsto_of_padded_tendsto (hlim i))
  apply le_of_tendsto hc
  filter_upwards [eventually_mem_labels_of_padded_tendsto (hlim i),
    eventually_mem_labels_of_padded_tendsto (hlim (i+1))] with N hi hi1
  exact hcap N i ⟨hi, hi1⟩

/-- A bounded nonnegative gap vector has the corresponding bounded
averaged positive moment, with the exact signed integer block convention. -/
theorem gapAverage_le_of_uniform_cap {l : ℤ → ℝ} {C p : ℝ}
    (hpos : ∀ i, 0 ≤ l i) (hcap : ∀ i, l i ≤ C) (hp : 0 ≤ p)
    {m : ℤ} (hm : m ≠ 0) : gapAverage l p m ≤ Real.rpow C p := by
  have hcard : 0 < ((gapBlock m).card : ℝ) := by
    rw [gapBlock_card]
    exact abs_pos.mpr (by exact_mod_cast hm)
  unfold gapAverage
  apply (div_le_iff₀ hcard).mpr
  calc
    ∑ i ∈ gapBlock m, Real.rpow (l i) p ≤ ∑ _i ∈ gapBlock m, Real.rpow C p :=
      Finset.sum_le_sum (fun i _ => Real.rpow_le_rpow (hpos i) (hcap i) hp)
    _ = Real.rpow C p * ((gapBlock m).card : ℝ) := by simp [mul_comm]

/-- The density-error part of (8.9) passes to the limiting initial gaps
with the same uniform constant. -/
theorem lower_envelope_density_bound_tendsto
    {a : ℕ → FiniteRow} {x : ℤ → ℝ} {density : ℕ → ℝ} {κ ρ C : ℝ}
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hx : StrictMono x) (hden : Tendsto density atTop (𝓝 ρ))
    (hbound : ∀ᶠ N in atTop, ∀ m : ℤ, m ≠ 0 →
      Real.rpow |(m : ℝ)| κ * |gapAverage (fun i => (infGaps a N i).toReal) 1 m-density N| ≤ C)
    {m : ℤ} (hm : m ≠ 0) :
    Real.rpow |(m : ℝ)| κ * |gapAverage (realGaps x) 1 m-ρ| ≤ C := by
  have hsum := tendsto_finsetSum (gapBlock m) (fun i _ => infGaps_toReal_tendsto hlim hx i)
  have havg : Tendsto (fun N => gapAverage (fun i => (infGaps a N i).toReal) 1 m)
      atTop (𝓝 (gapAverage (realGaps x) 1 m)) := by
    simpa only [gapAverage, Real.rpow_eq_pow, Real.rpow_one] using! hsum.div_const ((gapBlock m).card : ℝ)
  have hc := ((havg.sub hden).abs).const_mul (Real.rpow |(m : ℝ)| κ)
  exact le_of_tendsto hc (hbound.mono (fun N hN => hN m hm))

/-- With the source's positive moment exponent, the unchanged regular
approximation predicate itself proves regularity of the limiting initial
configuration. The density bound uses its uniform (8.9) constant and the
moment bound uses (8.10). -/
theorem RegularApproximation.regularGaps_limit
    {κ ρ p : ℝ} {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    (ha : RegularApproximation κ ρ p a x) (hp : 0 ≤ p) :
    RegularGaps κ ρ p (realGaps x) := by
  obtain ⟨C, N₀, density, _, hden, htail, hcap⟩ := ha.2
  have hx := ha.strictMono
  have hpos (i : ℤ) : 0 < realGaps x i := sub_pos.mpr (hx (by omega))
  refine ⟨hpos, C, Real.rpow C p, ?_⟩
  intro m hm
  constructor
  · apply lower_envelope_density_bound_tendsto ha.1 hx hden _ hm
    filter_upwards [eventually_ge_atTop N₀] with N hN
    exact (htail N hN).2.2
  · exact gapAverage_le_of_uniform_cap (fun i => (hpos i).le)
      (limiting_gap_le_uniform_finite_cap ha.1 hcap) hp hm

end
end InfiniteDyson
