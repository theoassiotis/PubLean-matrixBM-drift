module

public import InfiniteDyson.UpperEnvelopeDrift
public import InfiniteDyson.RegularGapCompressionBounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The compact domination and time-integral passage in Assiotis–Li,
arXiv:2609.26386v1, Proposition 8.15, (8.18). The regular lower solution
is explicit; finite continuity, both tails and the compact drift bound are proved. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- Local uniform bounds and pointwise convergence pass through every
finite real time integral after clamping at zero. -/
theorem clamped_integrals_tendsto_of_compact_bound
    {f : ℕ → Time → ℝ} {g : Time → ℝ}
    (hcont : ∀ᶠ N in atTop, Continuous (f N))
    (hpoint : ∀ t, Tendsto (fun N => f N t) atTop (𝓝 (g t)))
    (hcap : ∀ T : Time, ∃ N₀ : ℕ, ∃ C : ℝ, ∀ N ≥ N₀, ∀ t ≤ T, ‖f N t‖ ≤ C) :
    ∀ a b : ℝ,
      IntervalIntegrable (fun r => g r.toNNReal) volume a b ∧
      Tendsto (fun N => ∫ r in a..b, f N r.toNNReal) atTop
        (𝓝 (∫ r in a..b, g r.toNNReal)) := by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hcont
  have hgm : AEStronglyMeasurable (fun r : ℝ => g r.toNNReal) volume := by
    apply aestronglyMeasurable_of_tendsto_ae atTop
      (fun N => ((hN₁ (N+N₁) (by omega)).comp continuous_real_toNNReal).aestronglyMeasurable)
    exact Eventually.of_forall (fun r => (hpoint r.toNNReal).comp (tendsto_add_atTop_nat N₁))
  intro a b
  let T : Time := max a.toNNReal b.toNNReal
  obtain ⟨N₀, C, hC⟩ := hcap T
  have hrt (r : ℝ) (hr : r ∈ Set.uIoc a b) : r.toNNReal ≤ T := by
    apply Real.toNNReal_le_iff_le_coe.mpr
    exact hr.2.trans (max_le ((Real.le_coe_toNNReal a).trans (by exact_mod_cast le_max_left a.toNNReal b.toNNReal))
      ((Real.le_coe_toNNReal b).trans (by exact_mod_cast le_max_right a.toNNReal b.toNNReal)))
  have hgb (r : ℝ) (hr : r ∈ Set.uIoc a b) : ‖g r.toNNReal‖ ≤ C := by
    apply le_of_tendsto ((hpoint r.toNNReal).norm)
    filter_upwards [eventually_ge_atTop N₀] with N hN
    exact hC N hN _ (hrt r hr)
  have hiC : Integrable (fun _ : ℝ => C) (volume.restrict (Set.uIoc a b)) := by
    exact (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => C) volume a b).def'
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff]
    apply hiC.mono' hgm.restrict
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    exact hgb r hr
  · apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    · filter_upwards [hcont] with N hN
      exact (hN.comp continuous_real_toNNReal).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop N₀] with N hN
      exact Eventually.of_forall (fun r hr => hC N hN _ (hrt r hr))
    · exact intervalIntegrable_const
    · exact Eventually.of_forall (fun r _ => hpoint r.toNNReal)

/-- Actual finite upper drifts admit a single compact bound for all
sufficiently late systems; no integrable-majorant premise is left over. -/
theorem ae_upper_envelope_compact_drift_bound
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F G : Filtration Time m}
    {B Y : Particles Ω} {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    {C β κ ρ p γ : ℝ} {U : ℕ → Particles Ω}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hx : StrictMono x) (hβ : 0 ≤ β) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ)
    (hU : ∀ N, FiniteDysonSolution P F B β (upperEnvelopeRow a C hcap N).labels
      (upperEnvelopeRow a C hcap N).positions (U N))
    (hY : RegularDysonSolution P G B β κ ρ p γ x Y) :
    ∀ᵐ ω ∂P, ∀ i T, ∃ N₀ : ℕ, ∃ A : ℝ, 0 ≤ A ∧
      ∀ N ≥ N₀, ∀ t ≤ T,
        ‖finiteGapDrift (upperEnvelopeRow a C hcap N).labels (fun j => U N j t ω) i‖ ≤ A := by
  classical
  filter_upwards [ae_upperEnvelopeGapLimit_dominates_regular hcap hlim hx hβ hκ hκ1 hρ hU hY,
    ae_upperEnvelopeGapLimit_compact_cap hcap hβ hU hlim,
    ae_all_iff.mpr (fun N => (hU N).2), hY.2] with ω hb hM hu hy
  have hcompare (N : ℕ) (t : Time) (j : ℤ) (hj : (upperEnvelopeRow a C hcap N).HasGap j) :
      realGaps (fun k => Y k t ω) j ≤ realGaps (fun k => U N k t ω) j := by
    have hh := (hb j t).trans (iInf_le
      (fun N => finiteGapProcess (upperEnvelopeRow a C hcap N) (U N) j t ω) N)
    rw [finiteGapProcess, ite_eq_left hj] at hh
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    have hup : 0 ≤ realGaps (fun k => U N k t ω) j :=
      (sub_pos.mpr ((hu N).2.1 t j (j+1) hj.1 hj.2 (by omega))).le
    rw [ENNReal.toReal_ofReal (hy.2.1.1 t j).le, ENNReal.toReal_ofReal hup] at hr
    exact hr
  intro i T
  obtain ⟨N₀, hi, hMT⟩ := hM i
  obtain ⟨M, hM0, hMN, _⟩ := hMT T
  obtain ⟨D, hD0, hD⟩ := hy.2.1.exists_compact_reciprocalProduct_cap (hy.1 0) hκ hρ i T
  have hrep : Continuous (fun t => 2 / realGaps (fun j => Y j t ω) i) :=
    continuous_const.div (hy.2.1.2.1 i) (fun t => ne_of_gt (hy.2.1.1 t i))
  let A := compactPrefixAbs (fun t => 2 / realGaps (fun j => Y j t ω) i) T
  refine ⟨N₀, A+M*D, add_nonneg (compactPrefixAbs_nonneg hrep T) (mul_nonneg hM0 hD0), ?_⟩
  intro N hN t ht
  have hi' := (upperEnvelopeRow_hasGap_iff hcap N i).mpr (supGapSupport_mono a hN hi)
  have ho : StrictMonoOn (fun j => U N j t ω)
      (Icc (upperEnvelopeRow a C hcap N).left (upperEnvelopeRow a C hcap N).right) := by
    intro j hj k hk hjk
    exact (hu N).2.1 t j k (Finset.mem_Icc.mpr hj) (Finset.mem_Icc.mpr hk) hjk
  have hh := norm_finiteGapDrift_le_regular_majorant ho (hy.2.1.regularGaps_at t)
    hκ hρ hi'.1 hi'.2
    (fun j hj => hcompare N t j ((FiniteRow.hasGap_iff_mem_Ico _ j).mpr hj)) (hMN N hN t ht)
  exact hh.trans (add_le_add ((le_abs_self _).trans (le_compactPrefixAbs hrep ht))
    (mul_le_mul_of_nonneg_left (hD t ht) hM0))

/-- Every actual finite upper drift time integral converges, and the
limiting compression drift is locally integrable on all real endpoints.
The supplied regular lower solution is the only infinite existence input. -/
theorem ae_upper_envelope_integrated_drift_limit
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F G : Filtration Time m}
    {B Y : Particles Ω} {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    {C β κ ρ p γ : ℝ} {U : ℕ → Particles Ω}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hx : StrictMono x) (hβ : 0 ≤ β) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ)
    (hU : ∀ N, FiniteDysonSolution P F B β (upperEnvelopeRow a C hcap N).labels
      (upperEnvelopeRow a C hcap N).positions (U N))
    (hY : RegularDysonSolution P G B β κ ρ p γ x Y) :
    ∀ᵐ ω ∂P, ∀ i, ∀ a₀ b₀ : ℝ,
      IntervalIntegrable (fun r => absoluteAdjacentGapDrift
        (upperEnvelopeLimitPositions a C hcap U r.toNNReal ω) i) volume a₀ b₀ ∧
      Tendsto (fun N => ∫ r in a₀..b₀, finiteGapDrift (upperEnvelopeRow a C hcap N).labels
        (fun j => U N j r.toNNReal ω) i) atTop
        (𝓝 (∫ r in a₀..b₀, absoluteAdjacentGapDrift
          (upperEnvelopeLimitPositions a C hcap U r.toNNReal ω) i)) := by
  filter_upwards [ae_upper_envelope_pointwise_drift_limit hcap hlim hx hβ hκ hκ1 hρ hU hY,
    ae_upper_envelope_compact_drift_bound hcap hlim hx hβ hκ hκ1 hρ hU hY,
    ae_all_iff.mpr (fun N => (hU N).2)] with ω hp hbound hu
  intro i
  apply clamped_integrals_tendsto_of_compact_bound _ (fun t => hp i t)
    (fun T => by obtain ⟨N₀, A, _, hA⟩ := hbound i T; exact ⟨N₀, A, hA⟩)
  filter_upwards [eventually_mem_supGapSupport hlim i] with N hi
  have hi' := (upperEnvelopeRow_hasGap_iff hcap N i).mpr hi
  exact (continuous_finiteDrift _ _ (hu N).1 (hu N).2.1 hi'.2).sub
    (continuous_finiteDrift _ _ (hu N).1 (hu N).2.1 hi'.1)

end
end InfiniteDyson
