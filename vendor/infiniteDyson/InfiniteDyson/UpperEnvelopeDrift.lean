module

public import InfiniteDyson.EnvelopeGapDriftLimit

/-! Actual pointwise upper-envelope drift passage in Assiotis–Li,
arXiv:2609.26386v1, Proposition 8.15, (8.18). All finite supports,
comparisons, compact caps and summability are discharged. A supplied
regular infinite lower solution remains explicit. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- Anchored particle reconstruction of the real upper gap limit. -/
def upperEnvelopeLimitPositions {Ω : Type*} (a : ℕ → FiniteRow) (C : ℝ)
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (U : ℕ → Particles Ω) (t : Time) (ω : Ω) : ℤ → ℝ :=
  gapPrimitive (fun i => (upperEnvelopeGapLimit a C hcap U i t ω).toReal)

@[simp] theorem realGaps_upperEnvelopeLimitPositions {Ω : Type*} (a : ℕ → FiniteRow) (C : ℝ)
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (U : ℕ → Particles Ω) (t : Time) (ω : Ω) :
    realGaps (upperEnvelopeLimitPositions a C hcap U t ω) =
      fun i => (upperEnvelopeGapLimit a C hcap U i t ω).toReal := realGaps_gapPrimitive _

/-- Actual upper gap convergence in real coordinates, after the inactive
early terms are removed by the proved support exhaustion. -/
theorem ae_upper_envelope_real_gaps_tendsto
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B : Particles Ω} {a : ℕ → FiniteRow} {x : ℤ → ℝ} {C β : ℝ} {U : ℕ → Particles Ω}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C) (hβ : 0 ≤ β)
    (hU : ∀ N, FiniteDysonSolution P F B β (upperEnvelopeRow a C hcap N).labels
      (upperEnvelopeRow a C hcap N).positions (U N))
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal))) :
    ∀ᵐ ω ∂P, ∀ i t, Tendsto (fun N => realGaps (fun j => U N j t ω) i)
      atTop (𝓝 (realGaps (upperEnvelopeLimitPositions a C hcap U t ω) i)) := by
  classical
  filter_upwards [ae_upperEnvelopeGapLimit_toReal_tendsto hcap hβ hU hlim,
    ae_all_iff.mpr (fun N => (hU N).2)] with ω ht hu
  intro i t
  rw [realGaps_upperEnvelopeLimitPositions]
  apply (ht i t).congr'
  filter_upwards [eventually_mem_supGapSupport hlim i] with N hi
  have hi' := (upperEnvelopeRow_hasGap_iff hcap N i).mpr hi
  rw [finiteGapProcess, ite_eq_left hi', ENNReal.toReal_ofReal]
  exact (sub_pos.mpr ((hu N).2.1 t i (i+1) hi'.1 hi'.2 (by omega))).le

/-- The actual finite upper drifts converge pointwise at every time to the
absolutely convergent compression drift of the constructed upper limit.
The proof uses the supplied regular lower process only as the proved
summable reciprocal-product majorant from (8.18). -/
theorem ae_upper_envelope_pointwise_drift_limit
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F G : Filtration Time m}
    {B Y : Particles Ω} {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    {C β κ ρ p γ : ℝ} {U : ℕ → Particles Ω}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hx : StrictMono x) (hβ : 0 ≤ β) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ)
    (hU : ∀ N, FiniteDysonSolution P F B β (upperEnvelopeRow a C hcap N).labels
      (upperEnvelopeRow a C hcap N).positions (U N))
    (hY : RegularDysonSolution P G B β κ ρ p γ x Y) :
    ∀ᵐ ω ∂P, ∀ i t, Tendsto
      (fun N => finiteGapDrift (upperEnvelopeRow a C hcap N).labels (fun j => U N j t ω) i)
      atTop (𝓝 (absoluteAdjacentGapDrift (upperEnvelopeLimitPositions a C hcap U t ω) i)) := by
  classical
  filter_upwards [ae_upper_envelope_real_gaps_tendsto hcap hβ hU hlim,
    ae_upperEnvelopeGapLimit_pos hcap hlim hx hβ hκ hκ1 hρ hU hY,
    ae_upperEnvelopeGapLimit_dominates_regular hcap hlim hx hβ hκ hκ1 hρ hU hY,
    ae_upperEnvelopeGapLimit_compact_cap hcap hβ hU hlim,
    ae_all_iff.mpr (fun N => (hU N).2), hY.2] with ω ht hp hb hM hu hy
  intro i t
  have hz : StrictMono (upperEnvelopeLimitPositions a C hcap U t ω) := by
    apply strictMono_int_of_lt_succ
    intro j
    apply sub_pos.mp
    change 0 < realGaps (upperEnvelopeLimitPositions a C hcap U t ω) j
    rw [realGaps_upperEnvelopeLimitPositions]
    exact hp j t
  have hlabels (k : ℤ) : ∀ᶠ N in atTop, k ∈ (upperEnvelopeRow a C hcap N).labels := by
    filter_upwards [eventually_mem_supGapSupport hlim k] with N hk
    exact ((upperEnvelopeRow_hasGap_iff hcap N k).mpr hk).1
  have horder (N : ℕ) : StrictMonoOn (fun j => U N j t ω)
      (Icc (upperEnvelopeRow a C hcap N).left (upperEnvelopeRow a C hcap N).right) := by
    intro j hj k hk hjk
    exact (hu N).2.1 t j k (Finset.mem_Icc.mpr hj) (Finset.mem_Icc.mpr hk) hjk
  have hcompare (N : ℕ) (j : ℤ) (hj : j ∈ Finset.Ico
      (upperEnvelopeRow a C hcap N).left (upperEnvelopeRow a C hcap N).right) :
      realGaps (fun k => Y k t ω) j ≤ realGaps (fun k => U N k t ω) j := by
    have hj' := (FiniteRow.hasGap_iff_mem_Ico _ j).mpr hj
    have hh := (hb j t).trans (iInf_le
      (fun N => finiteGapProcess (upperEnvelopeRow a C hcap N) (U N) j t ω) N)
    rw [finiteGapProcess, ite_eq_left hj'] at hh
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    have hup : 0 ≤ realGaps (fun k => U N k t ω) j :=
      (sub_pos.mpr ((hu N).2.1 t j (j+1) hj'.1 hj'.2 (by omega))).le
    rw [ENNReal.toReal_ofReal (hy.2.1.1 t j).le, ENNReal.toReal_ofReal hup] at hr
    exact hr
  obtain ⟨N₀, _, hMT⟩ := hM i
  obtain ⟨M, hM0, hMN, _⟩ := hMT t
  apply finite_gap_drifts_tendsto_of_regular_lower i hlabels hz
    (hy.2.1.regularGaps_at t) hκ hρ hM0 (fun j => ht j t)
    (Eventually.of_forall horder) (Eventually.of_forall hcompare)
  filter_upwards [eventually_ge_atTop N₀] with N hN
  exact hMN N hN t le_rfl

end
end InfiniteDyson
