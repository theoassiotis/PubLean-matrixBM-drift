module
public import MatrixBMDrift.AppendixAGlobalExhaustion
public import LaguerreEvolution.Internal.ClosedExitStoppingApproximation

/-!
# Exact compact-chart exit prefixes for the Appendix-A construction

The clock is the source library's raw capped closed-exit clock. Its canonical
countable approximations are available upstream. This module proves the exact
pathwise prefix bounds and the original-drift equation at that clock; it does
not silently promote a merely a.e. continuous raw process to an everywhere
continuous adapted process, or assert a raw stopping-time property.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
namespace MatrixBMDrift

/-- Capped first approach to the boundary of a compact chart, using the genuine
closed-exit clock and the distance to the complement. -/
def appendixCompactExit {Ω : Type*} {n : ℕ} (K : Set (Row n))
    (Y : Time → Ω → Row n) (T : Time) : Ω → Time :=
  boundedClosedExitTime (fun t ω => Metric.infDist (Y t ω) Kᶜ) T

lemma appendixCompactExit_le {Ω : Type*} {n : ℕ} (K : Set (Row n))
    (Y : Time → Ω → Row n) (T : Time) (ω : Ω) : appendixCompactExit K Y T ω ≤ T :=
  boundedClosedExitTime_le _ _ _

/-- A continuous path started in a closed chart remains in that chart through
its raw closed-exit clock, including the terminal boundary point. -/
theorem appendixCompactExit_prefix {Ω : Type*} {n : ℕ} (K : Set (Row n))
    (hK : IsClosed K) (Y : Time → Ω → Row n) (T : Time) (ω : Ω)
    (hY : Continuous (fun t => Y t ω)) (hY0 : Y 0 ω ∈ K) :
    ∀ t ≤ appendixCompactExit K Y T ω, Y t ω ∈ K := by
  intro t ht
  by_cases hq0 : appendixCompactExit K Y T ω = 0
  · have ht0 : t = 0 := le_antisymm (hq0 ▸ ht) bot_le
    simpa only [ht0] using hY0
  · have hm : MapsTo (fun s => Y s ω) (Ico 0 (appendixCompactExit K Y T ω)) K := by
      intro s hs
      have hp := boundedClosedExitTime_before (fun t ω => Metric.infDist (Y t ω) Kᶜ) T ω s hs.2
      by_contra hn
      rw [Metric.infDist_zero_of_mem hn] at hp
      exact (lt_irrefl 0) hp
    apply hm.closure_left hY hK
    rw [closure_Ico (Ne.symm hq0)]
    exact ⟨bot_le, ht⟩

/-- Exact equations at every capped chart exit for the actual compact strong
solutions. The supplied integral is a genuine continuous canonical integral of
the bounded extension, and its noise coefficient agrees with the original
coefficient at every time through the chart exit. -/
theorem DiffusionFamily.IsAdmissible.exists_appendix_compact_exitSDE
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ} (rate : Row n)
    (hr : ∀ i, 0 ≤ rate i) (K : Set (Row n)) (hK : IsCompact K) (hconv : Convex ℝ K)
    (hinside : K ⊆ appendixRegularDomain D rate)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Fin n → Time → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration Time mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (ξ : Ω → Row n) (hξ : StronglyMeasurable[ℱ 0] ξ)
    (hξK : ∀ᵐ ω ∂P, ξ ω ∈ K) :
    ∃ b σ : Row n → Row n, ∃ Y J : Time → Ω → Row n,
      EqOn b (appendixSingularDrift D rate) K ∧
      EqOn σ (@appendixDiffusionCoefficient D n) K ∧
      IsAppendixDiagonalStrongSolution B hB ℱ hBa hind b σ ξ Y ∧
      StronglyAdapted ℱ J ∧ (∀ᵐ ω ∂P, Continuous (fun t => J t ω)) ∧
      (∀ i T, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (Y t ω) i) T ∧
        (fun ω => J T ω i) =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      (∀ᵐ ω ∂P, ∀ T,
        (∀ t ≤ appendixCompactExit K Y T ω,
          Y t ω ∈ K ∧ σ (Y t ω) = appendixDiffusionCoefficient D (Y t ω)) ∧
        ∀ i, Y (appendixCompactExit K Y T ω) ω i = ξ ω i +
          (∫ r in Ioc (0 : ℝ) (appendixCompactExit K Y T ω : ℝ),
            appendixSingularDrift D rate (Y r.toNNReal ω) i) +
          J (appendixCompactExit K Y T ω) ω i) := by
  obtain ⟨b, σ, Y, J, hbEq, hσEq, hsol, hJa, hJc, hJspec, hprefix⟩ :=
    hD.exists_appendix_compact_prefixSDE rate hr K hK hconv hinside P B hB ℱ hBa hind ξ hξ hξK
  refine ⟨b, σ, Y, J, hbEq, hσEq, hsol, hJa, hJc, hJspec, ?_⟩
  filter_upwards [hsol.2.1, hsol.2.2.2.1, hξK, hprefix] with ω hYc hY0 hξKω hp T
  have hstart : Y 0 ω ∈ K := hY0 ▸ hξKω
  have hstay := appendixCompactExit_prefix K hK.isClosed Y T ω hYc hstart
  exact ⟨fun t ht => ⟨hstay t ht, hσEq (hstay t ht)⟩,
    hp (appendixCompactExit K Y T ω) hstay⟩

end MatrixBMDrift
