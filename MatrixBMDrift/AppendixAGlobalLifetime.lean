module
public import MatrixBMDrift.AppendixAGlobalInteriorCharts

/-! # Positive maximal chart lifetime and strict clock growth -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
namespace MatrixBMDrift

/-- Strict chart inclusions make the actual clocks strictly increase. Thus
every finite chart exit lies strictly within the glued lifetime. -/
theorem appendix_exhaustion_lifetime_properties {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {B : Fin n → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {ℱ : Filtration Time mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {b₀ σ₀ : Row n → Row n} {ξ : Ω → Row n} (k₀ : ℕ)
    (S : ∀ k, AppendixChartSystem B hB ℱ hBa hind b₀ σ₀ (appendixCompactChart n (k₀+k)) ξ)
    (hξK : ∀ᵐ ω ∂P, ξ ω ∈ appendixCompactChart n k₀)
    (hcons : ∀ᵐ ω ∂P, ∀ k l : ℕ, k ≤ l →
      appendixCompactExit (appendixCompactChart n (k₀+k)) (S k).Y (k+1) ω ≤
        appendixCompactExit (appendixCompactChart n (k₀+l)) (S l).Y (l+1) ω ∧
      ∀ t ≤ appendixCompactExit (appendixCompactChart n (k₀+k)) (S k).Y (k+1) ω,
        (S k).Y t ω = (S l).Y t ω) :
    let τ := fun k => appendixCompactExit (appendixCompactChart n (k₀+k)) (S k).Y (k+1)
    ∀ᵐ ω ∂P, StrictMono (fun k => τ k ω) ∧ 0 < appendixLifetime τ ω ∧
      (∀ k, (τ k ω:ℝ≥0∞) < appendixLifetime τ ω) ∧
      (∀ t : Time, (t:ℝ≥0∞) < appendixLifetime τ ω →
        appendixGluedPath (fun k => (S k).Y) τ t ω ∈ positiveChamber n) := by
  dsimp only
  let K := fun k => appendixCompactChart n (k₀+k)
  let τ := fun k => appendixCompactExit (K k) (S k).Y (k+1)
  have hcont := ae_all_iff.mpr (fun k => (S k).solution.2.1)
  have hinit := ae_all_iff.mpr (fun k => (S k).solution.2.2.2.1)
  filter_upwards [hcons,hcont,hinit,hξK] with ω hc hcontinuous hi hstart
  have hstartk (k : ℕ) : ξ ω ∈ K k := monotone_appendixCompactChart n (Nat.le_add_right k₀ k) hstart
  have hstay (k : ℕ) := appendixCompactExit_prefix (K k) (isClosed_appendixCompactChart n (k₀+k))
    (S k).Y (k+1) ω (hcontinuous k) ((hi k) ▸ hstartk k)
  have hstrict : StrictMono (fun k => τ k ω) := by
    apply strictMono_nat_of_lt_succ
    intro k
    apply appendixCompactExit_lt_of_interior (K (k+1))
      (appendixCompactChart_compl_nonempty hn _) (S (k+1)).Y (((k+1:ℕ):Time)+1) (τ k ω) ω (hcontinuous (k+1))
    · exact (hc k (k+1) (Nat.le_succ k)).1
    · exact (appendixCompactExit_le (K k) (S k).Y (k+1) ω).trans_lt (by exact_mod_cast Nat.lt_succ_self (k+1))
    · rw [← (hc k (k+1) (Nat.le_succ k)).2 (τ k ω) le_rfl]
      exact appendixCompactChart_subset_interior (by omega) (hstay k _ le_rfl)
  have hτlife (k : ℕ) : (τ k ω:ℝ≥0∞) < appendixLifetime τ ω :=
    (ENNReal.coe_lt_coe.mpr (hstrict (Nat.lt_succ_self k))).trans_le (le_iSup (fun j => (τ j ω:ℝ≥0∞)) (k+1))
  have hpositive : 0 < appendixLifetime τ ω := lt_of_le_of_lt zero_le (hτlife 0)
  refine ⟨hstrict,hpositive,hτlife,?_⟩
  intro t ht
  obtain ⟨k,hk⟩ := (lt_appendixLifetime_iff τ ω t).mp ht
  rw [appendixGluedPath_eq _ τ ω (fun k l hkl => (hc k l hkl).2) k t hk.le ht]
  exact appendixCompactChart_subset_positiveChamber n (k₀+k) (hstay k t hk.le)

end MatrixBMDrift
