module
public import MatrixBMDrift.AppendixAGlobalConsistentExhaustion

/-! # The path glued along the actual increasing compact exit clocks -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
namespace MatrixBMDrift

def appendixLifetime {Ω : Type*} (τ : ℕ → Ω → Time) (ω : Ω) : ℝ≥0∞ := ⨆ k, (τ k ω : ℝ≥0∞)

def appendixGluedPath {Ω : Type*} {n : ℕ} (Y : ℕ → Time → Ω → Row n)
    (τ : ℕ → Ω → Time) (t : Time) (ω : Ω) : Row n := by
  classical
  exact if h : ∃ k, t < τ k ω then Y (Classical.choose h) t ω else 0

lemma lt_appendixLifetime_iff {Ω : Type*} (τ : ℕ → Ω → Time) (ω : Ω) (t : Time) :
    (t:ℝ≥0∞) < appendixLifetime τ ω ↔ ∃ k, t < τ k ω := by
  simp only [appendixLifetime,lt_iSup_iff,ENNReal.coe_lt_coe]

/-- Every available compact representative gives exactly the same glued path. -/
lemma appendixGluedPath_eq {Ω : Type*} {n : ℕ} (Y : ℕ → Time → Ω → Row n)
    (τ : ℕ → Ω → Time) (ω : Ω)
    (hc : ∀ k l, k ≤ l → ∀ s ≤ τ k ω, Y k s ω = Y l s ω)
    (k : ℕ) (t : Time) (ht : t ≤ τ k ω) (hlife : (t:ℝ≥0∞) < appendixLifetime τ ω) :
    appendixGluedPath Y τ t ω = Y k t ω := by
  have hex := (lt_appendixLifetime_iff τ ω t).mp hlife
  rw [appendixGluedPath,dif_pos hex]
  have hj := Classical.choose_spec hex
  rcases le_total (Classical.choose hex) k with h | h
  · exact hc _ _ h t hj.le
  · exact (hc _ _ h t ht).symm

/-- Continuity is inherited locally from one of the actual chart solutions
at every time strictly before the exhaustion lifetime. -/
theorem appendixGluedPath_continuousAt {Ω : Type*} {n : ℕ}
    (Y : ℕ → Time → Ω → Row n) (τ : ℕ → Ω → Time) (ω : Ω)
    (hc : ∀ k l, k ≤ l → ∀ s ≤ τ k ω, Y k s ω = Y l s ω)
    (hY : ∀ k, Continuous (fun t => Y k t ω)) (t : Time)
    (ht : (t:ℝ≥0∞) < appendixLifetime τ ω) : ContinuousAt (fun s => appendixGluedPath Y τ s ω) t := by
  obtain ⟨k,hk⟩ := (lt_appendixLifetime_iff τ ω t).mp ht
  have he : (fun s => appendixGluedPath Y τ s ω) =ᶠ[𝓝 t] (fun s => Y k s ω) := by
    filter_upwards [Iio_mem_nhds hk] with s hs
    exact appendixGluedPath_eq Y τ ω hc k s hs.le
      ((lt_appendixLifetime_iff τ ω s).mpr ⟨k,hs⟩)
  exact ContinuousAt.congr (hY k).continuousAt he.symm

/-- A glued prefix strictly below one chart exit is literally that chart's
entire prefix, including its initial point. -/
lemma appendixGluedPath_prefix {Ω : Type*} {n : ℕ} (Y : ℕ → Time → Ω → Row n)
    (τ : ℕ → Ω → Time) (ω : Ω)
    (hc : ∀ k l, k ≤ l → ∀ s ≤ τ k ω, Y k s ω = Y l s ω)
    (k : ℕ) (T : Time) (hT : T < τ k ω) :
    ∀ s ≤ T, appendixGluedPath Y τ s ω = Y k s ω := by
  intro s hs
  exact appendixGluedPath_eq Y τ ω hc k s (hs.trans hT.le)
    ((lt_appendixLifetime_iff τ ω s).mpr ⟨k,hs.trans_lt hT⟩)

end MatrixBMDrift
