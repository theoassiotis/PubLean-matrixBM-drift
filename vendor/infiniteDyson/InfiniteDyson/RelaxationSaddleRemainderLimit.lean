module

public import InfiniteDyson.RelaxationSaddleRemainder
public import InfiniteDyson.RelaxationSaddleGlobalGeometry

/-! Unconditional horizontal-saddle remainder estimates for
Assiotis–Li, arXiv:2609.26386v1, Propositions 7.12 and 7.15.
The actual global phase gaps of Lemma 7.9 discharge the analytic inputs. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace InfiniteDyson

/-- The locally uniform inverse-square-root estimate in a compact box,
with no phase-gap hypothesis remaining. -/
theorem PowerCounting.eventually_norm_relaxationSaddleRemainder_le
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ s X t Y : ℝ,
      |s| ≤ R → |X| ≤ R → |t| ≤ R → |Y| ≤ R →
        ‖relaxationSaddleRemainder a ε T s X t Y‖ ≤
          C / Real.sqrt (criticalIndex a T : ℝ) := by
  obtain ⟨d, hd, hg⟩ := h.eventually_exactSaddle_quadratic_gaps ε
  apply h.eventually_norm_relaxationSaddleRemainder_le_of_gaps ε hd _ hR
  simpa only [relaxationSaddleLevel] using hg

/-- Proposition 7.12's compact-supremum estimate, with the four-parameter
uniformity required in Proposition 7.15. -/
theorem PowerCounting.isBigO_relaxationSaddleRemainderSup
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool)
    {K : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hK : IsCompact K) :
    (fun T => relaxationSaddleRemainderSup a ε T K) =O[atTop]
      (fun T => (Real.sqrt (criticalIndex a T : ℝ))⁻¹) := by
  obtain ⟨d, hd, hg⟩ := h.eventually_exactSaddle_quadratic_gaps ε
  apply h.isBigO_relaxationSaddleRemainderSup_of_gaps ε hd _ hK
  simpa only [relaxationSaddleLevel] using hg

/-- The exact deformed horizontal remainder vanishes locally uniformly
in all four rescaled time and space variables. -/
theorem PowerCounting.tendstoLocallyUniformly_relaxationSaddleRemainder
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool) :
    TendstoLocallyUniformly (fun T (p : (ℝ × ℝ) × (ℝ × ℝ)) =>
      relaxationSaddleRemainder a ε T p.1.1 p.1.2 p.2.1 p.2.2) (fun _ => 0) atTop := by
  obtain ⟨d, hd, hg⟩ := h.eventually_exactSaddle_quadratic_gaps ε
  apply h.tendstoLocallyUniformly_relaxationSaddleRemainder_of_gaps ε hd
  simpa only [relaxationSaddleLevel] using hg

/-- The genuine joint integrals on the moving horizontal contours are
absolutely integrable, uniformly eventually on every compact box. -/
theorem PowerCounting.eventually_integrable_relaxationHorizontalSaddleIntegrand
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool)
    {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ T : ℝ in atTop, ∀ s X t Y v : ℝ,
      |s| ≤ R → |X| ≤ R → |t| ≤ R → |Y| ≤ R →
      |v| = relaxationExactSaddle a ε T →
        Integrable (relaxationHorizontalSaddleIntegrand a ε T s X t Y v) := by
  obtain ⟨d, hd, hg⟩ := h.eventually_exactSaddle_quadratic_gaps ε
  apply h.eventually_integrable_relaxationHorizontalSaddleIntegrand_of_gaps ε hd _ hR
  simpa only [relaxationSaddleLevel] using hg

end InfiniteDyson
