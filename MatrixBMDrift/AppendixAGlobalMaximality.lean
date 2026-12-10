module
public import MatrixBMDrift.AppendixAGlobalLifetime

/-! # Finite lifetime forces departure from every compact chamber chart -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
namespace MatrixBMDrift

/-- The glued path is maximal with respect to the explicit compact exhaustion:
if its lifetime is finite, it leaves every fixed chart before that lifetime.
This is a proved explosion alternative, not a nonexplosion hypothesis. -/
theorem appendix_exhaustion_explosion_alternative {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    ∀ᵐ ω ∂P, ∀ T : Time, appendixLifetime τ ω ≤ (T:ℝ≥0∞) →
      ∀ N : ℕ, ∃ t : Time, (t:ℝ≥0∞) < appendixLifetime τ ω ∧
        appendixGluedPath (fun k => (S k).Y) τ t ω ∉ appendixCompactChart n (k₀+N) := by
  dsimp only
  let K := fun k => appendixCompactChart n (k₀+k)
  let τ := fun k => appendixCompactExit (K k) (S k).Y (k+1)
  have hprops := appendix_exhaustion_lifetime_properties hn k₀ S hξK hcons
  have hcont := ae_all_iff.mpr (fun k => (S k).solution.2.1)
  filter_upwards [hcons,hprops,hcont] with ω hc hp hcontinuous T hT N
  obtain ⟨j,hj⟩ := exists_nat_gt (T:ℝ)
  let k := max (N+1) j
  have hNk : N < k := (Nat.lt_succ_self N).trans_le (le_max_left _ _)
  have hcapT : T < (k:Time)+1 := by
    have hTk : (T:ℝ) < (k:ℝ) := hj.trans_le (by exact_mod_cast le_max_right (N+1) j)
    exact_mod_cast (hTk.trans (lt_add_one (k:ℝ)))
  have hτT : τ k ω ≤ T := ENNReal.coe_le_coe.mp ((le_iSup (fun l => (τ l ω:ℝ≥0∞)) k).trans hT)
  have hnot := appendixCompactExit_notMem_interior (K k) (appendixCompactChart_compl_nonempty hn _)
    (S k).Y (k+1) ω (hcontinuous k) (hτT.trans_lt hcapT)
  refine ⟨τ k ω,hp.2.2.1 k,?_⟩
  rw [appendixGluedPath_eq _ τ ω (fun k l hkl => (hc k l hkl).2) k (τ k ω) le_rfl (hp.2.2.1 k)]
  intro hm
  exact hnot (appendixCompactChart_subset_interior (Nat.add_lt_add_left hNk k₀) hm)

end MatrixBMDrift
