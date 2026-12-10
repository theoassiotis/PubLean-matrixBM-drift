module
public import MatrixBMDrift.AppendixAGlobalAdaptedGluing

/-! # The actual canonical noise integrals agree across compact charts -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
namespace MatrixBMDrift

/-- The exact original prefix equations force consistency of the genuine
canonical stochastic integrals, as well as of the state paths. -/
theorem appendix_chart_integrals_consistent {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {B : Fin n → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {ℱ : Filtration Time mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {b₀ σ₀ : Row n → Row n} {K : ℕ → Set (Row n)} {ξ : Ω → Row n}
    (S : ∀ k, AppendixChartSystem B hB ℱ hBa hind b₀ σ₀ (K k) ξ)
    (hK : ∀ k, IsClosed (K k)) (hmono : Monotone K) (hξK : ∀ k, ∀ᵐ ω ∂P, ξ ω ∈ K k)
    (hcons : ∀ᵐ ω ∂P, ∀ k l : ℕ, k ≤ l →
      ∀ t ≤ appendixCompactExit (K k) (S k).Y (k+1) ω, (S k).Y t ω = (S l).Y t ω) :
    ∀ᵐ ω ∂P, ∀ k l : ℕ, k ≤ l →
      ∀ t ≤ appendixCompactExit (K k) (S k).Y (k+1) ω, (S k).J t ω = (S l).J t ω := by
  have hcont := ae_all_iff.mpr (fun k => (S k).solution.2.1)
  have hinit := ae_all_iff.mpr (fun k => (S k).solution.2.2.2.1)
  have hstart := ae_all_iff.mpr hξK
  have heq := ae_all_iff.mpr (fun k => (S k).prefix_equation)
  filter_upwards [hcons,hcont,hinit,hstart,heq] with ω hc hcontinuous hi hs he k l hkl t ht
  have hstay := appendixCompactExit_prefix (K k) (hK k) (S k).Y (k+1) ω (hcontinuous k) ((hi k) ▸ hs k)
  have hmem (s : Time) (hst : s ≤ t) := hstay s (hst.trans ht)
  have hmeml (s : Time) (hst : s ≤ t) : (S l).Y s ω ∈ K l := by
    rw [← hc k l hkl s (hst.trans ht)]
    exact hmono hkl (hmem s hst)
  funext i
  have he1 := he k t hmem i
  have he2 := he l t hmeml i
  have hint : (∫ r in Ioc (0:ℝ) (t:ℝ), b₀ ((S k).Y r.toNNReal ω) i) =
      ∫ r in Ioc (0:ℝ) (t:ℝ), b₀ ((S l).Y r.toNNReal ω) i := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    exact congrArg (fun x => b₀ x i) (hc k l hkl r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht))
  rw [hint,congrFun (hc k l hkl t ht) i] at he1
  exact add_left_cancel (he1.symm.trans he2)

end MatrixBMDrift
