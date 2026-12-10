module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomPhysicalNonregular
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomCausal

/-! The bottom original scalar row from an arbitrary raw measurable
interior initial value, on the supplied Brownian basis. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option Elab.async false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace MatrixBMDrift

/-- The scalar hypotheses construct the actual bottom path, its arbitrary
initial value, original equation on every finite horizon, and own-driver
causal readouts. All selected charts and scalar families are produced. -/
theorem exists_section4StrongBottom_of_regular
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    {a b : ℝ → ℝ} {I : Set ℝ} {c k v : ℝ}
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hL : scalarFellerLowerSigma a b I c k v = ⊤)
    (hU : scalarFellerUpperSigma a b I c k v = ⊤)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (ξ : Ω → I) (hξ : Measurable[ℱ 0] ξ) :
    ∃ (E : ScalarInteriorExhaustion I c)
      (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
      (X : RandomInitialBottomLifetime F R ξ),
      (∀ᵐ ω ∂P, Continuous (fun t => X.path t ω) ∧ ∀ t, X.path t ω ∈ I) ∧
      (∀ T : ℝ≥0, ∃ U : UnreflectedPrefixEquation P B hB ℱ hBa hind
        (fun z => Real.sqrt (2*a z)) b (fun _ => T), U.path=X.path) ∧
      ∀ T : ℝ≥0, ∃ g : I × (Iic T → ℝ) → (Iic T → ℝ), Measurable g ∧
        ∀ᵐ ω ∂P, ∀ s : Iic T, g (ξ ω,fun t => B t.val ω) s=X.path s.val ω := by
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected hc
  obtain ⟨F⟩ := exists_lifetimeScalarKernelFamily_of_regular hB ℱ hBa hind hNull R hc E
  have hOne := bottomInteriorTransition_mass_one_of_both_inaccessible F R hc hk hv hL hU
  obtain ⟨X,hCausal⟩ := exists_causalRandomInitialBottomLifetime F R hNull hOne ξ hξ
  exact ⟨E,F,X,X.ae_live_geometry hOne,
    fun T => X.exists_livePrefix hOne ⟨c,hc⟩ T,hCausal⟩

end MatrixBMDrift
