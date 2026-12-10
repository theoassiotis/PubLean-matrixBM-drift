module

public import MatrixBMDrift.Section5RightEdgeLaw
public import MatrixBMDrift.BesqKilledDualFamily
public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonFiniteLaw

/-! Cross-space uniqueness for the precise standalone BESQ right-edge
coefficients of Section 5.3, including arbitrary interior initial contacts. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
namespace MatrixBMDrift

/-- Both parities of the literal BESQ level drift are regular inside the
positive carrier, with their specified parameter schedule. -/
theorem section5RightEdge_besq_levelDrift_regularOn {n : ℕ} {ν : ℝ}
    (hν : 0≤ν) (rate : Row n) (hr : ∀ i, 0≤rate i) (k : Level n) :
    ScalarDiffusionRegularOn (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) rate k) (Ioi 0) := by
  have hk : k.val/2+k.val%2<n := by have := k.isLt; omega
  by_cases he : k.val%2=0
  · have hf : levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) rate k=
        wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν (rate ⟨_,hk⟩)) := by
      funext z
      simp only [levelDrift,dite_eq_left hk,ite_eq_left he]
    rw [hf]
    exact wideBesq_regularOn hν (hr _)
  · have hf : levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) rate k=
        wideBesqDualDrift ν (rate ⟨_,hk⟩) := by
      funext z
      simp only [levelDrift,dite_eq_left hk,ite_eq_right he,wideBesqDualDrift]
    rw [hf]
    exact wideBesqDual_regularOn hν (hr _)

private theorem edge_besq_noise {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    (Real.sqrt (2*(2*x))-Real.sqrt (2*(2*y)))^2≤4*|x-y| := by
  have hx₂ := Real.sq_sqrt (show 0≤2*(2*x) by positivity)
  have hy₂ := Real.sq_sqrt (show 0≤2*(2*y) by positivity)
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
    have h := Real.sqrt_le_sqrt (show 2*(2*x)≤2*(2*y) by linarith)
    nlinarith [mul_nonneg (Real.sqrt_nonneg (2*(2*x))) (sub_nonneg.mpr h)]
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    have h := Real.sqrt_le_sqrt (show 2*(2*y)≤2*(2*x) by linarith)
    nlinarith [mul_nonneg (Real.sqrt_nonneg (2*(2*y))) (sub_nonneg.mpr h)]

variable {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
  [StandardBorelSpace Ξ] [Nonempty Ξ]
  {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {ℱ : Filtration Time mΩ} {𝒢 : Filtration Time mΞ} {m : ℕ}
  {B : Fin (m+1) → Time → Ω → ℝ} {C : Fin (m+1) → Time → Ξ → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s≤t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {hC : ∀ i, IsBrownianReal (C i) Q} {hCa : ∀ i, StronglyAdapted 𝒢 (C i)}
  {hind' : ∀ i s t, s≤t → Indep
    (MeasurableSpace.comap (fun ω => C i t ω-C i s ω) inferInstance) (𝒢 s) Q}
  {ξ : Ω → Row (m+1)} {ζ : Ξ → Row (m+1)}

/-- The standalone BESQ right-edge SDER has a unique cross-space law for
a fixed initial law. Its original continuous paths and both original pushes
are compared, with no supplied common readout or uniqueness premise. -/
theorem section5RightEdge_besq_actualChain_eq_in_law
    {n : ℕ} {ν : ℝ} (hν : 0≤ν) (rate : Row n) (hr : ∀ i, 0≤rate i)
    (e : Fin (m+1) → Level n)
    (S : ActualEdgeChain hB hBa hind (Ioi 0) (fun z => 2*z)
      (fun i => levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) rate (e i)) false ξ)
    (T : ActualEdgeChain hC hCa hind' (Ioi 0) (fun z => 2*z)
      (fun i => levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) rate (e i)) false ζ)
    (hBi : iIndepFun (fun i ω t => B i t ω) P)
    (hCi : iIndepFun (fun i ω t => C i t ω) Q)
    (hξ : Measurable ξ) (hζ : Measurable ζ) (hInit : P.map ξ=Q.map ζ)
    (hξB : IndepFun ξ (fun ω i t => B i t ω) P)
    (hζC : IndepFun ζ (fun ω i t => C i t ω) Q) :
    IdentDistrib (fun ω t => (S.path t ω,S.lowerPush t ω,S.upperPush t ω))
      (fun ω t => (T.path t ω,T.lowerPush t ω,T.upperPush t ω)) P Q := by
  choose L hL using fun i => section5RightEdge_besq_levelDrift_lipschitz hν rate hr (e i)
  exact section5RightEdge_actualChain_eq_in_law S T
    (fun i => section5RightEdge_besq_levelDrift_regularOn hν rate hr (e i)) L 4 hL
    InterlacingDiffusions.scalarLinearYWModulus
    (fun x hx y hy _ => edge_besq_noise hx hy) hBi hCi hξ hζ hInit hξB hζC

end MatrixBMDrift
