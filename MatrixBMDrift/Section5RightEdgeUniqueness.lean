module

public import MatrixBMDrift.Section5RightEdgeBesq
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeChainUniqueness

/-! Scope of the pinned standalone edge API. Its same-driver uniqueness
applies to our actual alternating BESQ coefficients, as checked below.
This does not assert that an Itô-sum array restriction is already an
`ActualEdgeChain`, or that same-driver uniqueness is cross-space uniqueness
in law. The §5.3 path comparison needs neither additional assertion. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace MatrixBMDrift

/-- Both parities of the literal edge drift are globally Lipschitz on
the positive carrier, including their original parameter schedule. -/
theorem section5RightEdge_besq_levelDrift_lipschitz {n : ℕ} {ν : ℝ}
    (hν : 0 ≤ ν) (rate : Row n) (hr : ∀ i, 0 ≤ rate i) (k : Level n) :
    ∃ L : ℝ≥0, LipschitzOnWith L
      (levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) rate k) (Ioi 0) := by
  have hk : k.val/2 + k.val%2 < n := by have := k.isLt; omega
  let θ := rate ⟨k.val/2+k.val%2,hk⟩
  have hθ : 0 ≤ θ := hr _
  let L : ℝ≥0 := ⟨2*θ,by positivity⟩
  refine ⟨L,?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  change |levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) rate k x -
    levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) rate k y| ≤
      (2*θ)*|x-y|
  have h := wideDrift_besselPhi_lipschitz hν hθ hx.le hy.le
  simp only [levelDrift, dite_eq_left hk]
  by_cases he : k.val%2 = 0
  · rw [ite_eq_left he,ite_eq_left he]
    exact h
  · rw [ite_eq_right he,ite_eq_right he]
    have hd (z : ℝ) : deriv (fun u : ℝ => 2*u) z = 2 := by
      simpa only [mul_one, id_eq] using ((hasDerivAt_id z).const_mul 2).deriv
    have heq (u v : ℝ) : (2-u)-(2-v) = -(u-v) := by ring
    rw [hd,hd,heq,abs_neg]
    exact h

private theorem section5RightEdge_besq_noise {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Real.sqrt (2*(2*x))-Real.sqrt (2*(2*y)))^2 ≤ 4*|x-y| := by
  have hx₂ := Real.sq_sqrt (show 0 ≤ 2*(2*x) by positivity)
  have hy₂ := Real.sq_sqrt (show 0 ≤ 2*(2*y) by positivity)
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
    have h := Real.sqrt_le_sqrt (show 2*(2*x) ≤ 2*(2*y) by linarith)
    nlinarith [mul_nonneg (Real.sqrt_nonneg (2*(2*x))) (sub_nonneg.mpr h)]
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    have h := Real.sqrt_le_sqrt (show 2*(2*y) ≤ 2*(2*x) by linarith)
    nlinarith [mul_nonneg (Real.sqrt_nonneg (2*(2*y))) (sub_nonneg.mpr h)]

/-- Reuse of pinned `ActualEdgeChainUniqueness` for the precise BESQ edge
drifts. The two inputs are already strong original-driver edge chains;
the conclusion includes both original regulators at all times. The map
`e` permits the finite level carrier to be reindexed without changing its
coefficient schedule. -/
theorem section5RightEdge_actualChain_path_push_unique
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration Time mΩ} {m n : ℕ} {B : Fin (m+1) → Time → Ω → ℝ}
    {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {ν : ℝ} (hν : 0 ≤ ν) (rate : Row n) (hr : ∀ i, 0 ≤ rate i)
    (e : Fin (m+1) → Level n) {ξ ζ : Ω → Row (m+1)}
    (S : ActualEdgeChain hB hBa hind (Ioi 0) (fun z => 2*z)
      (fun i => levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) rate (e i)) false ξ)
    (R : ActualEdgeChain hB hBa hind (Ioi 0) (fun z => 2*z)
      (fun i => levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) rate (e i)) false ζ)
    (hξ : ξ =ᵐ[P] ζ) :
    ∀ᵐ ω ∂P, ∀ t, S.path t ω = R.path t ω ∧
      S.lowerPush t ω = R.lowerPush t ω ∧ S.upperPush t ω = R.upperPush t ω := by
  choose L hL using fun i => section5RightEdge_besq_levelDrift_lipschitz hν rate hr (e i)
  exact S.path_push_unique_of_modulus R hξ
    InterlacingDiffusions.scalarLinearYWModulus 4
    (fun x hx y hy _ => section5RightEdge_besq_noise hx hy) L hL

end MatrixBMDrift
