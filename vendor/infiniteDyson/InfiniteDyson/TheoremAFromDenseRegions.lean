module

public import InfiniteDyson.TheoremASpacedRestart
public import InfiniteDyson.RestartSymmetricDensityDenseFinal

/-! The literal Theorem A from the two outstanding density estimates of
Assiotis–Li v1, §5. The finite-edge estimate is stated as the native
Dyson consequence of the deformed-GUE expected interval-count bound. -/

@[expose] public section

open Filter Set MeasureTheory
open scoped ENNReal

namespace InfiniteDyson

/-- The exact finite expected-count input of Lemma 5.13 in Dyson time
normalization, restricted to the simple initial rows used in §5. -/
def DenseWegnerIntervalInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (ξ : Configuration) (P : ConfigurationLaw),
    ξ.Simple → FiniteDysonLaw ξ P → ∀ t : ℝ, 0 < t → ∀ l r : ℝ, l < r →
      (∫⁻ z, (z t).mass (Ioc l r) ∂P) ≤
        ENNReal.ofReal (C * Real.sqrt ((ξ.mass univ).toReal / t) * (r - l))

/-- The finite interior estimate of Theorem 5.1, including the optional
origin root of §5.8 and all admissible natural encodings. -/
def DenseInteriorContourInput : Prop :=
  ∀ (ξ : Configuration) (a : ℕ → ℝ) (origin : Bool) (q C c₀ C₀ U₀ : ℝ),
    PositiveRootSequence a → ξ.mass = symmetricRootMeasure origin a →
    1 < q → q < 2 → 0 < C → 0 < c₀ → 0 < C₀ → 0 < U₀ →
    (∀ u s : ℝ, 0 ≤ u → 0 < s → (ξ.mass (Icc (u - s) (u + s))).toReal ≤
      C * (1 + s * (1 + u) ^ (q - 1) + s ^ q)) →
    (∀ u s : ℝ, U₀ ≤ u → C₀ * u ^ (1 - q) ≤ s → s ≤ u / 4 →
      c₀ * s * u ^ (q - 1) ≤ (ξ.mass (Icc (u - s) (u + s) ∩ Ioi 0)).toReal) →
    ∀ t : ℝ, 0 < t → ∃ D R : ℝ, 0 < D ∧ 1 ≤ R ∧
      ∀ (N : ℕ) (ζ : Configuration) (b : ℝ) (w : ExtendedInitial b),
        1 ≤ N → ζ.mass = denseRootsWithOrigin a origin N → NaturalData ζ w →
        ∀ x : ℝ, R ≤ |x| → 16 * |x| ≤ a N →
          (extendedKernel w t x t x).re ≤ D * (1 + |x| ^ (q - 1))

theorem TheoremAConstruction.restartProperty_of_symmetricLocalCounts
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi)
    (hWegner : DenseWegnerIntervalInput) (hInterior : DenseInteriorContourInput)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b}
    (hv : NaturalData ξ v) (hξ : SymmetricLocalCounts ξ) :
    RestartProperty Xi.withInitial (Xi.withInitial b v) ξ := by
  obtain ⟨origin, a, q, C, c₀, C₀, U₀, ha, hMass, hq, hq₂, hC, hc₀, hC₀, hU₀,
    hUpper, hLower⟩ := hξ
  have hs := Configuration.simple_of_symmetric_positive_roots ha hMass
  let F := restartClosedFamily hv
  apply hXi.restartProperty_of_dense_region_estimates hv ha origin hMass hq.le hq₂ hC hUpper
  intro t ht
  obtain ⟨G, hG, hWegner⟩ := hWegner
  obtain ⟨D, R, hD, hR, hInterior⟩ :=
    hInterior ξ a origin q C c₀ C₀ U₀ ha hMass hq hq₂ hC hc₀ hC₀ hU₀ hUpper hLower t ht
  refine ⟨G / Real.sqrt t, D, R, div_pos hG (Real.sqrt_pos.2 ht), hD, hR, ?_, ?_⟩
  · intro n l r hlr
    have h := hWegner (F.initial n) (F.law n) (F.simple hs n) (F.finite n) t ht l r hlr
    rw [F.mass_univ_eq_denseSize ha origin hMass n, ENNReal.toReal_natCast,
      Real.sqrt_div (by positivity)] at h
    convert h using 2
    ring
  · intro n x hx hEdge
    let N := F.denseRank ha origin n
    have hN : 1 ≤ N := by
      by_contra! hN
      have he : F.denseRank ha origin n = 0 := Nat.lt_one_iff.mp hN
      have hZero : F.denseEdge ha origin n = 0 := by simp [RestartClosedFamily.denseEdge, he]
      rw [hZero] at hEdge
      linarith only [hEdge, hx, hR]
    have hEdgeEq : F.denseEdge ha origin n = a N := by
      simp [RestartClosedFamily.denseEdge, N, show F.denseRank ha origin n ≠ 0 from by omega]
    rw [hEdgeEq] at hEdge
    exact hInterior N (F.initial n) b (F.parameter n) hN (F.mass_eq_denseRootsWithOrigin ha origin hMass n)
      (F.natural n) x hx hEdge



theorem theoremA_of_dense_region_inputs
    (hWegner : DenseWegnerIntervalInput) (hInterior : DenseInteriorContourInput) : TheoremA := by
  obtain ⟨Xi, hXi, _, _⟩ := exists_theoremAConstruction_affine_and_paths
  have hWithInitial := hXi.withInitial
  refine ⟨Xi.withInitial, hWithInitial, theoremAAffine_of_construction _ hWithInitial,
    hWithInitial.theoremAPaths, ?_, hWithInitial.theoremARelaxation⟩
  intro ξ b v hv hξ
  rcases hξ with hs | hd
  · exact hXi.restartProperty_of_symmetric_spaced hv hs
  · exact hXi.restartProperty_of_symmetricLocalCounts hWegner hInterior hv hd

end InfiniteDyson
