module

public import InfiniteDyson.TheoremBFromTsai
public import InfiniteDyson.TsaiVanishingPaddingDensityLimit
public import InfiniteDyson.TsaiRegularGapMoments
public import InfiniteDyson.TsaiOrderedGapUniqueness
public import InfiniteDyson.TsaiRegularGapAssemblyReconstruction

/-! Canonical regular Dyson solutions and the exact Theorem B assembly from
Tsai arXiv:1405.6692v3, Propositions 2.3–2.7. The construction inputs describe
the positive-floor solutions and the geometry of their dyadic infimum. -/

@[expose] public section
open Filter MeasureTheory
open scoped NNReal Topology

namespace InfiniteDyson

noncomputable section

universe u

/-- Greatest gap solutions for starts whose gaps have a positive floor,
Tsai Proposition 2.5. The lower bound is the actual deterministic floor. -/
def TsaiBoundedBelowGreatestGapInput : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (B : Particles Ω) (β δ : ℝ) (x : ℤ → ℝ),
    1 ≤ β → 0 < δ → BrownianFamily P F B → (∀ i, δ ≤ realGaps x i) →
    ∃ E : Particles Ω, GreatestLowerDensityGapSolution P F B E β x

/-- The pointwise limit for the actual countable family of padded solutions. -/
def tsaiDyadicGapLimit {Ω : Type*} (E : ℕ → Particles Ω) : Particles Ω :=
  fun i t ω => tsaiGapArrayLimit (fun n j v => E n j v ω) i t

/-- The uniform block bound for the monotone dyadic infimum in Tsai
Proposition 6.3. -/
def TsaiDyadicPaddingBlockDensityInput : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (B : Particles Ω) (β κ ρ p : ℝ) (x : ℤ → ℝ) (E : ℕ → Particles Ω),
    1 ≤ β → 0 < κ → κ < 1 → 0 < ρ → 1 < p → BrownianFamily P F B →
    RegularGaps κ ρ p (realGaps x) →
    (∀ n, GreatestLowerDensityGapSolution P F B (E n) β (paddedGapPositions x (dyadicGapPadding n))) →
    ∀ᵐ ω ∂P, UniformTsaiBlockLowerDensity κ (ρ / 2) (fun t i => tsaiDyadicGapLimit E i t ω)

/-- Compact-time positivity at each coordinate of the dyadic infimum, as
needed for the dominated passage in Tsai Proposition 5.6. -/
def TsaiDyadicPaddingLocalPositivityInput : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (B : Particles Ω) (β κ ρ p : ℝ) (x : ℤ → ℝ) (E : ℕ → Particles Ω),
    1 ≤ β → 0 < κ → κ < 1 → 0 < ρ → 1 < p → BrownianFamily P F B →
    RegularGaps κ ρ p (realGaps x) →
    (∀ n, GreatestLowerDensityGapSolution P F B (E n) β (paddedGapPositions x (dyadicGapPadding n))) →
    (∀ᵐ ω ∂P, UniformGapLowerDensity (ρ / 2) (fun t i => tsaiDyadicGapLimit E i t ω)) →
    ∀ᵐ ω ∂P, ∀ i T, ∃ ε : ℝ, 0 < ε ∧ ∀ t ≤ T, ε ≤ tsaiDyadicGapLimit E i t ω

/-- The regular greatest solution realized as a dyadic limit, with its
lower density explicitly available at the downstream value `ρ/2`. -/
def TsaiCanonicalRegularGapInput : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (B : Particles Ω) (β κ ρ p : ℝ) (x : ℤ → ℝ),
    1 ≤ β → 0 < κ → κ < 1 → 0 < ρ → 1 < p → BrownianFamily P F B →
    RegularGaps κ ρ p (realGaps x) →
    ∃ E : ℕ → Particles Ω,
      (∀ n, GreatestLowerDensityGapSolution P F B (E n) β (paddedGapPositions x (dyadicGapPadding n))) ∧
      GreatestLowerDensityGapSolution P F B (tsaiDyadicGapLimit E) β x ∧
      LowerDensityGapSolution P F B (tsaiDyadicGapLimit E) β (ρ / 2) x ∧
      (∀ᵐ ω ∂P, RegularGapPath κ ρ p (fun t => gapPrimitive (fun i => tsaiDyadicGapLimit E i t ω)))

/-- Greatest-solution monotonicity and dominated passage construct the
canonical gap process. Its regularity follows from the block-density
propagation theorem and the compact-time Bessel moment bound. -/
theorem tsaiCanonicalRegularGapInput_of_dyadic_padding
    (hPadded : TsaiBoundedBelowGreatestGapInput.{u})
    (hBlocks : TsaiDyadicPaddingBlockDensityInput.{u})
    (hPositive : TsaiDyadicPaddingLocalPositivityInput.{u}) : TsaiCanonicalRegularGapInput.{u} := by
  classical
  intro Ω m P hP F B β κ ρ p x hβ hκ hκ₁ hρ hp hB hx
  have hPad (n : ℕ) := hPadded P F B β (dyadicGapPadding n)
    (paddedGapPositions x (dyadicGapPadding n)) hβ (dyadicGapPadding_pos n) hB (fun i => by
      rw [realGaps_paddedGapPositions]
      exact le_max_right _ _)
  choose E hE using hPad
  have hBlock := hBlocks P F B β κ ρ p x E hβ hκ hκ₁ hρ hp hB hx hE
  have hLower : ∀ᵐ ω ∂P,
      UniformGapLowerDensity (ρ / 2) (fun t i => tsaiDyadicGapLimit E i t ω) := by
    choose δ _hδ hSol using fun n => (hE n).1
    filter_upwards [hBlock, ae_all_iff.mpr (fun n => (hSol n).2)] with ω hBlockω hSolω
    apply hBlockω.uniformGapLowerDensity hκ hκ₁ (by positivity)
    intro t i
    exact le_ciInf fun n => ((hSolω n).2.1 i t).le
  have hLoc := hPositive P F B β κ ρ p x E hβ hκ hκ₁ hρ hp hB hx hE hLower
  have hGreatest : GreatestLowerDensityGapSolution P F B (tsaiDyadicGapLimit E) β x :=
    greatestLowerDensityGapSolution_of_dyadicPadding hB (half_pos hρ) (fun i => (hx.1 i).le) hE hLower hLoc
  obtain ⟨_δ, _hδ, hSol⟩ := hGreatest.1
  have hSol' : LowerDensityGapSolution P F B (tsaiDyadicGapLimit E) β (ρ / 2) x := by
    refine ⟨hSol.1, ?_⟩
    filter_upwards [hSol.2, hLower] with ω hw hd
    exact ⟨hw.1, hw.2.1, hw.2.2.1, hd, hw.2.2.2.2⟩
  have hDensity := tsaiGapDensityPropagationInput P F B (tsaiDyadicGapLimit E) β κ ρ p x
    hβ hκ hκ₁ hρ hp hB hx hSol' hBlock
  exact ⟨E, hE, hGreatest, hSol', hSol'.ae_regularGapPath_of_density_bound hB hβ (by linarith) hx hDensity⟩

private theorem regularGaps_of_initial_regularGapPath
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B Q : Particles Ω} {β κ ρ p δ : ℝ} {x : ℤ → ℝ}
    (hQ : LowerDensityGapSolution P F B Q β δ x)
    (hReg : ∀ᵐ ω ∂P, RegularGapPath κ ρ p (fun t => gapPrimitive (fun i => Q i t ω))) :
    RegularGaps κ ρ p (realGaps x) := by
  obtain ⟨ω, hω, hr⟩ := (hQ.2.and hReg).exists
  have hInit : (fun i => Q i 0 ω) = realGaps x := funext hω.2.2.1
  simpa only [realGaps_gapPrimitive, hInit] using hr.regularGaps_at 0

private theorem regularDysonSolution_ae_regular_primitive
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m} {B X : Particles Ω}
    {β κ ρ p γ : ℝ} {x : ℤ → ℝ} (hX : RegularDysonSolution P F B β κ ρ p γ x X) :
    ∀ᵐ ω ∂P, RegularGapPath κ ρ p (fun t => gapPrimitive (realGaps (fun j => X j t ω))) :=
  hX.2.mono fun _ hw => by simpa only [RegularGapPath, realGaps_gapPrimitive] using hw.2.1

private theorem ae_eq_greatest_of_regular
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B Q G : Particles Ω} {β κ ρ p : ℝ} {x : ℤ → ℝ}
    (hβ : 1 ≤ β) (hκ : 0 < κ) (hκ₁ : κ < 1) (hρ : 0 < ρ) (hp : 1 < p)
    (hB : BrownianFamily P F B)
    (hQ : LowerDensityGapSolution P F B Q β (ρ/2) x)
    (hG : LowerDensityGapSolution P F B G β (ρ/2) x)
    (hGreatest : GreatestLowerDensityGapSolution P F B G β x)
    (hQr : ∀ᵐ ω ∂P, RegularGapPath κ ρ p (fun t => gapPrimitive (fun i => Q i t ω)))
    (hGr : ∀ᵐ ω ∂P, RegularGapPath κ ρ p (fun t => gapPrimitive (fun i => G i t ω))) :
    ∀ᵐ ω ∂P, ∀ i t, Q i t ω = G i t ω :=
  hQ.ae_eq_of_tsaiOrdered hG hB hβ hκ hκ₁.le hρ hp hQr hGr
    (hGreatest.2 _ (half_pos hρ) _ _ (fun _ => le_rfl) hQ)

/-- Recover the exact adapted particle equation from the canonical gaps. -/
theorem tsaiRegularDysonExistenceInput_of_canonical_gaps
    (h : TsaiCanonicalRegularGapInput.{u}) : TsaiRegularDysonExistenceInput.{u} := by
  intro Ω m P hP F B β κ ρ p x hβ hκ hκ₁ hρ hp hB hx
  obtain ⟨E, _, _, hQ, hReg⟩ := h P F B β κ ρ p x hβ hκ hκ₁ hρ hp hB hx
  exact ⟨tsaiRegularGapParticleLift x B (tsaiDyadicGapLimit E) β,
    hQ.regularDysonSolution_of_regularGapPath hB hκ hκ₁ hρ hReg⟩

/-- Both supplied regular gap solutions equal the greatest regular path. -/
theorem tsaiRegularGapUniquenessInput_of_canonical_gaps
    (h : TsaiCanonicalRegularGapInput.{u}) : TsaiRegularGapUniquenessInput.{u} := by
  intro Ω m P hP F B Q R β κ ρ p x hβ hκ hκ₁ hρ hp hB hQ hR hQr hRr
  have hx := regularGaps_of_initial_regularGapPath hQ hQr
  obtain ⟨E, _, hGreatest, hG, hGr⟩ := h P F B β κ ρ p x hβ hκ hκ₁ hρ hp hB hx
  filter_upwards [ae_eq_greatest_of_regular hβ hκ hκ₁ hρ hp hB hQ hG hGreatest hQr hGr,
    ae_eq_greatest_of_regular hβ hκ hκ₁ hρ hp hB hR hG hGreatest hRr hGr] with ω hQω hRω
  exact fun i t => (hQω i t).trans (hRω i t).symm

/-- The greatest path for the larger start dominates the smaller solution,
including when the two mean gaps and common drift shifts differ. -/
theorem tsaiRegularGapComparisonInput_of_canonical_gaps
    (h : TsaiCanonicalRegularGapInput.{u}) : TsaiRegularGapComparisonInput.{u} := by
  intro Ω m P hP F B β κ p ρ₁ ρ₂ γ₁ γ₂ x₁ x₂ X₁ X₂ hβ hκ hκ₁ hp hρ₁ hρ₂ hB hX₁ hX₂ hOrder
  let Q₁ : Particles Ω := fun i t ω => realGaps (fun j => X₁ j t ω) i
  let Q₂ : Particles Ω := fun i t ω => realGaps (fun j => X₂ j t ω) i
  have hQ₁ : LowerDensityGapSolution P F B Q₁ β (ρ₁/2) x₁ :=
    hX₁.lowerDensityGapSolution hB hκ hκ₁ hρ₁ (by linarith)
  have hQ₂ : LowerDensityGapSolution P F B Q₂ β (ρ₂/2) x₂ :=
    hX₂.lowerDensityGapSolution hB hκ hκ₁ hρ₂ (by linarith)
  have hQr₂ : ∀ᵐ ω ∂P, RegularGapPath κ ρ₂ p (fun t => gapPrimitive (fun i => Q₂ i t ω)) :=
    regularDysonSolution_ae_regular_primitive hX₂
  have hx₂ := regularGaps_of_initial_regularGapPath hQ₂ hQr₂
  obtain ⟨E, _, hGreatest, hG, hGr⟩ := h P F B β κ ρ₂ p x₂ hβ hκ hκ₁ hρ₂ hp hB hx₂
  have hlo := hGreatest.2 (ρ₁/2) (half_pos hρ₁) x₁ Q₁ hOrder hQ₁
  have he := ae_eq_greatest_of_regular hβ hκ hκ₁ hρ₂ hp hB hQ₂ hG hGreatest hQr₂ hGr
  filter_upwards [hlo, he] with ω hloω heω
  exact fun i t => (hloω i t).trans_eq (heω i t).symm

/-- The actual dyadic family converges to any supplied regular solution on
the original Brownian space, hence in particular at rational times. -/
theorem tsaiRegularGreatestPaddingInput_of_canonical_gaps
    (h : TsaiCanonicalRegularGapInput.{u}) : TsaiRegularGreatestPaddingInput.{u} := by
  intro Ω m P hP F B X β κ ρ p x hβ hκ hκ₁ hρ hp hB hx hX
  obtain ⟨E, hE, hGreatest, hG, hGr⟩ := h P F B β κ ρ p x hβ hκ hκ₁ hρ hp hB hx
  have hQ := hX.lowerDensityGapSolution hB hκ hκ₁ hρ (by linarith : ρ / 2 ≤ ρ)
  have hEq := ae_eq_greatest_of_regular hβ hκ hκ₁ hρ hp hB hQ hG hGreatest
    (regularDysonSolution_ae_regular_primitive hX) hGr
  have hAnti (i : ℤ) : Antitone (fun n => realGaps (paddedGapPositions x (dyadicGapPadding n)) i) := by
    intro n m hnm
    simp only [realGaps_paddedGapPositions]
    exact max_le_max_left _ (dyadicGapPadding_antitone hnm)
  have hLim := ae_tendsto_of_decreasing_greatestLowerDensityGapSolutions hAnti hE
  refine ⟨E, hE, fun i q => ?_⟩
  filter_upwards [hLim, hEq] with ω hLimω hEqω
  have he := hLimω i (q : ℝ).toNNReal
  change Tendsto _ atTop (𝓝 (tsaiDyadicGapLimit E i (q : ℝ).toNNReal ω)) at he
  rwa [← hEqω i (q : ℝ).toNNReal] at he

 
theorem theoremB_of_tsai_canonical_gaps
    (h : TsaiCanonicalRegularGapInput.{u}) : TheoremB.{u} :=
  theoremB_of_tsai_regular_gap_theory (tsaiRegularDysonExistenceInput_of_canonical_gaps h)
    (tsaiRegularGapComparisonInput_of_canonical_gaps h) (tsaiRegularGapUniquenessInput_of_canonical_gaps h)
    (tsaiRegularGreatestPaddingInput_of_canonical_gaps h)



theorem theoremB_of_tsai_dyadic_padding
    (hPadded : TsaiBoundedBelowGreatestGapInput.{u})
    (hBlocks : TsaiDyadicPaddingBlockDensityInput.{u})
    (hPositive : TsaiDyadicPaddingLocalPositivityInput.{u}) : TheoremB.{u} :=
  theoremB_of_tsai_canonical_gaps (tsaiCanonicalRegularGapInput_of_dyadic_padding hPadded hBlocks hPositive)

end
end InfiniteDyson
