module

public import InfiniteDyson.TsaiDensityPropagationDrift
public import InfiniteDyson.TsaiGapReflection

/-! Reflection preserves Tsai's lower-density gap equation and fixed-scale
hypothesis (arXiv:1405.6692v3, (2.5), (6.26)). This identifies the negative
terminal label with the positive half of Lemma 6.4. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- The signed primitive is equivariant under half-integer gap reflection. -/
theorem gapPrimitive_gapReflection (l : ℤ → ℝ) :
    gapPrimitive (gapReflection l) = rowReflection (gapPrimitive l) := by
  have h : gapReflection l = realGaps (rowReflection (gapPrimitive l)) := by
    funext i
    simp [gapReflection]
  rw [h]
  funext i
  rw [gapPrimitive_realGaps]
  simp

/-- Compression terms reflect both the chosen gap and the exterior label. -/
theorem gapCompressionTerm_rowReflection (x : ℤ → ℝ) (i k : ℤ) :
    gapCompressionTerm (rowReflection x) i k = gapCompressionTerm x (-i-1) (-k) := by
  unfold gapCompressionTerm
  rw [realGaps_rowReflection]
  simp only [rowReflection_apply, show -(i+1) = -i-1 by omega, show -i-1+1 = -i by omega,
    neg_sub_neg, abs_sub_comm (x (-k)), mul_comm]

/-- The absolute gap drift is equivariant under reflection. -/
theorem absoluteAdjacentGapDrift_rowReflection (x : ℤ → ℝ) (i : ℤ) :
    absoluteAdjacentGapDrift (rowReflection x) i = absoluteAdjacentGapDrift x (-i-1) := by
  unfold absoluteAdjacentGapDrift
  simp_rw [realGaps_rowReflection, gapCompressionTerm_rowReflection]
  congr 1
  exact (Equiv.neg ℤ).tsum_eq (gapCompressionTerm x (-i-1))

/-- Reflecting the block label preserves the lower mass condition. -/
theorem UniformTsaiBlockLowerDensity.reflection {κ ρ : ℝ} {l : Time → ℤ → ℝ}
    (h : UniformTsaiBlockLowerDensity κ ρ l) (hκ : 0 < κ) (hκ1 : κ < 1) :
    UniformTsaiBlockLowerDensity κ ρ (fun t => gapReflection (l t)) := by
  have hθ : 1 < 1/κ := (lt_div_iff₀ hκ).mpr (by linarith)
  intro T
  obtain ⟨K, hK, hb⟩ := h T
  refine ⟨K, hK, ?_⟩
  intro k hk b t ht
  change ρ*(tsaiGapBlock (1/κ) k b).card ≤
    ∑ i ∈ tsaiGapBlock (1/κ) k b, l t (-i-1)
  rw [sum_tsaiGapBlock_reflection hθ, tsaiGapBlock_card_reflection hθ k b]
  exact hb k hk (-b-1) t ht

/-- Reflection transfers a lower-density gap solution on the same
filtered probability space, with the reflected Brownian family. -/
theorem LowerDensityGapSolution.reflection
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B Y : Particles Ω} {β ρ : ℝ} {x : ℤ → ℝ}
    (hY : LowerDensityGapSolution P F B Y β ρ x) :
    LowerDensityGapSolution P F (particleReflection B) (gapFieldReflection Y) β ρ
      (rowReflection x) := by
  refine ⟨fun i => hY.1 (-i-1), ?_⟩
  filter_upwards [hY.2] with ω hy
  refine ⟨fun i => hy.1 (-i-1), fun i t => hy.2.1 (-i-1) t, ?_, ?_, ?_⟩
  · intro i
    rw [realGaps_rowReflection]
    exact hy.2.2.1 (-i-1)
  · intro T ε hε
    obtain ⟨M, hM⟩ := hy.2.2.2.1 T ε hε
    refine ⟨M, ?_⟩
    intro i hi hi0 t ht
    change ρ-ε ≤ gapAverage (gapReflection (fun j => Y j t ω)) 1 i
    rw [gapAverage_gapReflection]
    exact hM (-i) (by simpa using hi) (by omega) t ht
  · intro i
    have hp (t : Time) : gapPrimitive (fun j => gapFieldReflection Y j t ω) =
        rowReflection (gapPrimitive (fun j => Y j t ω)) := by
      change gapPrimitive (gapReflection (fun j => Y j t ω)) = _
      exact gapPrimitive_gapReflection _
    have hi := hy.2.2.2.2 (-i-1)
    refine ⟨fun t => ?_, fun a b => ?_, fun t => ?_⟩
    · simp_rw [hp, gapCompressionTerm_rowReflection]
      exact (Equiv.neg ℤ).summable_iff.mpr (hi.1 t)
    · simpa only [hp, absoluteAdjacentGapDrift_rowReflection] using hi.2.1 a b
    · simp_rw [hp, absoluteAdjacentGapDrift_rowReflection]
      simpa only [gapFieldReflection,
        realGaps_rowReflection, particleReflection_apply, show -(i+1) = -i-1 by omega,
        show -i-1+1 = -i by omega, neg_sub_neg] using (hi.2.2 t)

end
end InfiniteDyson
