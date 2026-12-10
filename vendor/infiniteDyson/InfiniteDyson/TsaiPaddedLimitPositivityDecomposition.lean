module

public import InfiniteDyson.TsaiPaddedLimitPositivityTails

/-! Splitting the actual infinite compression into its finite internal
part and the two source tails in Tsai (5.15). -/

@[expose] public section
open Set Filter
open scoped BigOperators NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- The finite window and its two exterior half-lines enumerate every
particle exactly once, including both boundary particles in the window. -/
def tsaiWindowParticleEquiv (l u : ℤ) (hlu : l ≤ u) :
    (↥(Finset.Icc l u) ⊕ (ℕ ⊕ ℕ)) ≃ ℤ where
  toFun := fun s => match s with
    | .inl j => j
    | .inr (.inl n) => l - (n+1 : ℕ)
    | .inr (.inr n) => u + (n+1 : ℕ)
  invFun := fun k => if hk : k ∈ Finset.Icc l u then .inl ⟨k,hk⟩
    else if k < l then .inr (.inl (l-k-1).toNat) else .inr (.inr (k-u-1).toNat)
  left_inv := by
    intro s
    rcases s with j | (n | n)
    · simp
    · have hn : l - (n+1 : ℕ) ∉ Finset.Icc l u := by simp only [Finset.mem_Icc]; omega
      simp only [dite_eq_right hn, show l - (n+1 : ℕ) < l by omega, ite_true]
      congr 2
      omega
    · have hn : u + (n+1 : ℕ) ∉ Finset.Icc l u := by simp only [Finset.mem_Icc]; omega
      simp only [dite_eq_right hn, show ¬u + (n+1 : ℕ) < l by omega, ite_false]
      congr 2
      omega
  right_inv := by
    intro k
    dsimp only
    split_ifs with hk hkl
    · rfl
    · simp only
      omega
    · simp only
      simp only [Finset.mem_Icc] at hk
      omega

/-- The two missing particle labels have zero distance and therefore zero
summands; retaining them in this internal sum matches the infinite force. -/
def tsaiWindowInternalCompression (l u i : ℤ) (y : ℝ) (z : ℤ → ℝ) : ℝ :=
  (1 / 2) * ∑ k ∈ Finset.Icc l u, tsaiGapCompressionTerm i k y z

theorem tsaiGapCompression_eq_internal_add_exterior
    {l u i : ℤ} (hlu : l ≤ u) {y : ℝ} {z : ℤ → ℝ}
    (hs : Summable (fun k => tsaiGapCompressionTerm i k y z)) :
    tsaiGapCompression i y z = tsaiWindowInternalCompression l u i y z +
      tsaiWindowExteriorCompression l u i y z := by
  have he := (tsaiWindowParticleEquiv l u hlu).tsum_eq
    (fun k => tsaiGapCompressionTerm i k y z)
  have hs' := hs.comp_injective (tsaiWindowParticleEquiv l u hlu).injective
  have hA := hs'.comp_injective Sum.inl_injective
  have hB := hs'.comp_injective Sum.inr_injective
  have hBL := hB.comp_injective Sum.inl_injective
  have hBR := hB.comp_injective Sum.inr_injective
  have heA := hA.tsum_sum hB
  have heB := hBL.tsum_sum hBR
  simp only [Function.comp_def] at heA heB
  rw [heA, heB] at he
  change (∑' k : ↥(Finset.Icc l u), tsaiGapCompressionTerm i k y z) +
    ((∑' n : ℕ, tsaiGapCompressionTerm i (l-(n+1 : ℕ)) y z) +
    ∑' n : ℕ, tsaiGapCompressionTerm i (u+(n+1 : ℕ)) y z) = _ at he
  have hfin : (∑' k : ↥(Finset.Icc l u), tsaiGapCompressionTerm i k y z) =
      ∑ k ∈ Finset.Icc l u, tsaiGapCompressionTerm i k y z := by
    rw [tsum_fintype]
    simp only [← Finset.sum_attach (Finset.Icc l u) (fun k => tsaiGapCompressionTerm i k y z),
      Finset.attach_eq_univ]
  rw [hfin] at he
  unfold tsaiGapCompression tsaiWindowInternalCompression tsaiWindowExteriorCompression
  rw [← he]
  ring

end
end InfiniteDyson
