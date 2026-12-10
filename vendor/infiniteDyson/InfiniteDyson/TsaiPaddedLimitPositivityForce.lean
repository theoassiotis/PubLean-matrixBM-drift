module

public import InfiniteDyson.TsaiPaddedLimitPositivityDecomposition

/-! Actual finite-window drift lower bound for both the lagged and
unlagged gap equations in Tsai Proposition 5.6, (5.15). -/

@[expose] public section
open Set Filter
open scoped BigOperators NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- The finite internal compression is exactly half of the subtracted
compression in the native finite Dyson gap drift. -/
theorem finiteGapDrift_eq_twice_tsaiWindowDrift
    {l u i : ℤ} {x : ℤ → ℝ} (hx : StrictMono x) (hi : i ∈ Finset.Ico l u) :
    finiteGapDrift (Finset.Icc l u) x i =
      2 * ((realGaps x i)⁻¹ -
        tsaiWindowInternalCompression l u i (realGaps x i) (realGaps x)) := by
  classical
  have hi0 : i ∈ Finset.Icc l u := by simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_Icc]; omega
  have hi1 : i+1 ∈ Finset.Icc l u := by simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_Icc]; omega
  let f := fun k => gapCompressionTerm x i k
  have hf0 : f i = 0 := by simp [f, gapCompressionTerm]
  have hf1 : f (i+1) = 0 := by simp [f, gapCompressionTerm]
  have hi1e : i+1 ∈ (Finset.Icc l u).erase i := Finset.mem_erase.mpr ⟨by omega, hi1⟩
  have he : (∑ k ∈ Finset.Icc l u, f k) =
      ∑ k ∈ ((Finset.Icc l u).erase i).erase (i+1), f k := by
    rw [← Finset.sum_erase_add (Finset.Icc l u) f hi0,
      ← Finset.sum_erase_add ((Finset.Icc l u).erase i) f hi1e, hf0, hf1]
    simp
  rw [finiteGapDrift_eq_two_div_sub_sum _ _ _ (hx.strictMonoOn _) hi0 hi1]
  unfold tsaiWindowInternalCompression
  simp only [tsaiGapCompressionTerm_realGaps hx]
  rw [he]
  dsimp only [f, gapCompressionTerm]
  rw [div_eq_mul_inv]
  ring

/-- Source (5.15), unlagged case. Only the exterior gaps require a uniform
lower bound; the distinguished gap and all internal gaps can be arbitrarily small. -/
theorem tsaiGapDrift_ge_damped_finite
    {l u i : ℤ} {c : ℝ} {z : ℤ → ℝ} (hz : ∀ j, 0 < z j)
    (hc : 0 < c) (hi : i ∈ Finset.Ico l u)
    (hleft : ∀ k ≤ l, c * ((l-k : ℤ) : ℝ) ≤ intervalGapMass z k l)
    (hright : ∀ k ≥ u, c * ((k-u : ℤ) : ℝ) ≤ intervalGapMass z u k)
    (hs : Summable (fun k => tsaiGapCompressionTerm i k (z i) z)) :
    finiteGapDrift (Finset.Icc l u) (gapPrimitive z) i -
        (2 * tsaiWindowForceBound c) * z i ≤
      2 * ((z i)⁻¹ - tsaiGapCompression i (z i) z) := by
  have hx : StrictMono (gapPrimitive z) := strictMono_int_of_lt_succ (fun j => by
    have h := congrFun (realGaps_gapPrimitive z) j
    have hp := hz j
    dsimp only [realGaps] at h
    linarith)
  have hfin := finiteGapDrift_eq_twice_tsaiWindowDrift hx hi
  simp only [realGaps_gapPrimitive] at hfin
  have htail := (tsaiWindowExteriorCompression_bound (fun j => (hz j).le)
    (hz i).le hc hi hleft hright).2.2.2
  have hlu : l ≤ u := by have := Finset.mem_Ico.mp hi; omega
  rw [hfin, tsaiGapCompression_eq_internal_add_exterior hlu hs]
  linarith

/-- The same lower bound for a lagged environment that is coordinatewise
larger than the current row. This includes the antitone iteration (2.9b). -/
theorem tsaiGapDrift_ge_damped_finite_of_lagged_environment
    {l u i : ℤ} {c : ℝ} {z w : ℤ → ℝ} (hz : ∀ j, 0 < z j)
    (hzw : ∀ j, z j ≤ w j) (hc : 0 < c) (hi : i ∈ Finset.Ico l u)
    (hleft : ∀ k ≤ l, c * ((l-k : ℤ) : ℝ) ≤ intervalGapMass z k l)
    (hright : ∀ k ≥ u, c * ((k-u : ℤ) : ℝ) ≤ intervalGapMass z u k)
    (hKz : Summable (fun k => tsaiGapCompressionKernel i k z))
    (hKw : Summable (fun k => tsaiGapCompressionKernel i k w)) :
    finiteGapDrift (Finset.Icc l u) (gapPrimitive z) i -
        (2 * tsaiWindowForceBound c) * z i ≤
      2 * ((z i)⁻¹ - tsaiGapCompression i (z i) w) := by
  have h := tsaiGapDrift_ge_damped_finite hz hc hi hleft hright
    (summable_tsaiGapCompressionTerm (fun j => (hz j).le) (hz i).le hKz)
  have hanti := tsaiGapCompression_antitone_environment hz hzw (hz i).le hKz hKw
  linarith

end
end InfiniteDyson
