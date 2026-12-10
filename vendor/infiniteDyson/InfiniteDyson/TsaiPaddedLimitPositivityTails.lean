module

public import InfiniteDyson.TsaiPaddedLimitPositivity
public import Mathlib.Analysis.PSeries

/-! Exact two-tail inverse-square bound in Tsai Proposition 5.6, after
(5.15). Particle labels outside `[l,u]` are enumerated by `l-(n+1)` and
`u+(n+1)`. Thus the source constant is independent of the window size. -/

@[expose] public section
open Set Filter
open scoped BigOperators NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- The source exterior-force constant, with both half-lines and the
compression factor `1/2` already cancelled. -/
def tsaiWindowForceBound (c : ℝ) : ℝ := ∑' n : ℕ, (c * (n + 1 : ℕ))⁻¹ ^ 2

theorem summable_tsaiWindowForceBound (c : ℝ) :
    Summable (fun n : ℕ => (c * (n + 1 : ℕ))⁻¹ ^ 2) := by
  have h := ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).comp_injective
    Nat.succ_injective).mul_left (c⁻¹ ^ 2)
  convert h using 1
  ext n
  simp [mul_pow, one_div, inv_pow, mul_comm]

theorem tsaiWindowForceBound_nonneg (c : ℝ) : 0 ≤ tsaiWindowForceBound c :=
  tsum_nonneg (fun _ => sq_nonneg _)

/-- Nonnegative gaps make interval mass monotone under interval inclusion. -/
theorem intervalGapMass_mono_endpoints {z : ℤ → ℝ} (hz : ∀ j, 0 ≤ z j)
    {a b c d : ℤ} (hca : c ≤ a) (hbd : b ≤ d) :
    intervalGapMass z a b ≤ intervalGapMass z c d := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hca hbd)
    (fun j _ _ => hz j)

/-- Directed lower density at the two boundary particles controls the
actual distance from every interior distinguished gap to each exterior particle. -/
theorem tsaiWindow_exterior_distances
    {l u i : ℤ} {c : ℝ} {z : ℤ → ℝ} (hz : ∀ j, 0 ≤ z j)
    (hi : i ∈ Finset.Ico l u)
    (hleft : ∀ k ≤ l, c * ((l-k : ℤ) : ℝ) ≤ intervalGapMass z k l)
    (hright : ∀ k ≥ u, c * ((k-u : ℤ) : ℝ) ≤ intervalGapMass z u k) (n : ℕ) :
    c * (n + 1 : ℕ) ≤ tsaiGapCompressionDistance i (l - (n + 1 : ℕ)) z ∧
    c * (n + 1 : ℕ) ≤ tsaiGapCompressionDistance i (u + (n + 1 : ℕ)) z := by
  obtain ⟨hli, hiu⟩ := Finset.mem_Ico.mp hi
  constructor
  · have hk : l - (n + 1 : ℕ) ≤ i := by omega
    rw [tsaiGapCompressionDistance, ite_eq_left hk]
    have h := hleft (l - (n + 1 : ℕ)) (by omega)
    have he : l - (l - (n + 1 : ℕ)) = (n + 1 : ℕ) := by omega
    rw [he] at h
    exact h.trans (intervalGapMass_mono_endpoints hz le_rfl hli)
  · have hk : ¬u + (n + 1 : ℕ) ≤ i := by omega
    rw [tsaiGapCompressionDistance, ite_eq_right hk]
    have h := hright (u + (n + 1 : ℕ)) (by omega)
    have he : u + (n + 1 : ℕ) - u = (n + 1 : ℕ) := by omega
    rw [he] at h
    exact h.trans (intervalGapMass_mono_endpoints hz (by omega) le_rfl)

/-- One actual exterior summand is bounded by the source inverse-square
sequence. This estimate uses no positive lower bound on the interior gaps. -/
theorem tsaiGapCompressionTerm_le_of_distance {i k : ℤ} {c y : ℝ}
    {z : ℤ → ℝ} (hz : ∀ j, 0 ≤ z j) (hy : 0 ≤ y) (hc : 0 < c)
    (hd : c ≤ tsaiGapCompressionDistance i k z) :
    tsaiGapCompressionTerm i k y z ≤ y * c⁻¹ ^ 2 := by
  have hb := tsaiGapCompressionTerm_le_mul_kernel i k hz hy
  rw [Real.norm_eq_abs, abs_of_nonneg (tsaiGapCompressionTerm_nonneg hz hy i k)] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ hy)
  change (tsaiGapCompressionDistance i k z ^ 2)⁻¹ ≤ _
  simpa only [inv_pow] using
    (inv_anti₀ (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le hd 2))

/-- Exterior compression written in the source's two outward enumerations. -/
def tsaiWindowExteriorCompression (l u i : ℤ) (y : ℝ) (z : ℤ → ℝ) : ℝ :=
  (1 / 2) * ((∑' n : ℕ, tsaiGapCompressionTerm i (l - (n+1 : ℕ)) y z) +
    ∑' n : ℕ, tsaiGapCompressionTerm i (u + (n+1 : ℕ)) y z)

/-- The exact source bound `0 ≤ ψ_out(y,z) ≤ y ∑_{n≥1}(cn)⁻²`.
Both tail series are summable even if finitely many interior gaps vanish. -/
theorem tsaiWindowExteriorCompression_bound
    {l u i : ℤ} {c y : ℝ} {z : ℤ → ℝ} (hz : ∀ j, 0 ≤ z j)
    (hy : 0 ≤ y) (hc : 0 < c) (hi : i ∈ Finset.Ico l u)
    (hleft : ∀ k ≤ l, c * ((l-k : ℤ) : ℝ) ≤ intervalGapMass z k l)
    (hright : ∀ k ≥ u, c * ((k-u : ℤ) : ℝ) ≤ intervalGapMass z u k) :
    Summable (fun n : ℕ => tsaiGapCompressionTerm i (l-(n+1 : ℕ)) y z) ∧
    Summable (fun n : ℕ => tsaiGapCompressionTerm i (u+(n+1 : ℕ)) y z) ∧
    0 ≤ tsaiWindowExteriorCompression l u i y z ∧
    tsaiWindowExteriorCompression l u i y z ≤ y * tsaiWindowForceBound c := by
  have hDom (n : ℕ) := tsaiWindow_exterior_distances hz hi hleft hright n
  have hp (n : ℕ) : 0 < c * (n+1 : ℕ) := mul_pos hc (by positivity)
  have hL (n : ℕ) := tsaiGapCompressionTerm_le_of_distance hz hy (hp n) (hDom n).1
  have hR (n : ℕ) := tsaiGapCompressionTerm_le_of_distance hz hy (hp n) (hDom n).2
  have hs := (summable_tsaiWindowForceBound c).mul_left y
  have hsL := hs.of_nonneg_of_le
    (fun n => tsaiGapCompressionTerm_nonneg hz hy i _) hL
  have hsR := hs.of_nonneg_of_le
    (fun n => tsaiGapCompressionTerm_nonneg hz hy i _) hR
  have hsumL := hsL.tsum_le_tsum hL hs
  have hsumR := hsR.tsum_le_tsum hR hs
  rw [tsum_mul_left] at hsumL hsumR
  refine ⟨hsL, hsR, ?_, ?_⟩
  · exact mul_nonneg (by norm_num) (add_nonneg
      (tsum_nonneg fun n => tsaiGapCompressionTerm_nonneg hz hy i _)
      (tsum_nonneg fun n => tsaiGapCompressionTerm_nonneg hz hy i _))
  · unfold tsaiWindowExteriorCompression tsaiWindowForceBound
    linarith

end
end InfiniteDyson
