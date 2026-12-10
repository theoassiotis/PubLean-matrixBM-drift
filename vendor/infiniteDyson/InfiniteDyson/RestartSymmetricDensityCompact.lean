module

public import InfiniteDyson.RestartSymmetricDensityMeans
public import Mathlib.Topology.Algebra.IsUniformGroup.Order

/-! The compact-region estimate (5.44) for the actual closed truncations. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal BigOperators
namespace InfiniteDyson
noncomputable section

/-- Local uniform kernel convergence and continuity give a bound on every
compact set, uniform over all actual finite laws and the limiting law. -/
theorem RestartClosedFamily.exists_compact_density_bound
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (F : RestartClosedFamily ξ v) {t : ℝ} (ht : 0 < t)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ j x, x ∈ K → restartLawDensity F.kernels t j x ≤ C := by
  have hc (j : Option ℕ) : Continuous (restartLawDensity F.kernels t j) := by
    cases j with
    | none => exact v.continuous_diagonal_re hv.1.1 (hv.times_eq_positive ▸ ht)
    | some n =>
      exact (F.parameter n).continuous_diagonal_re hv.1.1
        ((F.natural n).times_eq_positive ▸ ht)
  have hb (j : Option ℕ) : ∃ C : ℝ, ∀ x ∈ K, restartLawDensity F.kernels t j x ≤ C := by
    obtain ⟨C, hC⟩ := hK.bddAbove_image (hc j).continuousOn
    exact ⟨C, fun x hx => hC ⟨x,hx,rfl⟩⟩
  choose B hB using hb
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    (F.tendstoLocallyUniformly_density hv ht).tendstoLocallyUniformlyOn
  obtain ⟨N, hN⟩ := (eventually_atTop.mp (hu.eventually_forall_le
    (show B none < B none+1 by linarith) (hB none)))
  let C := |B none| + 2 + ∑ n ∈ Finset.range N, |B (some n)|
  have hsum : 0 ≤ ∑ n ∈ Finset.range N, |B (some n)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro j x hx
  cases j with
  | none => exact (hB none x hx).trans (by dsimp [C]; linarith [le_abs_self (B none)])
  | some n =>
    by_cases hn : N ≤ n
    · exact (hN n hn x hx).trans (by dsimp [C]; linarith [le_abs_self (B none)])
    · have hn' : n ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_not_ge hn)
      have hs : |B (some n)| ≤ ∑ i ∈ Finset.range N, |B (some i)| :=
        Finset.single_le_sum (fun i _ => abs_nonneg (B (some i))) hn'
      exact (hB (some n) x hx).trans (by dsimp [C]; linarith [le_abs_self (B (some n)), abs_nonneg (B none)])

end
end InfiniteDyson
