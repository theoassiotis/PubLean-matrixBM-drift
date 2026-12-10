module

public import InfiniteDyson.DenseWegnerExpectedCountPartition
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! The scalar probability passage in Aizenman–Peled–Schenker–Shamis–Sodin,
arXiv:1509.01799v4, §4 (4.1)–(4.3), used in Assiotis–Li v1 Lemma 5.13.
An explicit interval-hit bound for the original configuration law implies
the same expected interval-count bound. Actual finite simplicity makes
the occupied-cell approximation eventually exact; Fatou handles the
expectation. There is no matrix representation or spectral estimate
hidden in the premise. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology
namespace InfiniteDyson
noncomputable section

/-- Measurable event that the original configuration has an atom in an interval. -/
def wegnerIntervalHit (a b : ℝ) : Set Configuration :=
  {ξ | ξ.mass (Ioc a b) ≠ 0}

theorem measurableSet_wegnerIntervalHit (a b : ℝ) : MeasurableSet (wegnerIntervalHit a b) := by
  exact (measurable_configuration_mass_apply measurableSet_Ioc)
    (measurableSet_singleton 0).compl

theorem measurable_wegnerPartitionOccupancy (a b : ℝ) (N : ℕ) :
    Measurable (fun ξ => wegnerPartitionOccupancy ξ a b N) := by
  classical
  unfold wegnerPartitionOccupancy
  exact Finset.measurable_sum _ (fun j _ => measurable_const.min
    (measurable_configuration_mass_apply measurableSet_Ioc))

/-- Truncated multiplicity is bounded by the indicator of the actual hit event. -/
theorem lintegral_min_one_mass_le_hit (Q : Measure Configuration) (a b : ℝ) :
    (∫⁻ ξ, min 1 (ξ.mass (Ioc a b)) ∂Q) ≤ Q (wegnerIntervalHit a b) := by
  classical
  apply (lintegral_mono (fun ξ => show min 1 (ξ.mass (Ioc a b)) ≤
    (wegnerIntervalHit a b).indicator 1 ξ from ?_)).trans
    (lintegral_indicator_one_le _)
  by_cases h : ξ.mass (Ioc a b) = 0
  · simp [wegnerIntervalHit, h]
  · rw [Set.indicator_of_mem (show ξ ∈ wegnerIntervalHit a b from h)]
    exact min_le_left _ _

theorem lintegral_wegnerPartitionOccupancy_le_of_hit_bound
    (Q : Measure Configuration)
    {K : ℝ} (_hK : 0 ≤ K)
    (hhit : ∀ a b : ℝ, a < b → Q (wegnerIntervalHit a b) ≤ ENNReal.ofReal (K*(b-a)))
    {a b : ℝ} (hab : a ≤ b) (N : ℕ) : (∫⁻ ξ, wegnerPartitionOccupancy ξ a b N ∂Q) ≤
      ENNReal.ofReal (K*(b-a)) := by
  by_cases heq : a=b
  · subst b
    simp [wegnerPartitionOccupancy, wegnerPartitionEdge]
  have hab' : a < b := lt_of_le_of_ne hab heq
  unfold wegnerPartitionOccupancy
  rw [lintegral_finsetSum]
  · calc
      _ ≤ ∑ j ∈ Finset.range (N+1), ENNReal.ofReal
          (K*((b-a)/((N:ℝ)+1))) := by
        apply Finset.sum_le_sum
        intro j hj
        apply (lintegral_min_one_mass_le_hit Q _ _).trans
        have hw := wegnerPartitionEdge_width a b N j
        have hpos : 0 < (b-a)/((N:ℝ)+1) := by positivity
        have hlt : wegnerPartitionEdge a b N j < wegnerPartitionEdge a b N (j+1) := by linarith
        simpa only [hw] using hhit _ _ hlt
      _ = ENNReal.ofReal (K*(b-a)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        push_cast
        field_simp
  · intro j hj
    exact measurable_const.min (measurable_configuration_mass_apply measurableSet_Ioc)

/-- A finite simple original configuration law inherits the expected-count
Wegner estimate from its interval-hit estimate, with exactly the same constant.
The finite tuple is only used to justify literal eventual separation. -/
theorem expected_Ioc_count_le_of_interval_hit_bound
    (Q : Measure Configuration)
    (hfinite : ∀ᵐ ξ ∂Q, ∃ (n : ℕ) (x : Fin n → ℝ), Function.Injective x ∧
      ξ = Configuration.ofTuple x)
    {K : ℝ} (hK : 0 ≤ K)
    (hhit : ∀ a b : ℝ, a < b → Q (wegnerIntervalHit a b) ≤ ENNReal.ofReal (K*(b-a)))
    {a b : ℝ} (hab : a ≤ b) :
    (∫⁻ ξ, ξ.mass (Ioc a b) ∂Q) ≤ ENNReal.ofReal (K*(b-a)) := by
  classical
  have hBound := lintegral_wegnerPartitionOccupancy_le_of_hit_bound Q hK hhit hab
  have hconv : ∀ᵐ ξ ∂Q, Tendsto (fun N => wegnerPartitionOccupancy ξ a b N) atTop
      (𝓝 (ξ.mass (Ioc a b))) := by
    filter_upwards [hfinite] with ξ hξ
    obtain ⟨n, x, hx, rfl⟩ := hξ
    exact tendsto_const_nhds.congr' ((wegnerPartitionOccupancy_eventually_eq_of_injective x hx hab).mono (fun _ h => h.symm))
  have he : (fun ξ => liminf (fun N => wegnerPartitionOccupancy ξ a b N) atTop) =ᵐ[Q]
      (fun ξ => ξ.mass (Ioc a b)) := hconv.mono (fun _ h => h.liminf_eq)
  rw [← lintegral_congr_ae he]
  exact (lintegral_liminf_le (fun N => measurable_wegnerPartitionOccupancy a b N)).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall hBound))

end
end InfiniteDyson
