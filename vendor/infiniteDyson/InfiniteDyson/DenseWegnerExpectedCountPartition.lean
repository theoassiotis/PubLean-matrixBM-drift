module

public import InfiniteDyson.FiniteConfigurationConvergence
public import Mathlib.Order.SuccPred.IntervalSucc
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Scalar partition step of Aizenman–Peled–Schenker–Shamis–Sodin,
arXiv:1509.01799v4, §4 (4.1)–(4.3). A fine deterministic partition of
an interval eventually separates every atom of an actual finite simple
configuration. No random-matrix representation is assumed. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology
namespace InfiniteDyson
noncomputable section

/-- Equally spaced edges of the partition into `N+1` half-open cells. -/
def wegnerPartitionEdge (a b : ℝ) (N j : ℕ) : ℝ :=
  a + (b-a)*(j:ℝ)/((N:ℝ)+1)

/-- The occupied-cell approximation; multiplicity is truncated at one. -/
def wegnerPartitionOccupancy (ξ : Configuration) (a b : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (N+1), min 1
    (ξ.mass (Ioc (wegnerPartitionEdge a b N j) (wegnerPartitionEdge a b N (j+1))))

theorem wegnerPartitionEdge_mono {a b : ℝ} (hab : a ≤ b) (N : ℕ) :
    Monotone (wegnerPartitionEdge a b N) := by
  intro i j hij
  dsimp [wegnerPartitionEdge]
  gcongr

theorem wegnerPartitionEdge_width (a b : ℝ) (N j : ℕ) :
    wegnerPartitionEdge a b N (j+1)-wegnerPartitionEdge a b N j = (b-a)/((N:ℝ)+1) := by
  dsimp [wegnerPartitionEdge]
  push_cast
  ring

theorem wegnerPartition_sum_mass (ξ : Configuration) {a b : ℝ} (hab : a ≤ b) (N : ℕ) :
    (∑ j ∈ Finset.range (N+1), ξ.mass
      (Ioc (wegnerPartitionEdge a b N j) (wegnerPartitionEdge a b N (j+1)))) =
      ξ.mass (Ioc a b) := by
  let e := wegnerPartitionEdge a b N
  have he := wegnerPartitionEdge_mono hab N
  have hUnion : (⋃ j ∈ Finset.range (N+1), Ioc (e j) (e (j+1))) = Ioc a b := by
    have hh := he.biUnion_Ico_Ioc_map_succ 0 (N+1)
    simpa [e, wegnerPartitionEdge, Nat.cast_add, Nat.cast_one,
      show (N:ℝ)+1 ≠ 0 by positivity, Finset.mem_range] using hh
  rw [← hUnion, measure_biUnion_finset]
  · rintro i hi j hj hij
    exact he.pairwise_disjoint_on_Ioc_succ hij
  · exact fun _ _ => measurableSet_Ioc

/-- Any fixed finite injective tuple is eventually separated by the cells.
This is a literal eventual equality, stronger than convergence in probability. -/
theorem wegnerPartitionOccupancy_eventually_eq_of_injective
    {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x)
    {a b : ℝ} (hab : a ≤ b) :
    ∀ᶠ N : ℕ in atTop, wegnerPartitionOccupancy (Configuration.ofTuple x) a b N =
      (Configuration.ofTuple x).mass (Ioc a b) := by
  classical
  have hw : Tendsto (fun N : ℕ => (b-a)/((N:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [mul_zero, div_eq_mul_inv, one_mul] using
      (tendsto_const_nhds (x := b-a)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  have hp : ∀ i j : Fin n, ∀ᶠ N : ℕ in atTop,
      i ≠ j → (b-a)/((N:ℝ)+1) < |x i-x j| := by
    intro i j
    by_cases hij : i=j
    · exact Eventually.of_forall (fun _ h => (h hij).elim)
    · have hd : 0 < |x i-x j| := abs_pos.mpr (sub_ne_zero.mpr (fun h => hij (hx h)))
      exact (hw.eventually (gt_mem_nhds hd)).mono (fun _ h _ => h)
  have hp' : ∀ᶠ N : ℕ in atTop, ∀ i j : Fin n,
      i ≠ j → (b-a)/((N:ℝ)+1) < |x i-x j| :=
    eventually_all.mpr (fun i => eventually_all.mpr (hp i))
  filter_upwards [hp'] with N hN
  rw [wegnerPartitionOccupancy, ← wegnerPartition_sum_mass _ hab N]
  apply Finset.sum_congr rfl
  intro j hj
  apply min_eq_right
  rw [Configuration.ofTuple_mass_eq_card _ measurableSet_Ioc]
  norm_cast
  apply Finset.card_le_one.mpr
  intro i hi k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioc] at hi hk
  by_contra hik
  have hd := hN i k hik
  have hwidth := wegnerPartitionEdge_width a b N j
  have habs : |x i-x k| ≤ (b-a)/((N:ℝ)+1) := by
    rw [abs_le]
    constructor <;> linarith
  exact (not_lt_of_ge habs) hd

end
end InfiniteDyson
