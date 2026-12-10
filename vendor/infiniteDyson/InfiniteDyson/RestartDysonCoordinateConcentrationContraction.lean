module

public import InfiniteDyson.FiniteDysonGaussianTransition
public import InfiniteDyson.FiniteDysonUniqueness
public import InfiniteDyson.FiniteStrongDysonExistence
public import InfiniteDyson.ScalarWienerLaw
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Synchronous Euclidean contraction for the dimension-free concentration
step (6.6), Assiotis–Li arXiv:2609.26386v1 §6.2. The checked dissipativity
and same-driver energy estimate are reused without a matrix-law premise. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators
namespace InfiniteDyson
noncomputable section

/-- Euclidean distance on a finite row, independent of its ambient sup norm. -/
def finiteRowEuclideanDistance {ι : Type*} [Fintype ι] (x y : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i, (x i - y i) ^ 2)

theorem finiteRowEuclideanDistance_nonneg {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    0 ≤ finiteRowEuclideanDistance x y := Real.sqrt_nonneg _

theorem finiteRow_coordinate_abs_le_distance {ι : Type*} [Fintype ι]
    (x y : ι → ℝ) (i : ι) : |x i - y i| ≤ finiteRowEuclideanDistance x y := by
  rw [finiteRowEuclideanDistance, ← Real.sqrt_sq_eq_abs (x i - y i)]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (x j - y j)) (Finset.mem_univ i))

/-- The literal Euclidean distance between synchronous finite Dyson rows
never increases. The estimate holds on one event for all nonnegative times. -/
theorem FiniteDysonSolution.pathwise_euclidean_contract
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {F G : Filtration Time m} {B X Y : Particles Ω} {β : ℝ}
    {I : Finset ℤ} {x y : ℤ → ℝ} (hβ : 0 ≤ β)
    (hX : FiniteDysonSolution P F B β I x X) (hY : FiniteDysonSolution P G B β I y Y) :
    ∀ᵐ ω ∂P, ∀ T : Time,
      finiteRowEuclideanDistance (fun i : I => X i T ω) (fun i : I => Y i T ω) ≤
        finiteRowEuclideanDistance (fun i : I => x i) (fun i : I => y i) := by
  filter_upwards [hX.pathwise_contract hβ hY] with ω hω T
  apply Real.sqrt_le_sqrt
  change (∑ i : I, (X i T ω - Y i T ω) ^ 2) ≤ ∑ i : I, (x i - y i) ^ 2
  rw [Finset.sum_coe_sort I (fun i : ℤ => (X i T ω - Y i T ω) ^ 2),
    Finset.sum_coe_sort I (fun i : ℤ => (x i - y i) ^ 2)]
  exact hω T

/-- A single ordered coordinate inherits the same dimension-free distance
bound under the synchronous coupling. -/
theorem FiniteDysonSolution.pathwise_coordinate_contract
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {F G : Filtration Time m} {B X Y : Particles Ω} {β : ℝ}
    {I : Finset ℤ} {x y : ℤ → ℝ} (hβ : 0 ≤ β)
    (hX : FiniteDysonSolution P F B β I x X) (hY : FiniteDysonSolution P G B β I y Y) :
    ∀ᵐ ω ∂P, ∀ T : Time, ∀ i : I,
      |X i T ω - Y i T ω| ≤
        finiteRowEuclideanDistance (fun j : I => x j) (fun j : I => y j) := by
  filter_upwards [hX.pathwise_euclidean_contract hβ hY] with ω hω T i
  exact (finiteRow_coordinate_abs_le_distance _ _ i).trans (hω T)

/-- Every pair of strict initial rows has an actual synchronous strong
coupling. Neither a coupling nor its contraction is left as an input. -/
theorem exists_synchronous_finiteDyson_euclidean_coupling
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β : ℝ) (hβ : 1 ≤ β) (x y : ℤ → ℝ)
    (hx : StrictMonoOn x (↑I : Set ℤ)) (hy : StrictMonoOn y (↑I : Set ℤ)) :
    ∃ X Y : Particles Ω, FiniteDysonSolution P F B β I x X ∧
      FiniteDysonSolution P F B β I y Y ∧ ∀ᵐ ω ∂P, ∀ T : Time,
        finiteRowEuclideanDistance (fun i : I => X i T ω) (fun i : I => Y i T ω) ≤
          finiteRowEuclideanDistance (fun i : I => x i) (fun i : I => y i) := by
  obtain ⟨X, hX, _⟩ := exists_finite_strong_dyson hB I β hβ x hx
  obtain ⟨Y, hY, _⟩ := exists_finite_strong_dyson hB I β hβ y hy
  exact ⟨X, Y, hX, hY, hX.pathwise_euclidean_contract (zero_le_one.trans hβ) hY⟩

end
end InfiniteDyson
