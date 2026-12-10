module

public import InfiniteDyson.TsaiDampedFiniteDyson
public import InfiniteDyson.FiniteGapDrift

/-! Exact gap and deterministic restart interfaces for the finite lower
barriers in Tsai, arXiv:1405.6692v3, Lemma 3.5 and Proposition 5.6. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology
namespace InfiniteDyson

/-- Subtracting adjacent particle equations retains the actual damped
finite gap drift, with no change of noise or damping normalization. -/
theorem FiniteDampedDysonSolution.ae_adjacent_gap_equation
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B X : Particles Ω} {β ell : ℝ} {J : Finset ℤ} {x : ℤ → ℝ}
    (hX : FiniteDampedDysonSolution P F B β ell J x X) :
    ∀ᵐ ω ∂P, ∀ i : ℤ, i ∈ J → i + 1 ∈ J → ∀ T : Time,
      IntervalIntegrable (fun r : ℝ => β/2 * finiteGapDrift J (fun j => X j r.toNNReal ω) i -
        ell * realGaps (fun j => X j r.toNNReal ω) i) volume 0 (T : ℝ) ∧
      realGaps (fun j => X j T ω) i = realGaps x i + (B (i+1) T ω - B i T ω) +
        ∫ r in (0 : ℝ)..(T : ℝ), β/2 * finiteGapDrift J (fun j => X j r.toNNReal ω) i -
          ell * realGaps (fun j => X j r.toNNReal ω) i := by
  filter_upwards [hX.2] with ω hω
  intro i hi hi1 T
  have h0 := hω.2.2 i hi T
  have h1 := hω.2.2 (i+1) hi1 T
  have hf : (fun r : ℝ => β/2 * finiteGapDrift J (fun j => X j r.toNNReal ω) i -
      ell * realGaps (fun j => X j r.toNNReal ω) i) =
      (fun r : ℝ => (β/2 * finiteDrift J (fun j => X j r.toNNReal ω) (i+1) -
        ell * X (i+1) r.toNNReal ω) -
        (β/2 * finiteDrift J (fun j => X j r.toNNReal ω) i - ell * X i r.toNNReal ω)) := by
    funext r
    simp only [finiteGapDrift, realGaps]
    ring
  rw [hf]
  refine ⟨h1.1.sub h0.1, ?_⟩
  rw [intervalIntegral.integral_sub h1.1 h0.1]
  change X (i+1) T ω - X i T ω = x (i+1) - x i + _ + _
  rw [h1.2, h0.2]
  ring

/-- The deterministic initial row is attained on one event for all active labels. -/
theorem FiniteDampedDysonSolution.ae_initial
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B X : Particles Ω} {β ell : ℝ} {J : Finset ℤ} {x : ℤ → ℝ}
    (hX : FiniteDampedDysonSolution P F B β ell J x X)
    (hB : BrownianFamily P F B) :
    ∀ᵐ ω ∂P, ∀ i ∈ J, X i 0 ω = x i := by
  filter_upwards [hX.2, ae_all_iff.mpr (fun i =>
    (hB.1 i).1.toIsPreBrownianReal.eval_zero_ae_eq_zero)] with ω hω hz
  intro i hi
  simpa only [hz i, add_zero, NNReal.coe_zero, intervalIntegral.integral_same] using
    (hω.2.2 i hi 0).2

/-- Initial-value and increment form used by the finite gap comparison. -/
theorem FiniteDampedDysonSolution.ae_adjacent_gap_increment_equation
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B X : Particles Ω} {β ell : ℝ} {J : Finset ℤ} {x : ℤ → ℝ}
    (hX : FiniteDampedDysonSolution P F B β ell J x X)
    (hB : BrownianFamily P F B) :
    ∀ᵐ ω ∂P, ∀ i : ℤ, i ∈ J → i+1 ∈ J → ∀ T : Time,
      IntervalIntegrable (fun r : ℝ => β/2 * finiteGapDrift J (fun j => X j r.toNNReal ω) i -
        ell * realGaps (fun j => X j r.toNNReal ω) i) volume 0 (T : ℝ) ∧
      realGaps (fun j => X j T ω) i = realGaps (fun j => X j 0 ω) i +
        (B (i+1) T ω - B i T ω) - (B (i+1) 0 ω - B i 0 ω) +
        ∫ r in (0 : ℝ)..(T : ℝ), β/2 * finiteGapDrift J (fun j => X j r.toNNReal ω) i -
          ell * realGaps (fun j => X j r.toNNReal ω) i := by
  filter_upwards [hX.ae_adjacent_gap_equation, hX.ae_initial hB,
    ae_all_iff.mpr (fun i => (hB.1 i).1.toIsPreBrownianReal.eval_zero_ae_eq_zero)]
    with ω he hx hz
  intro i hi hi1 T
  simpa only [realGaps, hx i hi, hx (i+1) hi1, hz i, hz (i+1), sub_self, sub_zero] using
    he i hi hi1 T

/-- Every deterministic restart uses the shifted original filtration and
actual original increments, retaining strong dependence on those increments. -/
theorem exists_finite_strong_damped_dyson_after
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (s : Time) (I : Finset ℤ) (β ell : ℝ) (hβ : 1 ≤ β) (hell : 0 ≤ ell)
    (x : ℤ → ℝ) (hx : StrictMonoOn x (↑I : Set ℤ)) :
    ∃ X : Particles Ω,
      FiniteDampedDysonSolution P (brownianShiftFiltration F s) (brownianShift B s)
        β ell I x X ∧ StrongFor P (brownianShift B s) X :=
  exists_finite_strong_damped_dyson (hB.deterministicShift s) I β ell hβ hell x hx

end InfiniteDyson
