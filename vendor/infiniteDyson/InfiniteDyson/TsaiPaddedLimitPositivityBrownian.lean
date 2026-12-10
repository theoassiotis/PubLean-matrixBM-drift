module

public import InfiniteDyson.TsaiPaddedLimitPositivityRestart
public import InfiniteDyson.TsaiDampedFiniteDysonAdapters

/-! Countably many actual finite damped Dyson systems furnish every
pathwise barrier used by Proposition 5.6. Their starting spacings and
damping parameters are deterministic; pathwise selection follows only
after taking the countable probability-one intersection. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- The countable positive finite barrier family exists on the supplied
Brownian space, with the source's exact gap and damping normalizations. -/
theorem BrownianFamily.ae_tsaiFiniteDampedBarrierFamily
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {B : Particles Ω} (hB : BrownianFamily P F B)
    {β : ℝ} (hβ : 1 ≤ β) :
    ∀ᵐ ω ∂P, TsaiFiniteDampedBarrierFamily β
      (fun i t => B (i+1) t ω - B i t ω) := by
  have hEx (l u : ℤ) (k m : ℕ) : ∃ X : Particles Ω,
      FiniteDampedDysonSolution P F B β (β*(k:ℝ)/2) (Finset.Icc l u)
        (fun i => (i:ℝ)/(m+1:ℕ)) X := by
    obtain ⟨X,hX,_⟩ := exists_finite_strong_damped_dyson hB (Finset.Icc l u)
      β (β*(k:ℝ)/2) hβ (by positivity) (fun i => (i:ℝ)/(m+1:ℕ)) (by
        intro i hi j hj hij
        exact (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ)<(m+1:ℕ))).mpr
          (Int.cast_lt.mpr hij))
    exact ⟨X,hX⟩
  choose X hX using hEx
  have hOne (l u : ℤ) (k m : ℕ) : ∀ᵐ ω ∂P,
      (∀ j ∈ Finset.Icc l u, Continuous (fun t => X l u k m j t ω)) ∧
      (∀ t, StrictMonoOn (fun j => X l u k m j t ω) (Icc l u)) ∧
      (∀ j ∈ Finset.Ico l u,
        realGaps (fun i => X l u k m i 0 ω) j = 1/(m+1:ℕ)) ∧
      ∀ j ∈ Finset.Ico l u, ∀ t : Time,
        realGaps (fun i => X l u k m i t ω) j =
          realGaps (fun i => X l u k m i 0 ω) j +
            (B (j+1) t ω-B j t ω) - (B (j+1) 0 ω-B j 0 ω) +
            β/2 * ∫ r in (0:ℝ)..(t:ℝ),
              finiteGapDrift (Finset.Icc l u) (fun i => X l u k m i r.toNNReal ω) j -
                (k:ℝ)*realGaps (fun i => X l u k m i r.toNNReal ω) j := by
    filter_upwards [(hX l u k m).2, (hX l u k m).ae_initial hB,
      (hX l u k m).ae_adjacent_gap_increment_equation hB] with ω hω hinit heq
    have hj0 (j : ℤ) (hj : j ∈ Finset.Ico l u) : j ∈ Finset.Icc l u := by
      simp only [Finset.mem_Ico] at hj
      simp only [Finset.mem_Icc]
      omega
    have hj1 (j : ℤ) (hj : j ∈ Finset.Ico l u) : j+1 ∈ Finset.Icc l u := by
      simp only [Finset.mem_Ico] at hj
      simp only [Finset.mem_Icc]
      omega
    refine ⟨hω.1, fun t i hi j hj hij => hω.2.1 t i j
      (Finset.mem_Icc.mpr hi) (Finset.mem_Icc.mpr hj) hij, ?_, ?_⟩
    · intro j hj
      simp only [realGaps, hinit j (hj0 j hj), hinit (j+1) (hj1 j hj), Int.cast_add, Int.cast_one]
      ring
    · intro j hj t
      have h := (heq j (hj0 j hj) (hj1 j hj) t).2
      rw [h]
      congr 1
      calc
        _ = ∫ r in (0:ℝ)..(t:ℝ), β/2 *
            (finiteGapDrift (Finset.Icc l u) (fun i => X l u k m i r.toNNReal ω) j -
              (k:ℝ)*realGaps (fun i => X l u k m i r.toNNReal ω) j) := by
          apply intervalIntegral.integral_congr
          intro r _
          ring
        _ = _ := intervalIntegral.integral_const_mul _ _
  have hAll : ∀ᵐ ω ∂P, ∀ (l u : ℤ) (k m : ℕ), _ :=
    ae_all_iff.mpr (fun l => ae_all_iff.mpr (fun u =>
      ae_all_iff.mpr (fun k => ae_all_iff.mpr (fun m => hOne l u k m))))
  filter_upwards [hAll] with ω hω
  intro l u _hlu k m
  exact ⟨fun j t => X l u k m j t ω,hω l u k m⟩

/-- The same assertion at any deterministic restart uses the actual
increments of the original Brownian family and its shifted filtration. -/
theorem BrownianFamily.ae_tsaiFiniteDampedBarrierFamily_after
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {B : Particles Ω} (hB : BrownianFamily P F B)
    {β : ℝ} (hβ : 1 ≤ β) (s : Time) :
    ∀ᵐ ω ∂P, TsaiFiniteDampedBarrierFamily β
      (fun i t => (B (i+1) (s+t) ω-B i (s+t) ω) - (B (i+1) s ω-B i s ω)) := by
  have h := (hB.deterministicShift s).ae_tsaiFiniteDampedBarrierFamily hβ
  filter_upwards [h] with ω hω
  convert hω using 1
  ext i t
  simp only [brownianShift]
  ring

end
end InfiniteDyson
