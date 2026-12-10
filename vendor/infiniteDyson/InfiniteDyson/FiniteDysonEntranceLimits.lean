module

public import InfiniteDyson.FiniteStrongDysonExistence
public import Mathlib.Topology.MetricSpace.Cauchy

/-! Synchronous contraction as an entrance-approximation input for
Assiotis–Li, Proposition 2.21. The result here concerns fixed labelled
arrays on one common Brownian space. -/

@[expose] public section

open Filter Set MeasureTheory
open scoped BigOperators NNReal Topology

namespace InfiniteDyson

noncomputable section

/-- The common-driver limit on the fixed active label set. -/
def finiteLabelEntrance {Ω : Type*} (I : Finset ℤ) (x : ℤ → ℝ) (XN : ℕ → Particles Ω) :
    Particles Ω := fun i t ω => if i ∈ I then limUnder atTop (fun N => XN N i t ω) else x i

private theorem tendsto_initial_row_squared_pair {I : Finset ℤ} {x : ℤ → ℝ} {xN : ℕ → ℤ → ℝ}
    (hx : ∀ i ∈ I, Tendsto (fun N => xN N i) atTop (𝓝 (x i))) :
    Tendsto (fun p : ℕ × ℕ => ∑ i ∈ I, (xN p.1 i - xN p.2 i) ^ 2) atTop (𝓝 0) := by
  rw [← prod_atTop_atTop_eq]
  have h := tendsto_finsetSum I (fun i hi => (((hx i hi).comp tendsto_fst).sub
    ((hx i hi).comp tendsto_snd)).pow 2)
  simpa only [Function.comp_apply, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero]
    using h

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration Time m} {B : Particles Ω} {β : ℝ} {I : Finset ℤ} {x : ℤ → ℝ}
  {xN : ℕ → ℤ → ℝ} {XN : ℕ → Particles Ω}

/-- The distance between initial rows controls all later times, and the
limit of the trajectories is uniform even on the full time domain. -/
theorem ae_finiteLabelEntrance_uniform (hβ : 0 ≤ β)
    (hN : ∀ N, FiniteDysonSolution P F B β I (xN N) (XN N))
    (hx : ∀ i ∈ I, Tendsto (fun N => xN N i) atTop (𝓝 (x i))) :
    ∀ᵐ ω ∂P, ∀ i ∈ I,
      TendstoUniformly (fun N t => XN N i t ω) (fun t => finiteLabelEntrance I x XN i t ω) atTop ∧
      Continuous (fun t => finiteLabelEntrance I x XN i t ω) := by
  have hcontract : ∀ᵐ ω ∂P, ∀ M N T,
      (∑ i ∈ I, (XN M i T ω - XN N i T ω) ^ 2) ≤ ∑ i ∈ I, (xN M i - xN N i) ^ 2 :=
    ae_all_iff.2 fun M => ae_all_iff.2 fun N => (hN M).pathwise_contract hβ (hN N)
  filter_upwards [hcontract, ae_all_iff.2 (fun N => (hN N).2)] with ω hω hpaths
  intro i hi
  have hCau : UniformCauchySeqOn (fun N t => XN N i t ω) atTop (univ : Set Time) := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hsmall := (tendsto_initial_row_squared_pair hx).eventually (Iio_mem_nhds hε2)
    rw [eventually_atTop_prod_self'] at hsmall
    obtain ⟨K, hK⟩ := hsmall
    refine ⟨K, fun M hM N hN' t _ => ?_⟩
    have hsq := (Finset.single_le_sum (fun j _ => sq_nonneg (XN M j t ω - XN N j t ω)) hi).trans
      (hω M N t)
    have hlt : (XN M i t ω - XN N i t ω) ^ 2 < ε ^ 2 := hsq.trans_lt (hK M hM N hN')
    rw [Real.dist_eq]
    exact (sq_lt_sq₀ (abs_nonneg _) hε.le).mp (by rwa [sq_abs])
  have hpoint (t : Time) : Tendsto (fun N => XN N i t ω) atTop
      (𝓝 (finiteLabelEntrance I x XN i t ω)) := by
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (hCau.cauchySeq (mem_univ t))
    simpa only [finiteLabelEntrance, ite_eq_left hi, hz.limUnder_eq] using hz
  have hU := tendstoUniformlyOn_univ.mp (hCau.tendstoUniformlyOn_of_tendsto (fun t _ => hpoint t))
  exact ⟨hU, hU.continuous (Eventually.of_forall fun N => (hpaths N).1 i hi).frequently⟩

theorem finiteLabelEntrance_adapted (hN : ∀ N, FiniteDysonSolution P F B β I (xN N) (XN N)) :
    ∀ i, Adapted F (finiteLabelEntrance I x XN i) := by
  intro i t
  let : MeasurableSpace Ω := F t
  change Measurable (fun ω : Ω =>
    if i ∈ I then limUnder (atTop : Filter ℕ) (fun N => XN N i t ω) else x i)
  by_cases hi : i ∈ I
  · simp only [ite_eq_left hi]
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.limUnder
    intro N
    exact ((hN N).1 i hi t).stronglyMeasurable
  · simp only [ite_eq_right hi]
    exact measurable_const

theorem finiteLabelEntrance_strongFor (hN : ∀ N, StrongFor P B (XN N)) :
    StrongFor P B (finiteLabelEntrance I x XN) := by
  intro i t
  let : MeasurableSpace Ω := augmentedBrownianPast P B t
  change Measurable (fun ω : Ω =>
    if i ∈ I then limUnder (atTop : Filter ℕ) (fun N => XN N i t ω) else x i)
  by_cases hi : i ∈ I
  · simp only [ite_eq_left hi]
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.limUnder
    intro N
    exact (hN N i t).stronglyMeasurable
  · simp only [ite_eq_right hi]
    exact measurable_const

theorem ae_finiteLabelEntrance_initial (hB : BrownianFamily P F B) (hβ : 0 ≤ β)
    (hN : ∀ N, FiniteDysonSolution P F B β I (xN N) (XN N))
    (hx : ∀ i ∈ I, Tendsto (fun N => xN N i) atTop (𝓝 (x i))) :
    ∀ᵐ ω ∂P, ∀ i, finiteLabelEntrance I x XN i 0 ω = x i := by
  filter_upwards [ae_finiteLabelEntrance_uniform hβ hN hx,
    ae_all_iff.2 (fun N => (hN N).2),
    ae_all_iff.2 (fun i => (hB.1 i).1.toIsPreBrownianReal.eval_zero_ae_eq_zero)] with ω hω hp hb
  intro i
  by_cases hi : i ∈ I
  · have h0 := (hω i hi).1.tendsto_at 0
    have he (N : ℕ) : XN N i 0 ω = xN N i := by simpa [hb i] using ((hp N).2.2 i hi 0).2
    simp only [he] at h0
    exact tendsto_nhds_unique h0 (hx i hi)
  · simp [finiteLabelEntrance, hi]

/-- The limit depends only on the limiting initial row on a given Brownian
space, for every choice of strictly ordered approximating rows and versions. -/
theorem ae_finiteLabelEntrance_eq_of_common_driver (hβ : 0 ≤ β)
    (hN : ∀ N, FiniteDysonSolution P F B β I (xN N) (XN N))
    (hx : ∀ i ∈ I, Tendsto (fun N => xN N i) atTop (𝓝 (x i)))
    {yN : ℕ → ℤ → ℝ} {YN : ℕ → Particles Ω}
    (hM : ∀ N, FiniteDysonSolution P F B β I (yN N) (YN N))
    (hy : ∀ i ∈ I, Tendsto (fun N => yN N i) atTop (𝓝 (x i))) :
    ∀ᵐ ω ∂P, ∀ i t, finiteLabelEntrance I x XN i t ω = finiteLabelEntrance I x YN i t ω := by
  have hcontract := ae_all_iff.2 fun N => (hN N).pathwise_contract hβ (hM N)
  have hdist : Tendsto (fun N => ∑ i ∈ I, (xN N i - yN N i) ^ 2) atTop (𝓝 0) := by
    simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero] using
      tendsto_finsetSum I (fun i hi => ((hx i hi).sub (hy i hi)).pow 2)
  filter_upwards [ae_finiteLabelEntrance_uniform hβ hN hx,
    ae_finiteLabelEntrance_uniform hβ hM hy, hcontract] with ω hX hY hXY
  intro i t
  by_cases hi : i ∈ I
  · have hlimit := (((hX i hi).1.tendsto_at t).sub ((hY i hi).1.tendsto_at t)).pow 2
    have hle := le_of_tendsto_of_tendsto' hlimit hdist fun N =>
      (Finset.single_le_sum (fun j _ => sq_nonneg (XN N j t ω - YN N j t ω)) hi).trans (hXY N t)
    have hz := le_antisymm hle (sq_nonneg (finiteLabelEntrance I x XN i t ω -
      finiteLabelEntrance I x YN i t ω))
    exact sub_eq_zero.mp (by nlinarith only [hz])
  · simp only [finiteLabelEntrance, ite_eq_right hi]

/-- A fixed nondecreasing labelled initial row always admits strictly
ordered approximations, including rows with arbitrarily repeated entries. -/
theorem exists_strictRow_approximation (hx : MonotoneOn x (↑I : Set ℤ)) :
    ∃ xN : ℕ → ℤ → ℝ, (∀ N, StrictMonoOn (xN N) (↑I : Set ℤ)) ∧
      ∀ i ∈ I, Tendsto (fun N => xN N i) atTop (𝓝 (x i)) := by
  refine ⟨fun N i => x i + (i : ℝ) / ((N : ℝ) + 1), ?_, ?_⟩
  · intro N i hi j hj hij
    have hpos : 0 < (N : ℝ) + 1 := by positivity
    exact add_lt_add_of_le_of_lt (hx hi hj hij.le)
      ((div_lt_div_iff_of_pos_right hpos).mpr (by exact_mod_cast hij))
  · intro i _
    have hden : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hnum : Tendsto (fun _ : ℕ => (i : ℝ)) atTop (𝓝 (i : ℝ)) := tendsto_const_nhds
    have hconst : Tendsto (fun _ : ℕ => x i) atTop (𝓝 (x i)) := tendsto_const_nhds
    simpa only [add_zero] using hconst.add (hnum.div_atTop hden)

/-- Every coordinatewise approximation by strictly ordered initial rows has
a strong common-driver entrance limit on this fixed finite set of labels. -/
theorem exists_finiteLabelEntrance [IsProbabilityMeasure P] (hB : BrownianFamily P F B) (hβ : 1 ≤ β)
    (hOrder : ∀ N, StrictMonoOn (xN N) (↑I : Set ℤ))
    (hx : ∀ i ∈ I, Tendsto (fun N => xN N i) atTop (𝓝 (x i))) :
    ∃ XN : ℕ → Particles Ω, ∃ X : Particles Ω,
      (∀ N, FiniteDysonSolution P F B β I (xN N) (XN N) ∧ StrongFor P B (XN N)) ∧
      (∀ i, Adapted F (X i)) ∧ StrongFor P B X ∧
      (∀ᵐ ω ∂P, (∀ i, X i 0 ω = x i) ∧ ∀ i ∈ I,
        TendstoUniformly (fun N t => XN N i t ω) (fun t => X i t ω) atTop ∧
        Continuous (fun t => X i t ω)) := by
  choose XN hN using fun N => exists_finite_strong_dyson hB I β hβ (xN N) (hOrder N)
  have hs := fun N => (hN N).1
  refine ⟨XN, finiteLabelEntrance I x XN, hN, finiteLabelEntrance_adapted hs,
    finiteLabelEntrance_strongFor (fun N => (hN N).2), ?_⟩
  exact (ae_finiteLabelEntrance_initial hB (zero_le_one.trans hβ) hs hx).and
    (ae_finiteLabelEntrance_uniform (zero_le_one.trans hβ) hs hx)

end
end InfiniteDyson
