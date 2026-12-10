module

public import InfiniteDyson.BesselGapConstruction
public import MatrixBougerol.JointBrownianFiltration

/-! The exact Brownian normalization of the adjacent driver in Lemma 8.17:
`(Bᵢ₊₁−Bᵢ)/√2` is standard real Brownian motion, adapted to the supplied
common filtration, and its increments are independent of that filtration's past. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology

namespace InfiniteDyson

noncomputable section

/-- The normalized difference of two independent standard real Brownian
motions is standard real Brownian motion. Joint Gaussianity is obtained from
the actual pinned sum-index Gaussian-process construction. -/
theorem normalized_difference_isBrownian
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B C : Time → Ω → ℝ} (hB : IsBrownianReal B P) (hC : IsBrownianReal C P)
    (hBC : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P) :
    IsBrownianReal (fun t ω => (B t ω - C t ω) / Real.sqrt 2) P := by
  have hG := MatrixBougerol.JointBrownianFiltration.driver_isGaussianProcess
    hB.toIsPreBrownianReal hC.toIsPreBrownianReal hBC
  have hGaussian : IsGaussianProcess (fun t ω => (B t ω - C t ω) / Real.sqrt 2) P := by
    apply hG.of_isGaussianProcess
    intro t
    refine ⟨{(true, t), (false, t)},
      { toFun z := (z ⟨(true, t), by simp⟩ - z ⟨(false, t), by simp⟩) / Real.sqrt 2
        map_add' z w := by simp; ring
        map_smul' c z := by simp; ring }, ?_⟩
    intro ω
    rfl
  have hB2 (t : Time) : MemLp (B t) 2 P := (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hC2 (t : Time) : MemLp (C t) 2 P := (hC.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hcross (s t : Time) : cov[B s, C t; P] = 0 := by
    have hi := hBC.comp (measurable_pi_apply s) (measurable_pi_apply t)
    exact hi.covariance_eq_zero (hB2 s) (hC2 t)
  have hcross' (s t : Time) : cov[C s, B t; P] = 0 := by
    rw [covariance_comm]
    exact hcross t s
  refine ⟨hGaussian.isPreBrownianReal_of_covariance ?_ ?_, ?_⟩
  · intro t
    rw [integral_div, integral_sub ((hB2 t).integrable (by norm_num)) ((hC2 t).integrable (by norm_num)),
      hB.integral_eval, hC.integral_eval, sub_self, zero_div]
  · intro s t hst
    have hcov : cov[fun ω => B s ω - C s ω, fun ω => B t ω - C t ω; P] = 2 * (s : ℝ) := by
      rw [covariance_fun_sub_fun_sub (hB2 s) (hC2 s) (hB2 t) (hC2 t),
        hB.covariance_eval, hC.covariance_eval, hcross, hcross', min_eq_left hst]
      ring
    rw [covariance_fun_div_left, covariance_fun_div_right, hcov]
    have hs : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    rw [div_div, hsq]
    ring
  · filter_upwards [hB.cont, hC.cont] with ω hb hc
    exact (hb.sub hc).div_const _

/-- The normalized adjacent driver is standard Brownian motion. -/
theorem BrownianFamily.normalized_gap_driver_isBrownian
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B) (i : ℤ) :
    IsBrownianReal (fun t ω => (B (i + 1) t ω - B i t ω) / Real.sqrt 2) P :=
  normalized_difference_isBrownian (hB.1 (i + 1)).1 (hB.1 i).1
    (hB.2.1.indepFun (by omega : i + 1 ≠ i))

/-- The normalized driver retains exact common-filtration adaptation and
increment-past independence, so it is a genuine SDE driver in the original F. -/
theorem BrownianFamily.normalized_gap_driver_inputs
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B) (i : ℤ) :
    IsBrownianReal (fun t ω => (B (i + 1) t ω - B i t ω) / Real.sqrt 2) P ∧
      StronglyAdapted F (fun t ω => (B (i + 1) t ω - B i t ω) / Real.sqrt 2) ∧
      ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
        (fun ω => (B (i + 1) t ω - B i t ω) / Real.sqrt 2 -
          (B (i + 1) s ω - B i s ω) / Real.sqrt 2) inferInstance) (F s) P := by
  refine ⟨hB.normalized_gap_driver_isBrownian i,
    fun t => ((hB.stronglyAdapted (i + 1) t).sub (hB.stronglyAdapted i t)).div stronglyMeasurable_const, ?_⟩
  intro s t hst
  apply indep_of_indep_of_le_left (hB.2.2 s t hst).symm
  exact MeasurableSpace.comap_le_comap_of_eq_comp
    (fun z : ℤ → ℝ => (z (i + 1) - z i) / Real.sqrt 2)
    (((measurable_pi_apply (i + 1)).sub (measurable_pi_apply i)).div_const _)
    (by funext ω; simp only [Function.comp_def]; ring)

/-- Actual normalized Bessel solution with its standard Brownian driver
law checked explicitly. The coefficient β/2 is `(dimension−1)/2` for
dimension β+1≥2. -/
theorem exists_bessel_gap_with_standard_driver
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (β : ℝ) (hβ : 1 ≤ β) (i : ℤ) :
    IsBrownianReal (fun t ω => (B (i + 1) t ω - B i t ω) / Real.sqrt 2) P ∧
      ∃ R : Time → Ω → ℝ, StronglyAdapted F R ∧
        ∀ᵐ ω ∂P,
          NonnegativeReciprocalPath (β / 2)
            (fun t => (B (i + 1) t ω - B i t ω) / Real.sqrt 2) (fun t => R t ω) ∧
            ∀ t, 0 < t → 0 < R t ω :=
  ⟨hB.normalized_gap_driver_isBrownian i, exists_normalized_bessel_gap hB β hβ i⟩

end
end InfiniteDyson
