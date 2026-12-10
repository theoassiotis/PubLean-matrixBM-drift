module

public import MatrixBMDrift.Section5Entrance
public import MatrixBMDrift.ConditionedSpectral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The Scheffé argument in Lemma 5.9 and its use with a Markov
transition. The only domination is by the limiting probability density. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace MatrixBMDrift

/-- Almost-everywhere convergence of normalized nonnegative densities
implies convergence of their integrated absolute difference. -/
theorem tendsto_integral_abs_sub_of_density_limit
    {E ι : Type*} [MeasurableSpace E] (μ : Measure E)
    {l : Filter ι} [l.IsCountablyGenerated] {f : ι → E → ℝ} {g : E → ℝ}
    (hf : ∀ᶠ i in l, Integrable (f i) μ ∧ (∀ᵐ y ∂μ, 0 ≤ f i y) ∧
      (∫ y, f i y ∂μ) = 1)
    (hg : Integrable g μ) (hg0 : ∀ᵐ y ∂μ, 0 ≤ g y)
    (hg1 : (∫ y, g y ∂μ) = 1)
    (hlim : ∀ᵐ y ∂μ, Tendsto (fun i => f i y) l (𝓝 (g y))) :
    Tendsto (fun i => ∫ y, |f i y - g y| ∂μ) l (𝓝 0) := by
  let overlap (i : ι) (y : E) := min (f i y) (g y)
  have hMin (i : ι) (hi : Integrable (f i) μ) :
      AEStronglyMeasurable (overlap i) μ :=
    (hi.1.aemeasurable.min hg.1.aemeasurable).aestronglyMeasurable
  have hBound (i : ι) (hi : ∀ᵐ y ∂μ, 0 ≤ f i y) :
      ∀ᵐ y ∂μ, ‖overlap i y‖ ≤ g y := by
    filter_upwards [hi,hg0] with y h₁ h₂
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min h₁ h₂)]
    exact min_le_right _ _
  have hInt : Tendsto (fun i => ∫ y, overlap i y ∂μ) l (𝓝 1) := by
    rw [← hg1]
    apply tendsto_integral_filter_of_dominated_convergence g
      (hf.mono fun i h => hMin i h.1) (hf.mono fun i h => hBound i h.2.1) hg
    filter_upwards [hlim] with y hy
    have hc : Tendsto (fun _ : ι => g y) l (𝓝 (g y)) := tendsto_const_nhds
    simpa only [overlap, min_self] using hy.min hc
  have hEq : (fun i => ∫ y, |f i y - g y| ∂μ) =ᶠ[l]
      (fun i => 2 - 2 * ∫ y, overlap i y ∂μ) := by
    filter_upwards [hf] with i hi
    have hiM : Integrable (overlap i) μ := hg.mono' (hMin i hi.1) (hBound i hi.2.1)
    have hDiff (y : E) : |f i y - g y| = f i y + g y - 2 * overlap i y := by
      change |f i y - g y| = f i y + g y - 2 * min (f i y) (g y)
      by_cases hy : f i y ≤ g y
      · rw [min_eq_left hy, abs_of_nonpos (sub_nonpos.mpr hy)]
        ring
      · rw [min_eq_right (le_of_not_ge hy),
          abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hy))]
        ring
    simp only [hDiff]
    have hSum : Integrable (fun y => f i y + g y) μ := hi.1.add hg
    have hSumI : (∫ y, f i y + g y ∂μ) = (∫ y, f i y ∂μ) + (∫ y, g y ∂μ) :=
      integral_add hi.1 hg
    rw [integral_sub hSum (hiM.const_mul 2), hSumI, integral_const_mul, hi.2.2, hg1]
    norm_num
  have ht := (tendsto_const_nhds (x := (2 : ℝ))).sub (hInt.const_mul 2)
  simp only [mul_one, sub_self] at ht
  exact ht.congr' hEq.symm

/-- The absolute-difference estimate controls any fixed bounded
measurable test, including a discontinuous probability kernel test. -/
theorem tendsto_integral_mul_of_density_limit
    {E ι : Type*} [MeasurableSpace E] (μ : Measure E)
    {l : Filter ι} [l.IsCountablyGenerated] {f : ι → E → ℝ} {g : E → ℝ}
    (hf : ∀ᶠ i in l, Integrable (f i) μ ∧ (∀ᵐ y ∂μ, 0 ≤ f i y) ∧
      (∫ y, f i y ∂μ) = 1)
    (hg : Integrable g μ) (hg0 : ∀ᵐ y ∂μ, 0 ≤ g y)
    (hg1 : (∫ y, g y ∂μ) = 1)
    (hlim : ∀ᵐ y ∂μ, Tendsto (fun i => f i y) l (𝓝 (g y)))
    (h : E → ℝ) (hm : Measurable h) (hb : ∀ y, |h y| ≤ 1) :
    Tendsto (fun i => ∫ y, f i y * h y ∂μ) l (𝓝 (∫ y, g y * h y ∂μ)) := by
  have hInt (f : E → ℝ) (hf : Integrable f μ) : Integrable (fun y => f y * h y) μ := by
    apply hf.norm.mono' (hf.1.mul hm.stronglyMeasurable.aestronglyMeasurable)
    exact ae_of_all _ fun y => by
      change ‖f y * h y‖ ≤ ‖f y‖
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hb y)
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    _ (tendsto_integral_abs_sub_of_density_limit μ hf hg hg0 hg1 hlim)
  filter_upwards [hf] with i hi
  rw [Real.dist_eq, ← integral_sub (hInt _ hi.1) (hInt _ hg)]
  calc
    |∫ y, f i y * h y - g y * h y ∂μ| ≤
        ∫ y, ‖f i y * h y - g y * h y‖ ∂μ := by
          simpa only [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm (μ := μ) (f := fun y => f i y * h y - g y * h y))
    _ ≤ ∫ y, |f i y - g y| ∂μ := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (hi.1.sub hg).abs
      exact ae_of_all _ fun y => by
        change ‖f i y * h y - g y * h y‖ ≤ |f i y - g y|
        rw [← sub_mul, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hb y)

/-- A real kernel test against a law given by a real reference density. -/
theorem HasDensityOn.bind_real_apply
    {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {ν μ : Measure E} {C : Set E} {f : E → ℝ}
    (h : HasDensityOn ν μ C f) (K : Kernel E F) [IsMarkovKernel K]
    {A : Set F} (hA : MeasurableSet A) :
    (ν.bind K).real A = ∫ y in C, f y * (K y).real A ∂μ := by
  rw [Measure.real_def, Measure.bind_apply hA (Kernel.aemeasurable _),
    ← integral_toReal (K.measurable_coe hA).aemeasurable
      (ae_of_all _ fun y => measure_lt_top (K y) A),
    h.2.2, densityOn, integral_withDensity_eq_integral_toReal_smul₀
      h.1.ennreal_ofReal (ae_of_all _ fun _ => lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top)]
  apply integral_congr_ae
  filter_upwards [h.2.1] with y hy
  rw [ENNReal.toReal_ofReal hy]
  rfl

/-- The probability-density limit commutes with any fixed Markov
kernel on all measurable sets. -/
theorem tendsto_bind_real_apply_of_density_limit
    {E F ι : Type*} [MeasurableSpace E] [MeasurableSpace F] (μ : Measure E) (C : Set E)
    {l : Filter ι} [l.IsCountablyGenerated] {ν : ι → Measure E} {ν₀ : Measure E}
    {f : ι → E → ℝ} {g : E → ℝ}
    (hν : ∀ᶠ i in l, IsProbabilityMeasure (ν i) ∧ HasDensityOn (ν i) μ C (f i))
    [IsProbabilityMeasure ν₀] (hν₀ : HasDensityOn ν₀ μ C g)
    (hlim : ∀ᵐ y ∂μ.restrict C, Tendsto (fun i => f i y) l (𝓝 (g y)))
    (K : Kernel E F) [IsMarkovKernel K] {A : Set F} (hA : MeasurableSet A) :
    Tendsto (fun i => ((ν i).bind K).real A) l (𝓝 ((ν₀.bind K).real A)) := by
  rw [hν₀.bind_real_apply K hA]
  have hfi : ∀ᶠ i in l, Integrable (f i) (μ.restrict C) ∧
      (∀ᵐ y ∂μ.restrict C, 0 ≤ f i y) ∧ (∫ y in C, f i y ∂μ) = 1 := by
    filter_upwards [hν] with i hi
    let : IsProbabilityMeasure (ν i) := hi.1
    exact ⟨hi.2.integrable_of_probability,hi.2.2.1,hi.2.integral_eq_one⟩
  apply (tendsto_integral_mul_of_density_limit (μ.restrict C) hfi
    hν₀.integrable_of_probability hν₀.2.1 hν₀.integral_eq_one hlim
    (fun y => (K y).real A) (K.measurable_coe hA).ennreal_toReal (fun y => ?_)).congr'
  · filter_upwards [hν] with i hi
    exact (hi.2.bind_real_apply K hA).symm
  · change |(K y A).toReal| ≤ 1
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (show K y A ≤ 1 from prob_le_one)

/-- Passing a probability-density limit through Chapman–Kolmogorov
gives an entrance law. The convergence is taken only from strict starts. -/
theorem strictChamberEntrance_of_density_limit {n : ℕ} (x₀ : Row n)
    [NeBot (𝓝[positiveChamber n] x₀)]
    (Q : MarkovSemigroup (Row n)) (d : Time → Row n → Row n → ℝ)
    (hD : HasInteriorDensity Q d)
    (M : Time → Measure (Row n)) (g : Time → Row n → ℝ)
    (hProb : ∀ t : Time, 0 < t → IsProbabilityMeasure (M t))
    (hM : ∀ t : Time, 0 < t → HasDensityOn (M t) volume (positiveChamber n) (g t))
    (hlim : ∀ t : Time, 0 < t → ∀ᵐ y ∂(volume : Measure (Row n)).restrict (positiveChamber n),
      Tendsto (fun x => d t x y) (𝓝[positiveChamber n] x₀) (𝓝 (g t y))) :
    IsStrictChamberEntranceLaw M Q := by
  let C := positiveChamber n
  have hC := measurableSet_positiveChamber n
  intro t ht
  let : IsProbabilityMeasure (M t) := hProb t ht
  refine ⟨hProb t ht, ?_, ?_⟩
  · rw [(hM t ht).2.2, densityOn]
    apply withDensity_absolutelyContinuous
    rw [Measure.restrict_apply hC.compl]
    simp
  · intro s
    have hts : 0 < t+s := ht.trans_le le_self_add
    let : IsProbabilityMeasure (M (t+s)) := hProb _ hts
    let : IsMarkovKernel (Q.kernel s) := Q.isMarkov s
    have hSamp (v : Time) (hv : 0 < v) :
        ∀ᶠ x in 𝓝[C] x₀, IsProbabilityMeasure (Q.kernel v x) ∧
          HasDensityOn (Q.kernel v x) volume C (d v x) := by
      let : IsMarkovKernel (Q.kernel v) := Q.isMarkov v
      filter_upwards [self_mem_nhdsWithin (a := x₀) (s := C)] with x hx
      exact ⟨inferInstance, hD x hx v hv⟩
    ext A hA
    have hA₁ := tendsto_bind_real_apply_of_density_limit volume C (hSamp t ht)
      (hM t ht) (hlim t ht) (Q.kernel s) hA
    have hA₂ := tendsto_bind_real_apply_of_density_limit volume C (hSamp (t+s) hts)
      (hM (t+s) hts) (hlim (t+s) hts) (Kernel.id : Kernel (Row n) (Row n)) hA
    have hIdentity (ξ : Measure (Row n)) : ξ.bind (Kernel.id : Kernel (Row n) (Row n)) = ξ := by
      change ξ.bind Measure.dirac = ξ
      exact Measure.bind_dirac
    simp only [hIdentity] at hA₂
    have hChap (x : Row n) : (Q.kernel t x).bind (Q.kernel s) = Q.kernel (t+s) x := by
      rw [Q.add, Kernel.comp_apply]
    simp only [hChap] at hA₁
    let : IsProbabilityMeasure ((M t).bind (Q.kernel s)) :=
      inferInstanceAs (IsProbabilityMeasure ((Q.kernel s) ∘ₘ M t))
    exact (ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top ((M t).bind (Q.kernel s)) A) (measure_ne_top (M (t+s)) A)).mp
      (tendsto_nhds_unique hA₁ hA₂)

end MatrixBMDrift
