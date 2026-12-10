module

public import InfiniteDyson.ContourKernelDerivativeConvergence

/-! Continuous spatial slices, the kernel regularity premise of Assiotis–Li
Proposition 2.10 for the kernels of Theorem 3.1, arXiv:2609.26386v1. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace InfiniteDyson

noncomputable section

theorem continuousOn_contourIntegral_parameterBox {b : ℝ} (hb : 0 < b)
    (v : ExtendedInitial b) {a T L sign : ℝ} (ha : 0 < a) (haT : a < T) (hT : T ∈ v.times)
    (hL : 0 ≤ L) (hsign : |sign| = 1) :
    ContinuousOn
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) => contourIntegral v p.1.1 p.1.2 p.2.1 p.2.2 sign)
      (contourParameterBox a T L) := by
  obtain ⟨c, hc, C, hC, _, _, hv⟩ := contourIntegrand_gaussian_bounds hb v.converges_const ha haT hT hL
  simp_rw [contourIntegral_eq_integral_contourIntegrand]
  apply continuousOn_of_dominated (bound := contourGlobalEnvelope c C sign)
  · intro p _
    exact (measurable_contourIntegrand v p.1.1 p.1.2 p.2.1 p.2.2 sign).aestronglyMeasurable
  · exact fun p hp => Eventually.of_forall fun q =>
      contourGaussianBound_le_globalEnvelope hc hC.le hv hsign q hp
  · exact integrable_contourGlobalEnvelope hc C sign
  · exact Eventually.of_forall fun q => by
      have hh := (continuousOn_contourHeatMultiplier (T := T) (L := L) ha
        (contourPoint sign q.1) q.2).mul_const
          (v.canonical (Complex.I * (q.2 : ℂ)) / v.canonical (contourPoint sign q.1) *
            contourTangent sign q.1)
      simpa only [contourIntegrand, analyticContourCore, contourHeatMultiplier, mul_assoc] using hh

theorem continuous_contourIntegral_fixed_times {b : ℝ} (hb : 0 < b) (v : ExtendedInitial b)
    {s t sign : ℝ} (hs : s ∈ v.times) (ht : t ∈ v.times) (hsign : |sign| = 1) :
    Continuous (fun p : ℝ × ℝ => contourIntegral v s p.1 t p.2 sign) := by
  rw [continuous_iff_continuousAt]
  intro p
  let a := min s t / 2
  let T := max s t
  let L := ‖p‖ + 1
  have hmin : 0 < min s t := lt_min hs.1 ht.1
  have ha : 0 < a := by dsimp only [a]; positivity
  have haT : a < T := by
    dsimp only [a, T]
    linarith [min_le_max (a := s) (b := t)]
  have hT : T ∈ v.times := by
    rcases le_total s t with hst | hts
    · simpa only [T, max_eq_right hst] using ht
    · simpa only [T, max_eq_left hts] using hs
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let B := Icc (-L) L ×ˢ Icc (-L) L
  have h₁ : Icc (-L) L ∈ 𝓝 p.1 := by
    have h := norm_fst_le p
    rw [Real.norm_eq_abs, abs_le] at h
    apply Icc_mem_nhds <;> dsimp [L] <;> linarith [h.1, h.2]
  have h₂ : Icc (-L) L ∈ 𝓝 p.2 := by
    have h := norm_snd_le p
    rw [Real.norm_eq_abs, abs_le] at h
    apply Icc_mem_nhds <;> dsimp [L] <;> linarith [h.1, h.2]
  have hB : B ∈ 𝓝 p := by
    rw [nhds_prod_eq]
    exact prod_mem_prod h₁ h₂
  have hpB : p ∈ B := mem_of_mem_nhds hB
  have has : a ≤ s := by dsimp only [a]; linarith [min_le_left s t]
  have hat : a ≤ t := by dsimp only [a]; linarith [min_le_right s t]
  have hMap : MapsTo (fun p : ℝ × ℝ => ((s,p.1),(t,p.2))) B (contourParameterBox a T L) :=
    fun q hq => ⟨⟨⟨has, le_max_left s t⟩, hq.1⟩, ⟨⟨hat, le_max_right s t⟩, hq.2⟩⟩
  have hcont : Continuous (fun p : ℝ × ℝ => ((s,p.1),(t,p.2))) := by fun_prop
  exact (((continuousOn_contourIntegral_parameterBox hb v ha haT hT hL hsign).comp
    hcont.continuousOn hMap) p hpB).continuousAt hB

theorem continuous_heat_fixed_time (s : ℝ) :
    Continuous (fun q : ℂ × ℂ => heat s q.1 q.2) := by
  unfold heat
  fun_prop

theorem continuous_residueCorrection_fixed_times (s t : ℝ) :
    Continuous (fun p : ℝ × ℝ => residueCorrection s p.1 t p.2) := by
  let F := fun (p : ℝ × ℝ) (u : ℝ) =>
    heat s (p.1 : ℂ) (Complex.I * (u : ℂ)) * heat t (-Complex.I * (p.2 : ℂ)) (u : ℂ)
  have hl : Continuous (fun q : (ℝ × ℝ) × ℝ => ((q.1.1 : ℂ), Complex.I * (q.2 : ℂ))) := by
    fun_prop
  have hr : Continuous (fun q : (ℝ × ℝ) × ℝ => (-Complex.I * (q.1.2 : ℂ), (q.2 : ℂ))) := by
    fun_prop
  have hF : Continuous (fun q : (ℝ × ℝ) × ℝ => F q.1 q.2) := by
    convert ((continuous_heat_fixed_time s).comp hl).mul ((continuous_heat_fixed_time t).comp hr) using 1
    funext q
    rfl
  rw [continuous_iff_continuousAt]
  intro p
  let K := Metric.closedBall p 1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKp : K ∈ 𝓝 p := Metric.closedBall_mem_nhds _ one_pos
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    hF.continuousOn
  change ContinuousAt (fun q => ∫ u in (-1 : ℝ)..1, F q u) p
  apply intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => C)
  · exact Eventually.of_forall fun q => (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [hKp] with q hq
    refine Eventually.of_forall fun u hu => hC (q, u) ⟨hq, ?_⟩
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    exact ⟨hu.1.le, hu.2⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun u _ => (hF.comp (continuous_id.prodMk continuous_const)).continuousAt

/-- The actual kernel has a continuous, hence measurable and locally bounded,
spatial slice for every fixed pair of admissible times. -/
theorem continuous_extendedKernel_fixed_times {b : ℝ} (hb : 0 < b)
    (v : ExtendedInitial b) {s t : ℝ} (hs : s ∈ v.times) (ht : t ∈ v.times) :
    Continuous (fun p : ℝ × ℝ => extendedKernel v s p.1 t p.2) := by
  have hm := continuous_contourIntegral_fixed_times hb v hs ht (by norm_num : |(-1 : ℝ)| = 1)
  have hp := continuous_contourIntegral_fixed_times hb v hs ht (by norm_num : |(1 : ℝ)| = 1)
  have hR := continuous_residueCorrection_fixed_times s t
  have hH : Continuous (fun p : ℝ × ℝ => backwardHeat s p.1 t p.2) := by
    by_cases h : t < s
    · simpa only [backwardHeat, h, ite_true, Function.comp_def] using
        (continuous_heat_fixed_time (s - t)).comp
          ((Complex.continuous_ofReal.comp continuous_fst).prodMk
            (Complex.continuous_ofReal.comp continuous_snd))
    · simp only [backwardHeat, h, ite_false, continuous_const]
  exact (((hm.sub hp).div_const _).add hR).sub hH

theorem measurable_locallyBounded_extendedKernel {b : ℝ} (hb : 0 < b) (v : ExtendedInitial b)
    {s t : ℝ} (hs : s ∈ v.times) (ht : t ∈ v.times) :
    Measurable (fun p : ℝ × ℝ => extendedKernel v s p.1 t p.2) ∧
    ∀ C : Set (ℝ × ℝ), IsCompact C → ∃ M : ℝ, ∀ p ∈ C, ‖extendedKernel v s p.1 t p.2‖ ≤ M := by
  have h := continuous_extendedKernel_fixed_times hb v hs ht
  exact ⟨h.measurable, fun _ hC => hC.exists_bound_of_continuousOn h.continuousOn⟩

end
end InfiniteDyson
