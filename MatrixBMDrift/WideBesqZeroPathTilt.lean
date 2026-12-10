module

public import MatrixBMDrift.WideBesqZeroPathExtension
public import MatrixBMDrift.WideBesqSemigroup
public import MatrixBMDrift.HorizonDoob

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace MatrixBMDrift

/-- Freezing a canonical path is measurable in the entire natural history
through its freezing time. -/
theorem measurable_clampRealPath_naturalPast (S : Time) :
    Measurable[naturalPast (fun t (w : RealPath) => w.val t) S] (clampRealPath S) := by
  apply Measurable.subtype_mk (m := naturalPast (fun t (w : RealPath) => w.val t) S)
  exact @Measurable.of_eval RealPath Time (fun _ => ℝ)
    (naturalPast (fun t (w : RealPath) => w.val t) S) (fun _ => inferInstance) _
    (fun t => measurable_naturalPast (fun t (w : RealPath) => w.val t) (min_le_right t S))

/-- Conditional eigenfunction means make the terminal changes of measure
consistent on the complete observed path horizon. -/
theorem terminal_tilt_clamp_consistent
    {P : Measure RealPath} {K : MarkovSemigroup ℝ}
    (hP : HasMarkovLaw P (fun t (w : RealPath) => w.val t) K)
    (I : Set ℝ) (hI : ∀ᵐ w ∂P, ∀ t, w.val t ∈ I)
    (h : ℝ → ℝ≥0∞) (hh : Measurable h)
    (g d : Time → ℝ≥0∞)
    (heigen : ∀ t x, x ∈ I → ∫⁻ y, h y ∂K.kernel t x = g t * h x)
    (hd : ∀ S T, S ≤ T → d T * g (T-S) = d S)
    (S T : Time) (hST : S ≤ T) :
    ((P.withDensity (fun w => d T * h (w.val T))).map (clampRealPath S)) =
      ((P.withDensity (fun w => d S * h (w.val S))).map (clampRealPath S)) := by
  let X (t : Time) (w : RealPath) := w.val t
  letI := hP.1
  letI := K.isMarkov (T-S)
  ext A hA
  let B := clampRealPath S ⁻¹' A
  have hBpast : MeasurableSet[naturalPast X S] B := measurable_clampRealPath_naturalPast S hA
  have hB : MeasurableSet B := measurable_clampRealPath S hA
  rw [Measure.map_apply (measurable_clampRealPath S) hA,
    Measure.map_apply (measurable_clampRealPath S) hA,
    withDensity_apply _ hB, withDensity_apply _ hB,
    lintegral_const_mul, lintegral_const_mul]
  have hm := hP.restrict_map_eq_bind hST B hBpast
  have hmean : (∫⁻ w in B, h (w.val T) ∂P) =
      g (T-S) * ∫⁻ w in B, h (w.val S) ∂P := by
    rw [← lintegral_map hh (hP.2.1 T), hm,
      Measure.lintegral_bind (Kernel.aemeasurable _) hh.aemeasurable,
      lintegral_map (hh.lintegral_kernel (κ := K.kernel (T-S))) (hP.2.1 S)]
    calc (∫⁻ w in B, ∫⁻ y, h y ∂K.kernel (T-S) (w.val S) ∂P)
      _ = ∫⁻ w in B, g (T-S) * h (w.val S) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae hI] with w hw
        exact heigen (T-S) (w.val S) (hw S)
      _ = _ := lintegral_const_mul _ (hh.comp (hP.2.1 S))
  rw [hmean, ← mul_assoc, hd S T hST]
  all_goals exact hh.comp (hP.2.1 _)

/-- Global continuous-path extension of normalized finite terminal Doob
changes of measure, with exact full-horizon likelihoods. -/
theorem exists_realPath_law_of_terminal_tilts
    {P : Measure RealPath} {K : MarkovSemigroup ℝ}
    (hP : HasMarkovLaw P (fun t (w : RealPath) => w.val t) K)
    (I : Set ℝ) (hI : ∀ᵐ w ∂P, ∀ t, w.val t ∈ I)
    (h : ℝ → ℝ≥0∞) (hh : Measurable h)
    (g d : Time → ℝ≥0∞)
    (heigen : ∀ t x, x ∈ I → ∫⁻ y, h y ∂K.kernel t x = g t * h x)
    (hd : ∀ S T, S ≤ T → d T * g (T-S) = d S)
    (hinit : ∀ᵐ w ∂P, d 0 * h (w.val 0) = 1) :
    ∃ Q : Measure RealPath, IsProbabilityMeasure Q ∧
      ∀ T, Q.map (clampRealPath T) =
        (P.withDensity (fun w => d T * h (w.val T))).map (clampRealPath T) := by
  let M (T : Time) := P.withDensity (fun w => d T * h (w.val T))
  letI := hP.1
  have hzero : M 0 = P := by
    change P.withDensity _ = P
    rw [withDensity_congr_ae hinit]
    change P.withDensity 1 = P
    exact withDensity_one
  have hMprob (T : Time) : IsProbabilityMeasure (M T) := by
    have hh := terminal_tilt_clamp_consistent hP I hI h hh g d heigen hd 0 T bot_le
    change (M T).map (clampRealPath 0) = (M 0).map (clampRealPath 0) at hh
    rw [hzero] at hh
    haveI : IsProbabilityMeasure ((M T).map (clampRealPath 0)) := by rw [hh]; infer_instance
    exact Measure.isProbabilityMeasure_of_map (measurable_clampRealPath 0).aemeasurable
  letI := hMprob
  let ν (T : Time) := (M T).map (clampRealPath T)
  have hνprob : ∀ T, IsProbabilityMeasure (ν T) := fun T => inferInstance
  letI := hνprob
  apply exists_realPath_law_of_consistent_clamps ν
  intro S T hST
  change ((M T).map (clampRealPath T)).map (clampRealPath S) = (M S).map (clampRealPath S)
  rw [Measure.map_map (measurable_clampRealPath S) (measurable_clampRealPath T)]
  have heq : clampRealPath S ∘ clampRealPath T = clampRealPath S := by
    funext w
    apply Subtype.ext
    funext t
    simp only [Function.comp_apply,clampRealPath_apply,min_assoc,min_eq_left hST]
  rw [heq]
  exact terminal_tilt_clamp_consistent hP I hI h hh g d heigen hd S T hST

/-- The literal zero-start wide BESQ finite-horizon likelihood. -/
def wideBesqZeroPathLikelihood (ν rate : ℝ) (T : Time) (w : RealPath) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-rate * (T : ℝ)) *
    (besselPhi ν rate (w.val T) / besselPhi ν rate 0))

/-- An actual ordinary zero-start BESQ Markov path law produces a global
wide-sense continuous-path probability with the exact endpoint likelihood on
every finite horizon. No global absolute continuity is asserted or required. -/
theorem exists_wideBesq_zero_pathLaw {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate)
    {P : Measure RealPath}
    (hP : HasMarkovLaw P (fun t (w : RealPath) => w.val t) (besqMarkovSemigroup ν hν))
    (hinit : ∀ᵐ w ∂P, w.val 0 = 0)
    (hNonneg : ∀ᵐ w ∂P, ∀ t, 0 ≤ w.val t) :
    ∃ Q : Measure RealPath, IsProbabilityMeasure Q ∧
      ∀ T, Q.map (clampRealPath T) =
        (P.withDensity (wideBesqZeroPathLikelihood ν rate T)).map (clampRealPath T) := by
  let h (y : ℝ) := ENNReal.ofReal (besselPhi ν rate y)
  let g (T : Time) := ENNReal.ofReal (Real.exp (rate * (T : ℝ)))
  let d (T : Time) := ENNReal.ofReal (Real.exp (-rate * (T : ℝ))) / h 0
  have hh : Measurable h := (contDiff_besselPhi hν rate).continuous.measurable.ennreal_ofReal
  have hzero : 0 < besselPhi ν rate 0 := besselPhi_pos hν hrate (le_refl 0)
  have hd : ∀ S T : Time, S ≤ T → d T * g (T-S) = d S := by
    intro S T hST
    dsimp only [d,g]
    rw [div_eq_mul_inv, mul_right_comm _ ((h 0)⁻¹), ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
      NNReal.coe_sub hST]
    rw [div_eq_mul_inv]
    congr 2
    ring
  have hini : ∀ᵐ w ∂P, d 0 * h (w.val 0) = 1 := by
    filter_upwards [hinit] with w hw
    rw [hw]
    simp only [d, NNReal.coe_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
    exact ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hzero).ne' ENNReal.ofReal_ne_top
  have heigen : ∀ t x, x ∈ Ici (0 : ℝ) →
      ∫⁻ y, h y ∂(besqMarkovSemigroup ν hν).kernel t x = g t * h x := by
    intro t x hx
    rw [lintegral_besqMarkovSemigroup_besselPhi hν hrate hx t,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
  obtain ⟨Q,hQ,hQT⟩ := exists_realPath_law_of_terminal_tilts hP (Ici 0)
    hNonneg h hh g d heigen hd hini
  refine ⟨Q,hQ,?_⟩
  intro T
  rw [hQT T]
  congr 2
  funext w
  unfold wideBesqZeroPathLikelihood
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_div_of_pos hzero]
  dsimp only [d,h]
  simp only [div_eq_mul_inv]
  ring

end MatrixBMDrift
