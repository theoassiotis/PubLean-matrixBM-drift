module

public import InfiniteDyson.BesselNormalizedDriver
public import MatrixBougerol.ContinuousLocalItoLocality
public import InterlacingDiffusions.Analysis.ScalarDiffusionUnreflectedTransform
import Mathlib.Tactic






@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic

namespace MatrixBMDrift

/-- Integrability from time zero suffices for a function on nonnegative time. -/
lemma besqZeroOrdinary_intervalIntegrable {f : ℝ≥0 → ℝ}
    (hf : ∀ T : ℝ≥0, IntervalIntegrable (fun r : ℝ => f r.toNNReal) volume 0 T)
    (s t : ℝ) : IntervalIntegrable (fun r : ℝ => f r.toNNReal) volume s t := by
  let A := min (min s t) 0
  let T := (max s t).toNNReal
  have hA : A ≤ 0 := min_le_right _ _
  have hneg : IntervalIntegrable (fun r : ℝ => f r.toNNReal) volume A 0 := by
    apply (intervalIntegrable_const (c := f 0)).congr
    intro r hr
    have hr0 : r ≤ 0 := hr.2.trans (max_le hA le_rfl)
    simp [Real.toNNReal_of_nonpos hr0]
  apply (hneg.trans (hf T)).mono_set
  rw [uIcc_of_le (hA.trans T.coe_nonneg)]
  apply uIcc_subset_Icc
  · exact ⟨(min_le_left _ _).trans (min_le_left _ _),
      (le_max_left s t).trans (Real.le_coe_toNNReal _)⟩
  · exact ⟨(min_le_left _ _).trans (min_le_right _ _),
      (le_max_right s t).trans (Real.le_coe_toNNReal _)⟩

section Brownian
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
  (hBa : StronglyAdapted ℱ B)
  (hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)

/-- The constant unit Brownian integrand represents the Brownian increment. -/
theorem besqZeroOrdinary_unit_terminal (T : ℝ≥0) :
    ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun _ _ => 1) T ∧
      (fun ω => B T ω - B 0 ω) =ᵐ[P]
        itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H := by
  let q : PredictableInterval ℱ P :=
    ⟨0, T, bot_le, fun _ => 1, stronglyMeasurable_const, memLp_const 1⟩
  let H := intervalInputInClosure ℱ P (Finsupp.single q 1)
  refine ⟨H, ?_, ?_⟩
  · have h := intervalInputCombination_coeFn ℱ P (Finsupp.single q 1)
    simp only [intervalInputFunctionCombination, Finsupp.linearCombination_single, one_smul] at h
    exact h.trans (ae_of_all _ fun z => by rfl)
  · have h := intervalIntegralCombination_coeFn hB.toIsPreBrownianReal ℱ hind
      (Finsupp.single q 1)
    rw [show itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H =
      intervalIntegralCombination hB.toIsPreBrownianReal ℱ hind (Finsupp.single q 1)
      from itoTerminalIsometry_on_finite hB.toIsPreBrownianReal ℱ hBa hind _]
    simpa [intervalIntegralFunctionCombination, q] using h.symm

/-- Unit canonical local Itô integral, on one event for all times. -/
theorem besqZeroOrdinary_unit_localIto :
    ∀ᵐ ω ∂P, ∀ t,
      continuousLocalIto hB ℱ hBa hind (fun _ _ => 1)
        (fun _ => stronglyMeasurable_const) (ae_of_all _ fun _ => continuous_const) t ω =
          B t ω - B 0 ω := by
  have h := continuousLocalIto_prefix_bounded_agreement hB ℱ hBa hind
    (fun _ _ => 1) (fun _ => stronglyMeasurable_const)
    (ae_of_all _ fun _ => continuous_const)
    (fun _ _ => 1) (fun _ => stronglyMeasurable_const)
    (ae_of_all _ fun _ => continuous_const) 1 (ae_of_all _ fun _ _ => by norm_num)
    (fun t ω => B t ω - B 0 ω) (hB.cont.mono fun _ hc => hc.sub continuous_const)
    (besqZeroOrdinary_unit_terminal hB ℱ hBa hind)
  filter_upwards [h] with ω hh t
  exact hh t (fun _ _ => rfl) t le_rfl

/-- A reciprocal radius equation is an actual canonical Itô equation,
including its singular but integrable drift at the entrance time. -/
theorem besqZeroOrdinary_radius_equation {c : ℝ} {R : ℝ≥0 → Ω → ℝ}
    (hR : ∀ᵐ ω ∂P, InfiniteDyson.NonnegativeReciprocalPath c
      (fun t => B t ω) (fun t => R t ω)) (T : ℝ≥0) :
    (fun ω => R T ω - R 0 ω -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), c * (R r.toNNReal ω)⁻¹) =ᵐ[P]
    continuousLocalIto hB ℱ hBa hind (fun _ _ => 1)
      (fun _ => stronglyMeasurable_const) (ae_of_all _ fun _ => continuous_const) T := by
  filter_upwards [hR, besqZeroOrdinary_unit_localIto hB ℱ hBa hind,
    hB.eval_zero_ae_eq_zero] with ω hr hi hb
  have h0 : R 0 ω = 0 := hr.2.2.1
  rw [hi T, h0, hb]
  have he := (hr.2.2.2 T).2.1
  rw [intervalIntegral.integral_of_le T.coe_nonneg] at he
  rw [integral_const_mul]
  linarith only [he]

/-- Squaring the normalized radius produces the ordinary BESQ canonical
Itô equation with the literal diffusion coefficient `2 * sqrt Z`. -/
theorem besqZeroOrdinary_square_equation {c : ℝ} {R : ℝ≥0 → Ω → ℝ}
    (hRa : StronglyAdapted ℱ R)
    (hR : ∀ᵐ ω ∂P, InfiniteDyson.NonnegativeReciprocalPath c
      (fun t => B t ω) (fun t => R t ω)) :
    let Z := fun t ω => R t ω ^ 2
    let K := fun t ω => 2 * Real.sqrt (Z t ω)
    ∃ hKa : StronglyAdapted ℱ K,
    ∃ hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω),
      ∀ᵐ ω ∂P, ∀ T,
        Z T ω = (2*c+1)*(T:ℝ) +
          continuousLocalIto hB ℱ hBa hind K hKa hKc T ω := by
  dsimp only
  have hRc : ∀ᵐ ω ∂P, Continuous (fun t => R t ω) := hR.mono fun _ hr => hr.1
  have ha : ∀ᵐ ω ∂P, ∀ s t : ℝ,
      IntervalIntegrable (fun r : ℝ => c * (R r.toNNReal ω)⁻¹) volume s t := by
    filter_upwards [hR] with ω hr s t
    exact (besqZeroOrdinary_intervalIntegrable (f := fun t => (R t ω)⁻¹) (fun T => (hr.2.2.2 T).1) s t).const_mul c
  have hd : deriv (fun y : ℝ => y^2) = fun y => 2*y := by
    funext y
    simp
  have hdd : iteratedDeriv 2 (fun y : ℝ => y^2) = fun _ => 2 := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [hd]
    funext y
    simp
  obtain ⟨J,hJa,hJc,hJspec,hF⟩ := scalar_ito_C2_continuous hB ℱ hBa hind
    R (fun t ω => c * (R t ω)⁻¹) (fun _ _ => 1) hRa hRc ha
    (fun _ => stronglyMeasurable_const) (ae_of_all _ fun _ => continuous_const)
    (besqZeroOrdinary_radius_equation hB ℱ hBa hind hR)
    (fun y : ℝ => y^2) (by fun_prop)
  let K := fun t ω => 2 * Real.sqrt (R t ω ^ 2)
  have hKa : StronglyAdapted ℱ K := fun t =>
    stronglyMeasurable_const.mul (Real.continuous_sqrt.comp_stronglyMeasurable ((hRa t).pow 2))
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) :=
    hRc.mono fun _ hc => continuous_const.mul (Real.continuous_sqrt.comp (hc.pow 2))
  let W := fun t ω => deriv (fun y : ℝ => y^2) (R t ω) * (1:ℝ)
  have hWa : StronglyAdapted ℱ W := fun t => by
    dsimp only [W]
    rw [hd]
    simpa only [mul_one] using (hRa t).const_mul 2
  have hWc : ∀ᵐ ω ∂P, Continuous (fun t => W t ω) := by
    filter_upwards [hRc] with ω hc
    dsimp only [W]
    rw [hd]
    simpa only [mul_one] using hc.const_mul 2
  have hJcan := scalar_canonicalLocalItoSpec_eq hB ℱ hBa hind W J hWa hWc
    ⟨hJa,hJc,hJspec⟩
  have hWK : ∀ᵐ ω ∂P, ∀ t, W t ω = K t ω := by
    filter_upwards [hR] with ω hr t
    dsimp only [W,K]
    rw [hd]
    simp only [mul_one, Real.sqrt_sq (hr.2.1 t)]
  have hKI := MatrixBougerol.ContinuousLocalItoLocality.continuousLocalIto_indistinguishable
    hB ℱ hBa hind W K hWa hKa hWc hKc hWK
  refine ⟨hKa,hKc,?_⟩
  filter_upwards [hF,hJcan,hR,hKI] with ω hf hj hr hki T
  have he := hf T
  rw [hd,hdd] at he
  have h0 : R 0 ω = 0 := hr.2.2.1
  rw [h0] at he
  have hDrift : (∫ r in Ioc (0 : ℝ) (T : ℝ),
      (2 * R r.toNNReal ω) * (c * (R r.toNNReal ω)⁻¹)) = 2*c*(T:ℝ) := by
    calc
      _ = ∫ _r in Ioc (0 : ℝ) (T : ℝ), (2*c:ℝ) := by
        apply integral_congr_ae
        filter_upwards [(hr.2.2.2 T).2.2] with r hp
        field_simp [hp.ne']
      _ = _ := by simp; ring
  have hQuad : (1 / 2 : ℝ) * (∫ _r in Ioc (0 : ℝ) (T : ℝ), (2:ℝ) * 1^2) = T := by
    simp; ring
  rw [hDrift,hQuad] at he
  have hh := (hj T).trans (hki T)
  linarith only [he,hh]

end Brownian

/-- A genuine ordinary BESQ SDE from zero on the original filtered basis.
The stochastic integral is the actual canonical continuous local Itô integral. -/
structure BesqZeroOrdinarySDE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (δ : ℝ) where
  path : ℝ≥0 → Ω → ℝ
  adapted : StronglyAdapted ℱ path
  continuous : ∀ᵐ ω ∂P, Continuous (fun t => path t ω)
  initial : ∀ᵐ ω ∂P, path 0 ω = 0
  nonnegative : ∀ᵐ ω ∂P, ∀ t, 0 ≤ path t ω
  positive : ∀ᵐ ω ∂P, ∀ t, 0 < t → 0 < path t ω
  noise_adapted : StronglyAdapted ℱ (fun t ω => 2 * Real.sqrt (path t ω))
  noise_continuous : ∀ᵐ ω ∂P, Continuous (fun t => 2 * Real.sqrt (path t ω))
  equation : ∀ᵐ ω ∂P, ∀ T,
    path T ω = δ*(T:ℝ) + continuousLocalIto hB ℱ hBa hind
      (fun t ω => 2 * Real.sqrt (path t ω)) noise_adapted noise_continuous T ω

/-- At every real dimension at least two, the checked Bessel-gap entrance
produces an ordinary BESQ entrance with the standard normalized driver.
This conclusion supplies an SDE and support, without assuming a kernel law. -/
theorem exists_besqZeroOrdinarySDE_of_brownianFamily
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration InfiniteDyson.Time mΩ} {B : InfiniteDyson.Particles Ω}
    (hB : InfiniteDyson.BrownianFamily P ℱ B) (δ : ℝ) (hδ : 2 ≤ δ) (i : ℤ) :
    let D := fun t ω => (B (i+1) t ω - B i t ω) / Real.sqrt 2
    ∃ hD : IsBrownianReal D P,
    ∃ hDa : StronglyAdapted ℱ D,
    ∃ hDi : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => D t ω - D s ω) inferInstance) (ℱ s) P,
      Nonempty (BesqZeroOrdinarySDE P D hD ℱ hDa hDi δ) := by
  dsimp only
  obtain ⟨hD,hDa,hDi⟩ := hB.normalized_gap_driver_inputs i
  obtain ⟨R,hRa,hR⟩ := InfiniteDyson.exists_normalized_bessel_gap hB (δ-1) (by linarith) i
  obtain ⟨hKa,hKc,hZ⟩ := besqZeroOrdinary_square_equation hD ℱ hDa hDi hRa
    (hR.mono fun _ h => h.1)
  refine ⟨hD,hDa,hDi,⟨{
    path := fun t ω => R t ω ^ 2
    adapted := fun t => (hRa t).pow 2
    continuous := hR.mono fun _ h => h.1.1.pow 2
    initial := hR.mono fun ω h => by
      have h0 : R 0 ω = 0 := h.1.2.2.1
      simp [h0]
    nonnegative := ae_of_all _ fun _ _ => sq_nonneg _
    positive := hR.mono fun _ h t ht => sq_pos_of_pos (h.2 t ht)
    noise_adapted := hKa
    noise_continuous := hKc
    equation := ?_ }⟩⟩
  filter_upwards [hZ] with ω hh T
  convert hh T using 1; ring

end MatrixBMDrift
