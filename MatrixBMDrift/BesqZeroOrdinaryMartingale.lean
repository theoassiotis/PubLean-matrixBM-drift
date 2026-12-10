module

public import MatrixBMDrift.BesqZeroOrdinary
public import MatrixBMDrift.BesqCanonicalPath
public import MatrixBougerol.ContinuousPredictableL2
import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open LaguerreGeneral.Internal
open MatrixBougerol.ContinuousPredictableL2

namespace MatrixBMDrift
namespace BesqZeroOrdinarySDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {δ : ℝ} (S : BesqZeroOrdinarySDE P B hB ℱ hBa hind δ)

/-- Every compact C² test of the actual zero BESQ SDE has the exact generator
compensator martingale in the original Brownian filtration. -/
theorem test_martingale {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hK : HasCompactSupport f) :
    (∀ t, Integrable (interiorTestCompensator (fun y => 2*y) (fun _ => δ) f S.path t) P) ∧
    ∀ s t A, s ≤ t → MeasurableSet[ℱ s] A →
      (∫ ω in A, interiorTestCompensator (fun y => 2*y) (fun _ => δ) f S.path t ω ∂P) =
        ∫ ω in A, interiorTestCompensator (fun y => 2*y) (fun _ => δ) f S.path s ω ∂P := by
  have hdf : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hdd : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv' 2
  have hXI (T : ℝ≥0) : (fun ω => S.path T ω - S.path 0 ω -
      ∫ _r in Ioc (0:ℝ) (T:ℝ), δ) =ᵐ[P]
      continuousLocalIto hB ℱ hBa hind (fun t ω => 2 * Real.sqrt (S.path t ω))
        S.noise_adapted S.noise_continuous T := by
    filter_upwards [S.equation,S.initial] with ω he hi
    rw [hi]
    have hh := he T
    simp
    linarith only [hh]
  obtain ⟨J,hJa,hJc,hJspec,hF⟩ := scalar_ito_C2_continuous hB ℱ hBa hind S.path
    (fun _ _ => δ) (fun t ω => 2*Real.sqrt (S.path t ω)) S.adapted S.continuous
    (ae_of_all _ fun _ s t => intervalIntegrable_const)
    S.noise_adapted S.noise_continuous hXI f hf
  let W := fun t ω => deriv f (S.path t ω) * (2*Real.sqrt (S.path t ω))
  have hWa : StronglyAdapted ℱ W := fun t => (hdf.comp_stronglyMeasurable (S.adapted t)).mul (S.noise_adapted t)
  have hWc : ∀ᵐ ω ∂P, Continuous (fun t => W t ω) := by
    filter_upwards [S.continuous,S.noise_continuous] with ω hc hn
    exact (hdf.comp hc).mul hn
  have hJcan := scalar_canonicalLocalItoSpec_eq hB ℱ hBa hind W J hWa hWc ⟨hJa,hJc,hJspec⟩
  have hWcompact : HasCompactSupport (fun y => deriv f y * (2*Real.sqrt y)) := hK.deriv.mul_right
  obtain ⟨C,hC⟩ := ScalarStartLaw.exists_nnreal_bound_of_compactSupport
    (hdf.mul (continuous_const.mul Real.continuous_sqrt)) hWcompact
  have hMm := continuousLocalIto_martingale_of_memLp hB ℱ hBa hind W hWa hWc
    (fun T => horizonIntegrand_memLp_two ℱ W hWa hWc C T (ae_of_all _ fun _ t => hC _))
  have hMatch : ∀ᵐ ω ∂P, ∀ T,
      interiorTestCompensator (fun y => 2*y) (fun _ => δ) f S.path T ω =
        continuousLocalIto hB ℱ hBa hind W hWa hWc T ω := by
    filter_upwards [hF,hJcan,S.continuous,S.nonnegative,S.noise_continuous] with ω hf hj hc hn hnc T
    have hd : IntegrableOn (fun r : ℝ => deriv f (S.path r.toNNReal ω) * δ) (Ioc 0 (T:ℝ)) :=
      (((hdf.comp hc).mul continuous_const).comp continuous_real_toNNReal).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hq : IntegrableOn (fun r : ℝ => iteratedDeriv 2 f (S.path r.toNNReal ω) *
        (2*Real.sqrt (S.path r.toNNReal ω))^2) (Ioc 0 (T:ℝ)) :=
      (((hdd.comp hc).mul (hnc.pow 2)).comp continuous_real_toNNReal).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hgen : (∫ r in Ioc (0:ℝ) (T:ℝ),
        scalarDiffusionGenerator (fun y => 2*y) (fun _ => δ) f (S.path r.toNNReal ω)) =
      (∫ r in Ioc (0:ℝ) (T:ℝ), deriv f (S.path r.toNNReal ω) * δ) +
        (1/2:ℝ) * ∫ r in Ioc (0:ℝ) (T:ℝ), iteratedDeriv 2 f (S.path r.toNNReal ω) *
          (2*Real.sqrt (S.path r.toNNReal ω))^2 := by
      rw [← integral_const_mul]
      have hsum := integral_add hd (hq.const_mul (1/2:ℝ))
      rw [← hsum]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r _
      rw [← diffusionGenerator_eq_scalarGenerator]
      dsimp only [diffusionGenerator]
      rw [mul_pow,Real.sq_sqrt (hn _)]
      ring
    have hh := hf T
    rw [hj T] at hh
    dsimp only [interiorTestCompensator]
    rw [hgen]
    linarith only [hh]
  refine ⟨fun t => hMm.integrable t |>.congr (hMatch.mono fun _ hh => (hh t).symm),?_⟩
  intro s t A hst hA
  rw [integral_congr_ae (ae_restrict_of_ae (hMatch.mono fun _ hh => hh t)),
    integral_congr_ae (ae_restrict_of_ae (hMatch.mono fun _ hh => hh s))]
  exact (hMm.setIntegral_eq hst hA).symm

/-- Canonical-path transfer of the actual zero-entrance generator problem. -/
theorem solvesDiffusionMartingaleProblem_canonical
    (V : Ω → RealPath) (hm : Measurable V)
    (heq : ∀ᵐ ω ∂P, ∀ t, (V ω).val t = S.path t ω) :
    SolvesDiffusionMartingaleProblem (Ioi 0) (fun y => 2*y) (fun _ => δ) (P.map V) := by
  intro f hf hK hKI
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by simp)
  have hSrc := S.test_martingale hf2 hK
  have hG : Continuous (diffusionGenerator (fun y => 2*y) (fun _ => δ) f) := by
    change Continuous (fun y => (2*y) * iteratedDeriv 2 f y + δ * deriv f y)
    exact ((continuous_const.mul continuous_id).mul (hf2.continuous_iteratedDeriv' 2)).add
      (continuous_const.mul (hf.continuous_deriv (by simp)))
  have hM (t : Time) : StronglyMeasurable (diffusionTestCompensator (fun y => 2*y) (fun _ => δ) f t) :=
    (stronglyMeasurable_diffusionTestCompensator (fun y => 2*y) (fun _ => δ) f hf.continuous hG t).mono (diffusionPathHistory.le t)
  have hMatch (t : Time) : (fun ω => diffusionTestCompensator (fun y => 2*y) (fun _ => δ) f t (V ω)) =ᵐ[P]
      interiorTestCompensator (fun y => 2*y) (fun _ => δ) f S.path t := by
    filter_upwards [heq] with ω hh
    dsimp only [diffusionTestCompensator,interiorTestCompensator]
    rw [hh t,hh 0,intervalIntegral.integral_of_le t.coe_nonneg,diffusionGenerator_eq_scalarGenerator]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro q _
    dsimp only
    rw [hh q.toNNReal]
  refine ⟨?_,?_⟩
  · intro t
    apply (integrable_map_measure (hM t).aestronglyMeasurable hm.aemeasurable).mpr
    exact (hSrc.1 t).congr (hMatch t).symm
  · intro s t A hst hA
    have hEval (r : Time) : Measurable (fun w : RealPath => w.val r) :=
      (measurable_pi_apply r).comp measurable_subtype_coe
    have hAm : MeasurableSet A := naturalPast_le _ hEval s _ hA
    rw [naturalPast_eq_comap_restriction] at hA
    obtain ⟨U,hU,rfl⟩ := hA
    let AX := (fun ω (r : Iic s) => S.path r ω) ⁻¹' U
    have hAX : MeasurableSet[ℱ s] AX := by
      let : MeasurableSpace Ω := ℱ s
      apply (Measurable.of_eval (fun r : Iic s => ?_)) hU
      exact (S.adapted r.1).measurable.mono (ℱ.mono r.2) le_rfl
    have hAA : V ⁻¹' ((fun w : RealPath => fun r : Iic s => w.val r) ⁻¹' U) =ᵐ[P] AX := by
      filter_upwards [heq] with ω hh
      have he : (fun r : Iic s => (V ω).val r) = fun r : Iic s => S.path r ω := funext fun r => hh r
      change ((fun r : Iic s => (V ω).val r) ∈ U) = ((fun r : Iic s => S.path r ω) ∈ U)
      rw [he]
    have hTr (v : Time) : (∫ w in (fun w : RealPath => fun r : Iic s => w.val r) ⁻¹' U,
        diffusionTestCompensator (fun y => 2*y) (fun _ => δ) f v w ∂P.map V) =
        ∫ ω in AX, interiorTestCompensator (fun y => 2*y) (fun _ => δ) f S.path v ω ∂P := by
      rw [Measure.restrict_map hm hAm, integral_map hm.aemeasurable (hM v).aestronglyMeasurable,
        Measure.restrict_congr_set hAA]
      exact integral_congr_ae (ae_restrict_of_ae (hMatch v))
    change (∫ w in _, diffusionTestCompensator (fun y => 2*y) (fun _ => δ) f t w ∂_) =
      ∫ w in _, diffusionTestCompensator (fun y => 2*y) (fun _ => δ) f s w ∂_
    rw [hTr t,hTr s]
    exact hSrc.2 s t AX hst hAX

end BesqZeroOrdinarySDE
end MatrixBMDrift
