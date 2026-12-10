module
public import MatrixBMDrift.WideBesqAlmostSureSpeedInterpolation
public import MatrixBMDrift.WideBesqAlmostSureSpeedMoment
public import MatrixBougerol.L2FiniteDriverPicardStep

/-! # Almost-sure subquadratic growth of the actual BESQ noise

Quadratic first-moment growth gives cubic energy for the genuine canonical Ito
integral with coefficient sqrt(4X), hence an all-continuous-time strong law.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open LaguerreGeneral.Internal MatrixBougerol.ContinuousPredictableL2
open MatrixBougerol.L2FiniteDriverPicardStep
namespace MatrixBMDrift

/-- No unbounded-test martingale is assumed: this is the actual canonical Ito
integral, with its true martingale and energy supplied by the pinned L² theory. -/
theorem wideBesq_canonical_noise_subquadratic
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Time → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration Time mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s≤t → Indep
      (MeasurableSpace.comap (fun w => B t w-B s w) inferInstance) (ℱ s) P)
    (X : Time → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ w ∂P, Continuous (fun t => X t w))
    (hXpos : ∀ᵐ w ∂P, ∀ t, 0≤X t w)
    (hInt : ∀ t, Integrable (X t) P) (C : ℝ) (hC : 0≤C)
    (hmean : ∀ t, (∫ w, X t w ∂P)≤C*(1+(t : ℝ))^2) :
    let K := fun t w => Real.sqrt (4*X t w)
    let hKa : StronglyAdapted ℱ K := fun t =>
      Real.continuous_sqrt.comp_stronglyMeasurable ((hXa t).const_mul 4)
    let hKc : ∀ᵐ w ∂P, Continuous (fun t => K t w) :=
      hXc.mono fun _ hc => Real.continuous_sqrt.comp (continuous_const.mul hc)
    ∀ᵐ w ∂P, Tendsto (fun t : Time => continuousLocalIto hB ℱ hBa hind K hKa hKc t w/(t : ℝ)^2)
      atTop (𝓝 0) := by
  dsimp only
  let K := fun t w => Real.sqrt (4*X t w)
  have hKa : StronglyAdapted ℱ K := fun t =>
    Real.continuous_sqrt.comp_stronglyMeasurable ((hXa t).const_mul 4)
  have hKc : ∀ᵐ w ∂P, Continuous (fun t => K t w) :=
    hXc.mono fun _ hc => Real.continuous_sqrt.comp (continuous_const.mul hc)
  have hsq (t : Time) : (fun w => K t w^2)=ᵐ[P] (fun w => 4*X t w) :=
    hXpos.mono fun w hw => Real.sq_sqrt (mul_nonneg (by norm_num) (hw t))
  have hK2 (t : Time) : MemLp (K t) 2 P := by
    apply (memLp_two_iff_integrable_sq ((hKa t).mono (ℱ.le t)).aestronglyMeasurable).mpr
    exact ((hInt t).const_mul 4).congr (hsq t).symm
  have henergy (T : Time) := horizon_memLp_and_energy ℱ K hKa hKc hK2 T
    ⟨4*C*(1+(T : ℝ))^2,by positivity⟩ (by
      intro t ht
      rw [integral_congr_ae (hsq t),integral_const_mul]
      have h := mul_le_mul_of_nonneg_left (hmean t) (by norm_num : (0 : ℝ)≤4)
      have ht' : (t : ℝ)≤T := ht
      apply h.trans
      change 4*(C*(1+(t : ℝ))^2)≤4*C*(1+(T : ℝ))^2
      have hs : (1+(t : ℝ))^2≤(1+(T : ℝ))^2 := by gcongr
      nlinarith [mul_le_mul_of_nonneg_left hs (show 0≤4*C by positivity)])
  let M := continuousLocalIto hB ℱ hBa hind K hKa hKc
  have hM : Martingale M ℱ P := continuousLocalIto_martingale_of_memLp hB ℱ hBa hind K hKa hKc (fun T => (henergy T).1)
  have hMc := (continuousLocalIto_spec hB ℱ hBa hind K hKa hKc).2.1
  have hM2 T := continuousLocalIto_memLp_of_memLp hB ℱ hBa hind K hKa hKc T (henergy T).1
  apply wideBesq_martingale_subquadratic_of_cubic_second_moment ℱ M hM hMc hM2 (4*C) (by positivity)
  intro T
  rw [continuousLocalIto_energy_of_memLp hB ℱ hBa hind K hKa hKc T (henergy T).1]
  apply (henergy T).2.trans
  change (4*C*(1+(T : ℝ))^2)*(T : ℝ)≤(4*C)*(1+(T : ℝ))^3
  nlinarith [mul_nonneg (mul_nonneg (show 0≤4*C by positivity) (sq_nonneg (1+(T : ℝ)))) (show 0≤(1 : ℝ) by norm_num)]

end MatrixBMDrift
