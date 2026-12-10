module
public import MatrixBMDrift.WideBesqAlmostSureSpeedNoise
public import MatrixBMDrift.BesqInteriorConstruction

/-! # Continuous-time speed from the actual scalar Ito equation -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open LaguerreGeneral.Internal MatrixBougerol.ContinuousPredictableL2
open InterlacingDiffusions InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- The literal wide-BESQ drift primitive is monotone along every continuous
nonnegative path. -/
theorem wideBesq_speed_driftPrimitive_monotone {ν rate : ℝ}
    (hν : 0≤ν) (hr : 0≤rate) {X : Time → ℝ} (hXc : Continuous X)
    (hXpos : ∀ t, 0<X t) :
    Monotone (fun t : Time => ∫ r in (0 : ℝ)..(t : ℝ),
      wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν rate) (X r.toNNReal)) := by
  let b := wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν rate)
  have hc : Continuous (fun r : ℝ => b (X r.toNNReal)) :=
    ((wideBesq_regularOn hν hr).drift.comp_continuous hXc (fun t => hXpos t)).comp continuous_real_toNNReal
  intro s t hst
  apply intervalIntegral.integral_mono_interval le_rfl (NNReal.coe_nonneg s) (show (s : ℝ)≤t from hst)
  · exact ae_of_all _ (fun r => wideBesq_speed_drift_nonneg hν hr (hXpos r.toNNReal).le)
  · exact hc.intervalIntegrable _ _

/-- This receiving theorem uses the actual canonical Ito equation, the exact
wide-BESQ Markov law and integer speed. Its conclusion is the full continuous
time Eq. (16); the monotone drift removes the need for unit-interval estimates. -/
theorem wideBesq_continuous_quadratic_speed_of_canonical_equation
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Time → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration Time mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s≤t → Indep
      (MeasurableSpace.comap (fun w => B t w-B s w) inferInstance) (ℱ s) P)
    {ν rate x : ℝ} (hν : 0≤ν) (hr : 0≤rate) (hx : 0≤x)
    (X : Time → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ w ∂P, Continuous (fun t => X t w))
    (hXpos : ∀ᵐ w ∂P, ∀ t, 0<X t w)
    (hMarkov : HasMarkovLaw P X (wideBesqMarkovSemigroup ν rate hν hr))
    (hstart : ∀ᵐ w ∂P, X 0 w=x)
    (hInteger : ∀ᵐ w ∂P, Tendsto (fun n : ℕ => X (n : Time) w/(n : ℝ)^2) atTop (𝓝 (2*rate))) :
    let K := fun t w => Real.sqrt (4*X t w)
    let hKa : StronglyAdapted ℱ K := fun t =>
      Real.continuous_sqrt.comp_stronglyMeasurable ((hXa t).const_mul 4)
    let hKc : ∀ᵐ w ∂P, Continuous (fun t => K t w) :=
      hXc.mono fun _ hc => Real.continuous_sqrt.comp (continuous_const.mul hc)
    (∀ᵐ w ∂P, ∀ t, X t w=X 0 w+continuousLocalIto hB ℱ hBa hind K hKa hKc t w+
      ∫ r in (0 : ℝ)..(t : ℝ), wideDrift (fun z => 2*z) (fun _ => 2*(ν+1))
        (besselPhi ν rate) (X r.toNNReal w)) →
    ∀ᵐ w ∂P, Tendsto (fun t : Time => X t w/(t : ℝ)^2) atTop (𝓝 (2*rate)) := by
  dsimp only
  intro hIto
  obtain ⟨C,hC,hmean⟩ := hMarkov.wideBesq_speed_first_moment_envelope hν hr hx hstart
  have hNoise := wideBesq_canonical_noise_subquadratic hB ℱ hBa hind X hXa hXc
    (hXpos.mono fun w hw t => (hw t).le) (fun t => (hmean t).1) C hC (fun t => (hmean t).2)
  filter_upwards [hNoise,hXc,hXpos,hIto,hInteger] with w hN hc hp hI hNat
  apply wideBesq_quadratic_speed_of_monotone_remainder (M := fun t =>
    continuousLocalIto hB ℱ hBa hind (fun t w => Real.sqrt (4*X t w))
      (fun t => Real.continuous_sqrt.comp_stronglyMeasurable ((hXa t).const_mul 4))
      (hXc.mono fun _ hc => Real.continuous_sqrt.comp (continuous_const.mul hc)) t w) _ hN hNat
  have hmono := wideBesq_speed_driftPrimitive_monotone hν hr hc hp
  intro s t hst
  have hi := hmono hst
  dsimp only at hi ⊢
  linarith only [hI s,hI t,hi]

end MatrixBMDrift
