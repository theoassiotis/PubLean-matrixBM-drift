module
public import MatrixBMDrift.Section5BesqArrayOriginPushGibbs

/-! Expected actual individual push mass from bracket-weighted curvature.
This estimates a separate push, not its signed difference from another push. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.LinearTraceOccupation
namespace MatrixBMDrift

/-- Fatou and the actual cumulative curvature/Stieltjes transfer preserve a
uniform expected weighted-curvature bound as a bound on the literal push.
The weight can be a genuine continuous compact spatial cutoff. -/
theorem weighted_push_expectation_of_curvature_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (Z Q L : Time → Ω → ℝ) (K : Ω → StieltjesFunction Time) (T : Time)
    (hZm : ∀ t, AEStronglyMeasurable (Z t) P)
    (hQm : ∀ t, AEStronglyMeasurable (Q t) P)
    (hLm : ∀ t, AEStronglyMeasurable (L t) P)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hQc : ∀ᵐ ω ∂P, Continuous (fun t => Q t ω))
    (hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω))
    (hQpos : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Q t ω)
    (hcurv : ∀ t, TendstoInMeasure P
      (fun m : ℕ => fun ω => (1/2:ℝ)*curvatureIntegral Z Q (fun _ => t) (1/(m+1:ℝ)) ω)
      atTop (fun ω => K ω t))
    (C : ℝ≥0∞)
    (hbound : ∀ m : ℕ, (∫⁻ ω, ENNReal.ofReal ((1/2:ℝ)*∫ r in Ioc (0:ℝ) (T:ℝ),
      softAbsoluteCurvature (1/(m+1:ℝ)) (Z r.toNNReal ω)*Q r.toNNReal ω*L r.toNNReal ω) ∂P) ≤ C) :
    (∫⁻ ω, ENNReal.ofReal (∫ t in Icc 0 T, L t ω ∂(K ω).measure) ∂P) ≤ C := by
  let ε := fun m : ℕ => 1/(m+1:ℝ)
  have hε (m : ℕ) : 0 < ε m := by dsimp [ε]; positivity
  let k := fun m => actualCurvaturePrimitive Z Q (ε m) (hε m)
  have hkm (m : ℕ) (t : Time) : AEStronglyMeasurable (fun ω => k m ω t) P :=
    actualCurvaturePrimitive_aestronglyMeasurable P Z Q (ε m) (hε m) hZm hQm hZc hQc hQpos t
  have hkc (m : ℕ) : ∀ᵐ ω ∂P, Continuous (k m ω) :=
    ae_of_all _ (fun ω => actualCurvaturePrimitive_continuous Z Q (ε m) (hε m) ω)
  have hc (t : Time) : TendstoInMeasure P (fun m ω => k m ω t) atTop (fun ω => K ω t) := by
    apply (hcurv t).congr_left
    intro m
    filter_upwards [hZc,hQc,hQpos] with ω hz hq hp
    exact (actualCurvaturePrimitive_apply Z Q (ε m) (hε m) ω hz hq hp t).symm
  have hm (m : ℕ) : AEStronglyMeasurable
      (fun ω => ∫ t in Icc 0 T, L t ω ∂(k m ω).measure) P :=
    stieltjesIntegral_aestronglyMeasurable P (k m) (fun ω t => L t ω) T (hkm m) hLm (hkc m)
      (hLc.mono fun _ h => h.continuousOn)
  have hconv := stieltjesIntegral_tendstoInMeasure_of_cumulative P k K (fun ω t => L t ω) T
    (hLc.mono fun _ h => h.continuousOn) (fun _ _ => hc _) (hc T) hm
  apply lintegral_ofReal_le_of_tendstoInMeasure P hm hconv
  intro m
  apply le_trans _ (hbound m)
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [hZc,hQc,hQpos,hLc] with ω hz hq hp hl
  exact congrArg ENNReal.ofReal (actualCurvaturePrimitive_integral Z Q (ε m) (hε m) ω
    hz hq hp (fun t => L t ω) hl T)

end MatrixBMDrift
