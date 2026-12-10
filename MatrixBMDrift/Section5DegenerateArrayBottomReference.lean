module

public import MatrixBMDrift.Section5DegenerateArrayBottomKernel
public import MatrixBMDrift.Section4GeneralStrongBottom

/-! The actual random scalar bottom on any original Brownian basis has
the fixed unperturbed native semigroup. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
namespace MatrixBMDrift

theorem degenerateArray_bottomReference_hasMarkovLawIn
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Time → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration Time mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    {a b : ℝ → ℝ} {E : ScalarInteriorExhaustion (Ioi 0) (1 : ℝ)}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    {ξ : Ω → Ioi (0 : ℝ)} (U : RandomInitialBottomLifetime F R ξ)
    (hOne : ∀ t x, F.interiorTransition R t x univ = 1) :
    HasMarkovLawIn P (fun t ω (_ : Fin 1) => U.path t ω)
      (degenerateArrayPrimalSemigroup R hE 0) (fun s => ℱ s) := by
  let e (z : Ioi (0 : ℝ)) : Row 1 := fun _ => z.val
  have he : Measurable e := Measurable.of_eval fun _ => measurable_subtype_coe
  have hK (t : Time) (x : Ioi (0 : ℝ)) :
      (degenerateArrayPrimalSemigroup R hE 0).kernel t (e x) =
        (F.interiorTransition R t x).map e := by
    rw [degeneratePrimalFamily_interiorTransition_eq hB ℱ hBa hind F R hNull t]
    exact degenerateArrayPrimalSemigroup_scalar R hE t x
  let z₀ : Ioi (0 : ℝ) := ⟨1,zero_lt_one⟩
  let Y (t : Time) (ω : Ω) : Row 1 := fun _ => U.path t ω
  have hYm (t : Time) : Measurable (Y t) :=
    Measurable.of_eval fun _ => ((U.adapted t).mono (ℱ.le t)).measurable
  have hOm (t : Time) : Measurable (U.observation z₀ t) :=
    ((U.observation_adapted z₀ t).mono (ℱ.le t)).measurable
  have hEq (t : Time) : e ∘ U.observation z₀ t =ᵐ[P] Y t :=
    (U.ae_observation_coe z₀ hOne).mono fun ω h => funext fun _ => h t
  refine ⟨inferInstance,hYm,?_⟩
  intro s t A D hA hD
  have hA' : MeasurableSet A := (ℱ.le s) A hA
  have hr := congrArg (Measure.map e) (U.observation_restart z₀ hOne s t hA)
  rw [Measure.map_map he (hOm (s+t)),Measure.map_comp _ _ he] at hr
  have hQ : (F.interiorTransition R t).map e ∘ₘ (P.restrict A).map (U.observation z₀ s) =
      (degenerateArrayPrimalSemigroup R hE 0).kernel t ∘ₘ (P.restrict A).map (e ∘ U.observation z₀ s) := by
    rw [← Measure.map_map he (hOm s),Measure.bind_map he.aemeasurable (Kernel.aemeasurable _)]
    apply Measure.bind_congr_right
    exact ae_of_all _ fun x => (Kernel.map_apply _ he x).trans (hK t x).symm
  rw [hQ,Measure.map_congr (ae_restrict_of_ae (hEq (s+t))),
    Measure.map_congr (ae_restrict_of_ae (hEq s))] at hr
  have h := congrArg (fun μ : Measure (Row 1) => μ D) hr
  rw [Measure.map_apply (hYm (s+t)) hD,Measure.restrict_apply ((hYm (s+t)) hD),
    Measure.bind_apply hD (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hD) (hYm s)] at h
  simpa only [inter_comm] using h

end MatrixBMDrift
