module

public import MatrixBMDrift.AppendixAGlobalArbitraryUniquenessGlobal
public import InterlacingDiffusions.Analysis.ScalarLampertiInverse
public import InterlacingDiffusions.Analysis.ScalarDiffusionUnreflectedTransform
public import InterlacingDiffusions.Analysis.ScalarDiffusionCompactEscape
public import MatrixBMDrift.ReflectedItoCompatibility
public import MatrixBougerol.ContinuousLocalItoLocality

/-! Actual inverse Lamperti transport from a literal unit-noise equation.
Compact inverse tests are global C² functions; actual integral prefix locality
then removes the compact chart, without a state moment assumption. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open MatrixBougerol.ContinuousLocalItoLocality
namespace MatrixBMDrift

/-- The actual canonical integral of the unit integrand is the original
Brownian increment, by telescoping the literal uniform sums. -/
theorem appendix_continuousLocalIto_one_eq_increment
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Time → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration Time mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s≤t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P) (T : Time) :
    continuousLocalIto hB ℱ hBa hind (fun _ _ => (1:ℝ)) (fun _ => stronglyMeasurable_const)
      (ae_of_all _ fun _ => continuous_const) T=ᵐ[P] (fun ω => B T ω-B 0 ω) := by
  have h := MatrixBougerol.CanonicalItoLeftSum.continuousLocalIto_leftSum_tendstoInMeasure
    hB ℱ hBa hind (fun _ _ => (1:ℝ)) (fun _ => stronglyMeasurable_const)
      (ae_of_all _ fun _ => continuous_const) T
  have hs : MatrixBougerol.InitiallyKnownItoReversal.randomLeftSum B (fun _ _ => (1:ℝ)) T=
      fun (_ : ℕ) ω => B T ω-B 0 ω := by
    funext j ω
    simp only [MatrixBougerol.InitiallyKnownItoReversal.randomLeftSum,simpleItoSum,one_mul]
    rw [Finset.sum_range_sub (fun i => B (uniformItoTime T j i) ω),uniformItoTime_last,uniformItoTime_zero]
  rw [hs] at h
  apply tendstoInMeasure_ae_unique h
  apply tendstoInMeasure_of_tendsto_ae
  · intro _
    exact (((hBa T).mono (ℱ.le T)).sub ((hBa 0).mono (ℱ.le 0))).aestronglyMeasurable
  · exact ae_of_all _ fun _ => tendsto_const_nhds

/-- A coefficient continuous on the actual all-path carrier preserves
strong adaptation, even if its values off that carrier are arbitrary. -/
theorem appendix_stronglyAdapted_comp_on_carrier
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration Time mΩ)
    {Y : Time → Ω → ℝ} (hYa : StronglyAdapted ℱ Y)
    {I : Set ℝ} (hI : MeasurableSet I) {f : ℝ → ℝ} (hf : ContinuousOn f I)
    (hYI : ∀ ω t, Y t ω∈I) : StronglyAdapted ℱ (fun t ω => f (Y t ω)) := by
  classical
  intro t
  have he : (fun ω => f (Y t ω))=I.piecewise f 0 ∘ Y t := by
    funext ω
    simp only [Function.comp_apply,piecewise_eq_of_mem I f 0 (hYI ω t)]
  change StronglyMeasurable[ℱ t] (fun ω => f (Y t ω))
  rw [he]
  exact ((hf.measurable_piecewise continuousOn_const hI).comp (hYa t).measurable).stronglyMeasurable

/-- The inverse generator identity holds for any instantaneous physical
drift value, including the interacting drift of Appendix A. -/
theorem appendix_lampertiInverse_generator_value
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c y : ℝ} (hc : c∈I) (hy : y∈I) (d : ℝ) :
    deriv (scalarLampertiInverse a I c) (scalarLampertiPrimitive a c y) *
      (a y*deriv (deriv (scalarLampertiPrimitive a c)) y+
        d*deriv (scalarLampertiPrimitive a c) y)+
      (1/2:ℝ)*deriv (deriv (scalarLampertiInverse a I c)) (scalarLampertiPrimitive a c y)=d := by
  have hg := R.lampertiInverse_generator_image hc hy
  have hn := R.lampertiPrimitive_normalizes_noise hc hy
  rw [← (R.hasDerivAt_lampertiInverse_image hc hy).deriv] at hn
  unfold scalarDiffusionGenerator at hg
  linear_combination hg+(d-b y)*hn

/-- A global C² extension of the physical inverse recovers its value,
noise coefficient and generator on the whole chosen physical chart. -/
theorem appendix_lampertiInverse_extension_jets
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c l u : ℝ} (hc : c∈I) (hlu : l≤u) (hseg : Icc l u⊆I) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ ∀ y∈Icc l u,
      g (scalarLampertiPrimitive a c y)=y ∧
      deriv g (scalarLampertiPrimitive a c y)=Real.sqrt (2*a y) ∧
      ∀ d : ℝ, deriv g (scalarLampertiPrimitive a c y)*
        (a y*deriv (deriv (scalarLampertiPrimitive a c)) y+
          d*deriv (scalarLampertiPrimitive a c) y)+
        (1/2:ℝ)*iteratedDeriv 2 g (scalarLampertiPrimitive a c y)=d := by
  obtain ⟨g,hg,_,he⟩ := R.exists_lampertiInverse_C2_extension hc hlu hseg
  refine ⟨g,hg,fun y hy => ⟨?_,?_,?_⟩⟩
  · exact (he y hy).self_of_nhds.trans (R.lampertiInverse_lamperti hc (hseg hy))
  · exact (he y hy).deriv_eq.trans (R.hasDerivAt_lampertiInverse_image hc (hseg hy)).deriv
  · intro d
    rw [(he y hy).deriv_eq,iteratedDeriv_succ,iteratedDeriv_one,(he y hy).deriv.deriv_eq]
    exact appendix_lampertiInverse_generator_value R hc (hseg hy) d

/-- A literal unit-noise Lamperti identity recovers the original actual
continuous local Itô equation. Physical and normalized paths use the same
original Brownian motion and filtration throughout. -/
theorem appendix_inverseLamperti_scalar_equation
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Time → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration Time mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s≤t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c : ℝ} (hc : c∈I) (E : ScalarInteriorExhaustion I c)
    (Y d : Time → Ω → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (hYI : ∀ ω t, Y t ω∈I)
    (hdc : ∀ᵐ ω ∂P, Continuous (fun t => d t ω))
    (hEquation : ∀ᵐ ω ∂P, ∀ T,
      scalarLampertiPrimitive a c (Y T ω)-scalarLampertiPrimitive a c (Y 0 ω)-
        (∫ r in Ioc (0:ℝ) (T:ℝ), a (Y r.toNNReal ω)*
          deriv (deriv (scalarLampertiPrimitive a c)) (Y r.toNNReal ω)+
          d r.toNNReal ω*deriv (scalarLampertiPrimitive a c) (Y r.toNNReal ω))=
      B T ω-B 0 ω) :
    ∃ (hσa : StronglyAdapted ℱ (fun t ω => Real.sqrt (2*a (Y t ω))))
      (hσc : ∀ᵐ ω ∂P, Continuous (fun t => Real.sqrt (2*a (Y t ω)))),
      ∀ᵐ ω ∂P, ∀ T,
        Y T ω-Y 0 ω-(∫ r in Ioc (0:ℝ) (T:ℝ), d r.toNNReal ω)=
        continuousLocalIto hB ℱ hBa hind (fun t ω => Real.sqrt (2*a (Y t ω))) hσa hσc T ω := by
  let φ := scalarLampertiPrimitive a c
  let Z := fun t ω => φ (Y t ω)
  let A := fun t ω => a (Y t ω)*deriv (deriv φ) (Y t ω)+d t ω*deriv φ (Y t ω)
  have hφ := R.lampertiPrimitive_contDiffOn hc
  have hφd : ContDiffOn ℝ 1 (deriv φ) I := hφ.deriv_of_isOpen R.isOpen (by norm_num)
  have hφdd : ContinuousOn (deriv (deriv φ)) I := hφd.continuousOn_deriv_of_isOpen R.isOpen le_rfl
  have hZa : StronglyAdapted ℱ Z := appendix_stronglyAdapted_comp_on_carrier ℱ hYa
    R.isOpen.measurableSet hφ.continuousOn hYI
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) :=
    hYc.mono fun ω h => hφ.continuousOn.comp_continuous h (hYI ω)
  have hAc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω) := by
    filter_upwards [hYc,hdc] with ω hy hd
    exact ((R.diffusion.continuousOn.comp_continuous hy (hYI ω)).mul
      (hφdd.comp_continuous hy (hYI ω))).add
      (hd.mul (hφd.continuousOn.comp_continuous hy (hYI ω)))
  have hσ : ContinuousOn (fun z => Real.sqrt (2*a z)) I :=
    (continuousOn_const.mul R.diffusion.continuousOn).sqrt
  let hσa := appendix_stronglyAdapted_comp_on_carrier ℱ hYa R.isOpen.measurableSet hσ hYI
  let hσc : ∀ᵐ ω ∂P, Continuous (fun t => Real.sqrt (2*a (Y t ω))) :=
    hYc.mono fun ω h => hσ.comp_continuous h (hYI ω)
  have hZI (T : Time) : (fun ω => Z T ω-Z 0 ω-∫ r in Ioc (0:ℝ) (T:ℝ), A r.toNNReal ω)=ᵐ[P]
      continuousLocalIto hB ℱ hBa hind (fun _ _ => (1:ℝ)) (fun _ => stronglyMeasurable_const)
        (ae_of_all _ fun _ => continuous_const) T := by
    filter_upwards [hEquation,appendix_continuousLocalIto_one_eq_increment hB ℱ hBa hind T] with ω he hi
    exact (he T).trans hi.symm
  choose g hg hjets using fun k => appendix_lampertiInverse_extension_jets R hc
    ((E.lower_initial k).trans (E.upper_initial k)).le (E.inside k)
  have hIto (k : ℕ) := scalar_ito_C2_continuous hB ℱ hBa hind Z A (fun _ _ => (1:ℝ))
    hZa hZc (hAc.mono fun _ h s t => (h.comp continuous_real_toNNReal).intervalIntegrable s t)
    (fun _ => stronglyMeasurable_const) (ae_of_all _ fun _ => continuous_const) hZI (g k) (hg k)
  choose J hJa hJc hJspec hFormula using hIto
  have hgd (k : ℕ) : Continuous (deriv (g k)) :=
    (hg k).continuous_deriv (by norm_num)
  have hddg (k : ℕ) : Continuous (iteratedDeriv 2 (g k)) := (hg k).continuous_iteratedDeriv' 2
  let K := fun k t ω => deriv (g k) (Z t ω)
  have hKa (k) : StronglyAdapted ℱ (K k) := fun t => (hgd k).comp_stronglyMeasurable (hZa t)
  have hKc (k) : ∀ᵐ ω ∂P, Continuous (fun t => K k t ω) :=
    hZc.mono fun _ h => (hgd k).comp h
  have hCan (k) := scalar_canonicalLocalItoSpec_eq hB ℱ hBa hind (K k) (J k) (hKa k) (hKc k)
    (by simpa only [CanonicalLocalItoSpec,K,mul_one] using And.intro (hJa k) (And.intro (hJc k) (hJspec k)))
  have hLocal (k) := continuousLocalIto_prefix_locality hB ℱ hBa hind
    (K k) (fun t ω => Real.sqrt (2*a (Y t ω))) (hKa k) hσa (hKc k) hσc
  refine ⟨hσa,hσc,?_⟩
  filter_upwards [hYc,hZc,hAc,hdc,ae_all_iff.mpr hFormula,
    ae_all_iff.mpr hCan,ae_all_iff.mpr hLocal] with ω hy hz ha hd hF hC hL T
  obtain ⟨k,hk⟩ := E.eventually_contains_compact (isCompact_Icc.image hy)
    (show (fun t => Y t ω) '' Icc (0:Time) T ⊆ I from by rintro _ ⟨t,_,rfl⟩; exact hYI ω t)
  have hRange (s : Time) (hs : s≤T) : Y s ω∈Icc (E.lower k) (E.upper k) :=
    Ioo_subset_Icc_self (hk k le_rfl ⟨s,⟨bot_le,hs⟩,rfl⟩)
  have hK (s : Time) (hs : s≤T) : K k s ω=Real.sqrt (2*a (Y s ω)) :=
    (hjets k (Y s ω) (hRange s hs)).2.1
  have hJ := (hC k T).trans (hL k T hK T le_rfl)
  have he := hF k T
  rw [(hjets k (Y T ω) (hRange T le_rfl)).1,
    (hjets k (Y 0 ω) (hRange 0 bot_le)).1,hJ] at he
  simp only [mul_one,one_pow] at he
  have hint : (∫ r in Ioc (0:ℝ) (T:ℝ), deriv (g k) (Z r.toNNReal ω)*A r.toNNReal ω)+
      (1/2:ℝ)*(∫ r in Ioc (0:ℝ) (T:ℝ), iteratedDeriv 2 (g k) (Z r.toNNReal ω))=
      ∫ r in Ioc (0:ℝ) (T:ℝ), d r.toNNReal ω := by
    rw [← integral_const_mul,← integral_add]
    · apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      exact (hjets k (Y r.toNNReal ω) (hRange _ (Real.toNNReal_le_iff_le_coe.mpr hr.2))).2.2 _
    · exact ((((hgd k).comp hz).mul ha).comp continuous_real_toNNReal).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · exact ((continuous_const.mul ((hddg k).comp hz)).comp continuous_real_toNNReal).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  linarith only [he,hint]

end MatrixBMDrift
