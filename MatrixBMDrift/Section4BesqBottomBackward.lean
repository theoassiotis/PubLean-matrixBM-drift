module

public import MatrixBMDrift.Section4BesqBottomIto
public import MatrixBMDrift.WideBesqBackwardLaplace
public import InterlacingDiffusions.Stochastic.TimeDependentItoC12Canonical
public import InterlacingDiffusions.Stochastic.StoppedConditionalMean
public import InterlacingDiffusions.Analysis.ScalarDiffusionCompactEscape

/-! Backward tests on an arbitrary supplied scalar Brownian basis. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Stochastic

namespace MatrixBMDrift

def section4ScalarC12Noise {Ω : Type*} {F : ℝ → (Unit → ℝ) → ℝ}
    (J : Analysis.C12Jets F) (σ : ℝ → ℝ) (X : Time → Ω → ℝ)
    (t : Time) (ω : Ω) : ℝ :=
  J.partial () t (fun _ => X t ω) * σ (X t ω)

theorem section4ScalarC12Noise_adapted
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (ℱ : Filtration Time mΩ)
    {F : ℝ → (Unit → ℝ) → ℝ} (J : Analysis.C12Jets F)
    {σ : ℝ → ℝ} (hσ : Continuous σ) (X : Time → Ω → ℝ)
    (hXa : StronglyAdapted ℱ X) : StronglyAdapted ℱ (section4ScalarC12Noise J σ X) := by
  intro t
  exact ((J.continuous_partial ()).comp_stronglyMeasurable
    (stronglyMeasurable_const.prodMk ((continuous_pi fun _ : Unit =>
      (continuous_id : Continuous (fun z : ℝ => z))).comp_stronglyMeasurable (hXa t)))).mul
      (hσ.comp_stronglyMeasurable (hXa t))

theorem section4ScalarC12Noise_continuous
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : ℝ → (Unit → ℝ) → ℝ} (J : Analysis.C12Jets F)
    {σ : ℝ → ℝ} (hσ : Continuous σ) (X : Time → Ω → ℝ)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => section4ScalarC12Noise J σ X t ω) := by
  filter_upwards [hXc] with ω hc
  exact ((J.continuous_partial ()).comp (NNReal.continuous_coe.prodMk
    (continuous_pi fun _ => hc))).mul (hσ.comp hc)

/-- The genuine C¹,² Itô formula for the original supplied scalar path.
Its initial value is allowed to be random and need not have moments. -/
theorem section4_scalar_c12_ito
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X B : Time → Ω → ℝ} {b σ : ℝ → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration Time mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (hσ : Continuous σ)
    (hbc : ∀ᵐ ω ∂P, Continuous (fun t => b (X t ω)))
    (hXI : ∀ᵐ ω ∂P, ∀ t,
      X t ω = X 0 ω + (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω)) +
        continuousLocalIto hB ℱ hBa hind (fun s ω => σ (X s ω))
          (fun s => hσ.comp_stronglyMeasurable (hXa s))
          (hXc.mono fun _ hc => hσ.comp hc) t ω)
    {F : ℝ → (Unit → ℝ) → ℝ} (J : Analysis.C12Jets F)
    (C₁ C₂ : ℝ≥0) (hb₁ : ∀ t x, ‖J.partial () t x‖ ≤ (C₁ : ℝ))
    (hb₂ : ∀ t x, ‖J.secondPartial () () t x‖ ≤ (C₂ : ℝ)) :
    ∀ᵐ ω ∂P, ∀ T : Time,
      F T (fun _ => X T ω)-F 0 (fun _ => X 0 ω) =
        continuousLocalIto hB ℱ hBa hind (section4ScalarC12Noise J σ X)
          (section4ScalarC12Noise_adapted ℱ J hσ X hXa)
          (section4ScalarC12Noise_continuous J hσ X hXc) T ω +
        (∫ r in Ioc (0 : ℝ) (T : ℝ),
          J.time r.toNNReal (fun _ => X r.toNNReal ω) +
          J.partial () r.toNNReal (fun _ => X r.toNNReal ω) * b (X r.toNNReal ω) +
          (1/2:ℝ) * J.secondPartial () () r.toNNReal (fun _ => X r.toNNReal ω) * σ (X r.toNNReal ω)^2) := by
  let V := fun t ω (_ : Unit) => X t ω
  let K := fun t ω (_ : Unit) => σ (X t ω)
  let D := fun t ω (_ : Unit) => b (X t ω)
  have hVa : StronglyAdapted ℱ V := fun t =>
    (continuous_pi fun _ : Unit => (continuous_id : Continuous (fun z : ℝ => z))).comp_stronglyMeasurable (hXa t)
  have hVc : ∀ᵐ ω ∂P, Continuous (fun t => V t ω) := hXc.mono fun _ hc => continuous_pi fun _ => hc
  have hKa : ∀ i : Unit, StronglyAdapted ℱ (fun t ω => K t ω i) :=
    fun _ t => hσ.comp_stronglyMeasurable (hXa t)
  have hKc : ∀ i : Unit, ∀ᵐ ω ∂P, Continuous (fun t => K t ω i) :=
    fun _ => hXc.mono fun _ hc => hσ.comp hc
  have hd : ∀ i : Unit, ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => D r.toNNReal ω i) volume s t :=
    fun _ => hbc.mono fun _ hc s t => (hc.comp continuous_real_toNNReal).intervalIntegrable s t
  have he (i : Unit) (T : Time) :
      (fun ω => V T ω i-V 0 ω i-(∫ r in Ioc (0 : ℝ) (T : ℝ), D r.toNNReal ω i)-
        ((0 : StieltjesFunction Time) T-(0 : StieltjesFunction Time) T)) =ᵐ[P]
      continuousLocalIto hB ℱ hBa hind (fun t ω => K t ω i) (hKa i) (hKc i) T := by
    filter_upwards [hXI] with ω hh
    simpa only [V,D,K,show (0 : StieltjesFunction Time) T = 0 from rfl,sub_self,sub_zero] using
      (show X T ω-X 0 ω-(∫ r in Ioc (0 : ℝ) (T : ℝ), b (X r.toNNReal ω)) = _ by
        linarith only [hh T])
  have h := timeDependent_ito_C12_finiteVariation_continuous
    (fun _ : Unit => B) (fun _ => hB) ℱ (fun _ => hBa) (fun _ => hind)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    V D K hVa hVc hd hKa hKc (fun _ _ => 0) (fun _ _ => 0)
    (fun _ => ae_of_all _ fun _ => continuous_const) (fun _ => ae_of_all _ fun _ => continuous_const)
    he F J C₁ C₂ (fun t x _ => hb₁ t x) (fun t x _ _ => hb₂ t x)
  filter_upwards [h,hXc,hbc] with ω hh hc hbcω T
  have hJt : Continuous (fun r : ℝ => J.time r.toNNReal (fun _ => X r.toNNReal ω)) :=
    J.continuous_time.comp ((NNReal.continuous_coe.comp continuous_real_toNNReal).prodMk (continuous_pi fun _ => hc.comp continuous_real_toNNReal))
  have hJp : Continuous (fun r : ℝ => J.partial () r.toNNReal (fun _ => X r.toNNReal ω) * b (X r.toNNReal ω)) :=
    ((J.continuous_partial ()).comp ((NNReal.continuous_coe.comp continuous_real_toNNReal).prodMk
      (continuous_pi fun _ => hc.comp continuous_real_toNNReal))).mul (hbcω.comp continuous_real_toNNReal)
  have hJq : Continuous (fun r : ℝ =>
      (1/2:ℝ) * J.secondPartial () () r.toNNReal (fun _ => X r.toNNReal ω) * σ (X r.toNNReal ω)^2) :=
    (continuous_const.mul ((J.continuous_secondPartial () ()).comp
      ((NNReal.continuous_coe.comp continuous_real_toNNReal).prodMk (continuous_pi fun _ => hc.comp continuous_real_toNNReal)))).mul
      ((hσ.comp (hc.comp continuous_real_toNNReal)).pow 2)
  have hi := hh T
  have hItoEq : c12CanonicalIto (fun _ : Unit => B) (fun _ => hB) ℱ (fun _ => hBa)
      (fun _ => hind) J V K hVa hVc hKa hKc default T ω =
      continuousLocalIto hB ℱ hBa hind (section4ScalarC12Noise J σ X)
        (section4ScalarC12Noise_adapted ℱ J hσ X hXa)
        (section4ScalarC12Noise_continuous J hσ X hXc) T ω := rfl
  simp only [Fintype.sum_unique,StieltjesFunction.measure_zero,
    sub_self,add_zero,c12TimeIntegral,c12TimeWeight,c12LinearWeight,c12QuadraticWeight,V,D,K,
    ] at hi
  rw [hItoEq] at hi
  have hit : IntegrableOn (fun r : ℝ => J.time r.toNNReal (fun _ => X r.toNNReal ω))
      (Ioc 0 (T : ℝ)) := hJt.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hip : IntegrableOn (fun r : ℝ => J.partial () r.toNNReal (fun _ => X r.toNNReal ω) * b (X r.toNNReal ω))
      (Ioc 0 (T : ℝ)) := hJp.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hiq : IntegrableOn (fun r : ℝ => (1/2:ℝ)*J.secondPartial () () r.toNNReal
      (fun _ => X r.toNNReal ω) * σ (X r.toNNReal ω)^2) (Ioc 0 (T : ℝ)) :=
    hJq.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hadd := integral_add (hit.add hip) hiq
  have hadd' := integral_add hit hip
  simp only [Pi.add_apply] at hadd hadd'
  rw [hadd,hadd']
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  simp only [show (default : Unit) = () from rfl] at hi
  linarith only [hi]

/-- Compact support of the actual spatial jet bounds its product with any
continuous scalar noise coefficient on the whole state space. -/
theorem section4_scalar_c12_noise_bound
    {F : ℝ → (Unit → ℝ) → ℝ} (J : Analysis.C12Jets F)
    (hF : HasCompactSupport (Function.uncurry F)) {σ : ℝ → ℝ} (hσ : Continuous σ) :
    ∃ C : ℝ≥0, ∀ (t : ℝ) (x : Unit → ℝ),
      ‖J.partial () t x * σ (x ())‖ ≤ (C : ℝ) := by
  have hp : HasCompactSupport (fun p : ℝ × (Unit → ℝ) => J.partial () p.1 p.2) := by
    apply (J.hasCompactSupport_jets hF).2.1.mono'
    intro p hp
    contrapose! hp
    have hz : Function.uncurry J.space p = 0 := image_eq_zero_of_notMem_tsupport hp
    change ¬ J.partial () p.1 p.2 ≠ 0
    apply not_ne_iff.mpr
    change (J.space p.1 p.2) (Pi.single () 1) = 0
    change J.space p.1 p.2 = 0 at hz
    rw [hz]
    rfl
  have hprod : HasCompactSupport
      (fun p : ℝ × (Unit → ℝ) => J.partial () p.1 p.2 * σ (p.2 ())) :=
    hp.mul_right
  have hc : Continuous (fun p : ℝ × (Unit → ℝ) => J.partial () p.1 p.2 * σ (p.2 ())) :=
    (J.continuous_partial ()).mul (hσ.comp ((continuous_apply ()).comp continuous_snd))
  obtain ⟨C,hC⟩ := hc.bounded_above_of_compact_support hprod
  exact ⟨⟨max C 0,le_max_right _ _⟩,fun t x => (hC (t,x)).trans (le_max_left _ _)⟩

section SuppliedScalar

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X B : Time → Ω → ℝ} {b σ : ℝ → ℝ}
  (hB : IsBrownianReal B P) (ℱ : Filtration Time mΩ) (hBa : StronglyAdapted ℱ B)
  (hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
  (hXa : StronglyAdapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
  (hσ : Continuous σ) (hbc : ∀ᵐ ω ∂P, Continuous (fun t => b (X t ω)))
  (hXI : ∀ᵐ ω ∂P, ∀ t,
    X t ω = X 0 ω + (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω)) +
      continuousLocalIto hB ℱ hBa hind (fun s ω => σ (X s ω))
        (fun s => hσ.comp_stronglyMeasurable (hXa s)) (hXc.mono fun _ hc => hσ.comp hc) t ω)

include hB hBa hind hXa hXc hσ hbc hXI in
/-- Conditional backward increments for an arbitrary supplied scalar path.
The original starting value may lie outside the chart: then its literal
exit clock is zero and its stopped increment is zero. -/
theorem section4_scalar_backward_stopped
    {U : Set (ℝ × (Unit → ℝ))} {F : ℝ → (Unit → ℝ) → ℝ}
    (J : Analysis.C12JetsOn U F) (hU : IsOpen U)
    (l u : ℝ) (H s t : Time) (hH : 0 < H) (hst : s ≤ t)
    (hcarrier : scalarTimeSpaceCarrier l u t ⊆ U)
    (hgen : ∀ q ∈ Icc (0 : ℝ) t, ∀ y ∈ Icc l u,
      J.time q (fun _ => y) + J.partial () q (fun _ => y) * b y +
        (1/2:ℝ) * J.secondPartial () () q (fun _ => y) * σ y^2 = 0)
    (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    let ρ v ω := min v (scalarInteriorExit X l u H ω)
    Integrable (fun ω => F (ρ t ω) (fun _ => X (ρ t ω) ω)-
      F (ρ s ω) (fun _ => X (ρ s ω) ω)) P ∧
    (∫ ω in A, F (ρ t ω) (fun _ => X (ρ t ω) ω)-
      F (ρ s ω) (fun _ => X (ρ s ω) ω) ∂P) = 0 := by
  obtain ⟨L⟩ := J.exists_extension hU (scalarTimeSpaceCarrier_compact l u t) hcarrier
  obtain ⟨C₁,C₂,h₁,h₂⟩ := L.bounded_partials
  have hIto := section4_scalar_c12_ito hB ℱ hBa hind hXa hXc hσ hbc hXI
    L.jets C₁ C₂ (fun q x => h₁ q x ()) (fun q x => h₂ q x () ())
  obtain ⟨C,hC⟩ := section4_scalar_c12_noise_bound L.jets L.hasCompactSupport_value hσ
  let ρ (v : Time) (ω : Ω) := min v (scalarInteriorExit X l u H ω)
  let I := continuousLocalIto hB ℱ hBa hind (section4ScalarC12Noise L.jets σ X)
    (section4ScalarC12Noise_adapted ℱ L.jets hσ X hXa)
    (section4ScalarC12Noise_continuous L.jets hσ X hXc)
  have hm := continuousLocalIto_closed_exit_prefix_setIntegral_increment_zero hB ℱ hBa hind
    (section4ScalarC12Noise L.jets σ X)
    (section4ScalarC12Noise_adapted ℱ L.jets hσ X hXa)
    (section4ScalarC12Noise_continuous L.jets hσ X hXc)
    (scalarInteriorSensor X l u) (scalarInteriorSensor_adapted ℱ X l u hXa)
    (hXc.mono fun ω hc => scalarInteriorSensor_continuous X l u ω hc) H s t hst C
    (ae_of_all _ fun ω r _ => hC r (fun _ => X r ω)) A hA
  have heq : (fun ω => F (ρ t ω) (fun _ => X (ρ t ω) ω)-
      F (ρ s ω) (fun _ => X (ρ s ω) ω)) =ᵐ[P]
      (fun ω => I (ρ t ω) ω-I (ρ s ω) ω) := by
    filter_upwards [hIto,hXc] with ω hi hc
    by_cases hz : scalarInteriorExit X l u H ω = 0
    · simp only [ρ,hz,min_zero,sub_self]
    · have hτ : 0 < scalarInteriorExit X l u H ω := pos_iff_ne_zero.mpr hz
      have hinit := boundedClosedExitTime_before (scalarInteriorSensor X l u) H ω 0 hτ
      have hl : l < X 0 ω := by
        have hh := (lt_min_iff.mp hinit).1
        exact sub_pos.mp hh
      have hu : X 0 ω < u := by
        have hh := (lt_min_iff.mp hinit).2
        exact sub_pos.mp hh
      have hbounds (r : Time) (hr : r ≤ scalarInteriorExit X l u H ω) : X r ω ∈ Icc l u :=
        scalarInteriorExit_bounds X l u H ω hc hH hl hu hr
      have hmem (r : Time) (hr : r ≤ t) (hrτ : r ≤ scalarInteriorExit X l u H ω) :
          ((r : ℝ),fun _ : Unit => X r ω) ∈ L.neighborhood :=
        L.subset_neighborhood (mem_scalarTimeSpaceCarrier l u _ t r hr (hbounds r hrτ))
      have hg (r : Time) (hr : r ≤ t) (hrτ : r ≤ scalarInteriorExit X l u H ω) :
          L.jets.time r (fun _ => X r ω) + L.jets.partial () r (fun _ => X r ω) * b (X r ω) +
            (1/2:ℝ) * L.jets.secondPartial () () r (fun _ => X r ω) * σ (X r ω)^2 = 0 := by
        have hp := hmem r hr hrτ
        have ht := L.eqOn_time hp
        have hx := congrArg (fun a : (Unit → ℝ) →L[ℝ] ℝ => a (Pi.single () 1)) (L.eqOn_space hp)
        have hxx := congrArg (fun a : (Unit → ℝ) →L[ℝ] ((Unit → ℝ) →L[ℝ] ℝ) =>
          a (Pi.single () 1) (Pi.single () 1)) (L.eqOn_hessian hp)
        change L.jets.time r (fun _ => X r ω) = J.time r (fun _ => X r ω) at ht
        change L.jets.partial () r (fun _ => X r ω) = J.partial () r (fun _ => X r ω) at hx
        change L.jets.secondPartial () () r (fun _ => X r ω) =
          J.secondPartial () () r (fun _ => X r ω) at hxx
        rw [ht,hx,hxx]
        exact hgen r ⟨r.coe_nonneg,by exact_mod_cast hr⟩ (X r ω) (hbounds r hrτ)
      have hrep (v : Time) (hv : v ≤ t) :
          F (ρ v ω) (fun _ => X (ρ v ω) ω)-F 0 (fun _ => X 0 ω) = I (ρ v ω) ω := by
        have hvτ : ρ v ω ≤ scalarInteriorExit X l u H ω := min_le_right _ _
        have hvt : ρ v ω ≤ t := (min_le_left _ _).trans hv
        have hi0 : (∫ r in Ioc (0 : ℝ) (ρ v ω : ℝ),
            L.jets.time r.toNNReal (fun _ => X r.toNNReal ω) +
            L.jets.partial () r.toNNReal (fun _ => X r.toNNReal ω) * b (X r.toNNReal ω) +
            (1/2:ℝ)*L.jets.secondPartial () () r.toNNReal (fun _ => X r.toNNReal ω) *
              σ (X r.toNNReal ω)^2) = 0 := by
          apply setIntegral_eq_zero_of_forall_eq_zero
          intro r hr
          exact hg r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hvt)
            ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hvτ)
        have he := hi (ρ v ω)
        rw [hi0,add_zero] at he
        have he₁ := L.eqOn_value (hmem (ρ v ω) hvt hvτ)
        have he₀ := L.eqOn_value (hmem 0 bot_le bot_le)
        change L.value (ρ v ω) (fun _ => X (ρ v ω) ω) = _ at he₁
        change L.value 0 (fun _ => X 0 ω) = _ at he₀
        rw [he₁,he₀] at he
        exact he
      linarith only [hrep t le_rfl,hrep s hst]
  exact ⟨hm.1.congr heq.symm,(integral_congr_ae (ae_restrict_of_ae heq)).trans hm.2⟩

end SuppliedScalar

section SuppliedScalar

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X B : Time → Ω → ℝ} {b σ : ℝ → ℝ}
  (hB : IsBrownianReal B P) (ℱ : Filtration Time mΩ) (hBa : StronglyAdapted ℱ B)
  (hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
  (hXa : StronglyAdapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
  (hσ : Continuous σ) (hbc : ∀ᵐ ω ∂P, Continuous (fun t => b (X t ω)))
  (hXI : ∀ᵐ ω ∂P, ∀ t,
    X t ω = X 0 ω + (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω)) +
      continuousLocalIto hB ℱ hBa hind (fun s ω => σ (X s ω))
        (fun s => hσ.comp_stronglyMeasurable (hXa s)) (hXc.mono fun _ hc => hσ.comp hc) t ω)

include hB hBa hind hXa hXc hσ hbc hXI in
/-- Strict positivity and continuity remove the actual spatial clocks in
the supplied backward identity, without assumptions on the initial law. -/
theorem section4_scalar_backward_positive
    (hpos : ∀ᵐ ω ∂P, ∀ t, 0 < X t ω)
    {U : Set (ℝ × (Unit → ℝ))} {F : ℝ → (Unit → ℝ) → ℝ}
    (J : Analysis.C12JetsOn U F) (hU : IsOpen U) (s t : Time) (hst : s ≤ t)
    (hDom : ∀ q ∈ Icc (0 : ℝ) t, ∀ y > 0, (q,fun _ : Unit => y) ∈ U)
    (hgen : ∀ q ∈ Icc (0 : ℝ) t, ∀ y > 0,
      J.time q (fun _ => y) + J.partial () q (fun _ => y) * b y +
        (1/2:ℝ) * J.secondPartial () () q (fun _ => y) * σ y^2 = 0)
    (hFm : ∀ q : Time, Measurable (fun y : ℝ => F q (fun _ => y)))
    (C : ℝ≥0) (hBound : ∀ q ∈ Icc (0 : ℝ) t, ∀ y > 0, ‖F q (fun _ => y)‖ ≤ (C : ℝ))
    (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    Integrable (fun ω => F t (fun _ => X t ω)-F s (fun _ => X s ω)) P ∧
      (∫ ω in A, F t (fun _ => X t ω)-F s (fun _ => X s ω) ∂P) = 0 := by
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion isOpen_Ioi (ordConnected_Ioi : OrdConnected (Ioi (0:ℝ)))
    (show (1:ℝ) ∈ Ioi 0 from zero_lt_one)
  let H : Time := t+1
  have hH : 0 < H := by dsimp [H]; positivity
  have htH : t ≤ H := le_add_of_nonneg_right zero_le
  let ρ (n : ℕ) (v : Time) (ω : Ω) := min v (scalarInteriorExit X (E.lower n) (E.upper n) H ω)
  let G (n : ℕ) (ω : Ω) := F (ρ n t ω) (fun _ => X (ρ n t ω) ω)-
    F (ρ n s ω) (fun _ => X (ρ n s ω) ω)
  have hInside (n : ℕ) {y : ℝ} (hy : y ∈ Icc (E.lower n) (E.upper n)) : 0 < y := E.inside n hy
  have hMean (n : ℕ) : Integrable (G n) P ∧ (∫ ω in A, G n ω ∂P) = 0 := by
    apply section4_scalar_backward_stopped hB ℱ hBa hind hXa hXc hσ hbc hXI J hU
      (E.lower n) (E.upper n) H s t hH hst
    · rintro _ ⟨q,hq,rfl⟩
      exact hDom _ hq.1 _ (hInside n hq.2)
    · intro q hq y hy
      exact hgen q hq y (hInside n hy)
    · exact hA
  have hCover : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      scalarInteriorExit X (E.lower n) (E.upper n) H ω = H := by
    filter_upwards [hXc,hpos] with ω hc hp
    let K := (fun r => X r ω) '' Icc 0 H
    have hK : IsCompact K := isCompact_Icc.image hc
    have hKI : K ⊆ Ioi (0:ℝ) := by rintro _ ⟨r,hr,rfl⟩; exact hp r
    obtain ⟨N,hN⟩ := E.eventually_contains_compact hK hKI
    filter_upwards [eventually_ge_atTop N] with n hn
    have hle := boundedClosedExitTime_le (scalarInteriorSensor X (E.lower n) (E.upper n)) H ω
    apply le_antisymm hle
    by_contra! hlt
    have hh := boundedClosedExitTime_touch (scalarInteriorSensor X (E.lower n) (E.upper n)) H ω
      (scalarInteriorSensor_continuous X _ _ ω hc) hlt
    have hm := hN n hn ⟨_,⟨bot_le,hle⟩,rfl⟩
    exact (not_le_of_gt (lt_min (sub_pos.mpr hm.1) (sub_pos.mpr hm.2))) hh
  have hbound (n : ℕ) : ∀ᵐ ω ∂P, ‖G n ω‖ ≤ 2*(C:ℝ) := by
    filter_upwards [hpos] with ω hp
    apply (norm_sub_le _ _).trans
    exact (add_le_add
      (hBound _ ⟨(ρ n t ω).coe_nonneg,by exact_mod_cast ((min_le_left _ _) : ρ n t ω ≤ t)⟩ _ (hp _))
      (hBound _ ⟨(ρ n s ω).coe_nonneg,by exact_mod_cast ((min_le_left _ _).trans hst : ρ n s ω ≤ t)⟩ _ (hp _))).trans_eq (by ring)
  have hLimit : Tendsto (fun n => ∫ ω in A, G n ω ∂P) atTop
      (𝓝 (∫ ω in A, F t (fun _ => X t ω)-F s (fun _ => X s ω) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 2*(C:ℝ))
    · exact fun n => (hMean n).1.integrableOn.aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => ae_restrict_of_ae (hbound n)
    · filter_upwards [ae_restrict_of_ae hCover] with ω hω
      apply tendsto_const_nhds.congr'
      filter_upwards [hω] with n hn
      simp only [G,ρ,hn,min_eq_left htH,min_eq_left (hst.trans htH)]
  have he : (fun n => ∫ ω in A, G n ω ∂P) = fun _ => (0:ℝ) := funext fun n => (hMean n).2
  rw [he] at hLimit
  refine ⟨Integrable.of_bound ?_ (2*(C:ℝ)) ?_, tendsto_nhds_unique hLimit tendsto_const_nhds⟩
  · exact (((hFm t).comp ((hXa t).mono (ℱ.le t)).measurable).sub
      ((hFm s).comp ((hXa s).mono (ℱ.le s)).measurable)).aestronglyMeasurable
  · filter_upwards [hpos] with ω hp
    exact (norm_sub_le _ _).trans ((add_le_add
      (hBound t ⟨t.coe_nonneg,le_rfl⟩ _ (hp t))
      (hBound s ⟨s.coe_nonneg,by exact_mod_cast hst⟩ _ (hp s))).trans_eq (by ring))

end SuppliedScalar

end MatrixBMDrift
