module

public import MatrixBMDrift.BaseKilledKarlinMcGregor
public import InterlacingDiffusions.Kernel.MarkovInitialMixtureDensity
public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonFiniteLaw

/-! Initial-label autonomy determines the reverse conditional law on the
whole continuous lower path. The finite-law argument adapts the pinned
continuous-path finite-law proof to finite, unnormalized measures. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter MeasureTheory ProbabilityTheory Function TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ContinuousPathHorizon

namespace MatrixBMDrift

variable {Ω Ξ A : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace A]

/-- Common chronological laws identify finite evaluation laws for finite
measures, including measures restricted to an initial-label event. -/
theorem map_finite_evaluations_eq_of_finite_markov_laws
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure Ξ)
    (X : ℝ≥0 → Ω → A) (hX : ∀ t, Measurable (X t))
    (Y : ℝ≥0 → Ξ → A) (hY : ∀ t, Measurable (Y t))
    (init : Measure A) (K : MarkovTransitionFamily A)
    (hμ : HasMarkovFiniteDimensionalLaws μ X init K)
    (hν : HasMarkovFiniteDimensionalLaws ν Y init K)
    (I : Finset ℝ≥0) :
    μ.map (fun ω (i : I) => X i.val ω) = ν.map (fun ω (i : I) => Y i.val ω) := by
  classical
  let Xeval (ω : Ω) (i : I) := X i.val ω
  let Yeval (ω : Ξ) (i : I) := Y i.val ω
  have hXm : Measurable Xeval := Measurable.of_eval fun i => hX i.val
  have hYm : Measurable Yeval := Measurable.of_eval fun i => hY i.val
  change μ.map Xeval = ν.map Yeval
  apply ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi
  · rintro _ ⟨U,hU,rfl⟩
    have hUm : ∀ i : I, MeasurableSet (U i) := fun i => hU i (mem_univ _)
    let V (r : ℝ≥0) := if hr : r ∈ I then U ⟨r,hr⟩ else univ
    have hVm (r : ℝ≥0) : MeasurableSet (V r) := by
      by_cases hr : r ∈ I
      · simpa only [V,dite_eq_left hr] using hUm ⟨r,hr⟩
      · simp only [V,dite_eq_right hr,MeasurableSet.univ]
    let ts := I.sort (· ≤ ·)
    let t := I.sup id
    have hts : ts.Pairwise (· ≤ ·) := I.pairwise_sort _
    have hMem (r : ℝ≥0) : r ∈ ts ↔ r ∈ I := by simp only [ts,Finset.mem_sort]
    have ht : ∀ r ∈ ts, r ≤ t := fun r hr =>
      Finset.le_sup (f := id) ((hMem r).mp hr)
    have hEvent (p : ℝ≥0 → A) :
        (fun i : I => p i.val) ∈ univ.pi U ↔ ∀ r ∈ ts, p r ∈ V r := by
      simp only [Set.mem_pi, mem_univ, forall_const]
      refine ⟨fun h r hr => ?_,fun h i => ?_⟩
      · have hr' : r ∈ I := (hMem r).mp hr
        simpa only [V,dite_eq_left hr'] using h ⟨r,hr'⟩
      · simpa only [V,dite_eq_left i.property] using h i.val ((hMem i.val).mpr i.property)
    have hPreX : Xeval ⁻¹' (univ.pi U) = markovCylinder X ts V := by
      ext ω
      exact hEvent (fun r => X r ω)
    have hPreY : Yeval ⁻¹' (univ.pi U) = markovCylinder Y ts V := by
      ext ω
      exact hEvent (fun r => Y r ω)
    rw [Measure.map_apply hXm (MeasurableSet.univ_pi hUm),Measure.map_apply hYm (MeasurableSet.univ_pi hUm),
      hPreX,hPreY]
    have hK := (hμ ts hts t ht V hVm).trans (hν ts hts t ht V hVm).symm
    have hMass := congrArg (fun ρ : Measure A => ρ univ) hK
    simpa only [Measure.map_apply (hX t) MeasurableSet.univ,
      Measure.map_apply (hY t) MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ] using hMass
  · rw [Measure.map_apply hXm MeasurableSet.univ,Measure.map_apply hYm MeasurableSet.univ]
    simp only [preimage_univ]
    have hi := congrArg (fun m : Measure A => m univ) (hμ.initial.trans hν.initial.symm)
    simpa only [Measure.map_apply (hX 0) MeasurableSet.univ,
      Measure.map_apply (hY 0) MeasurableSet.univ,preimage_univ] using hi

/-- The set-tested Markov identity with a retained initial label gives
all chronological lower finite-dimensional laws on each label event. -/
theorem HasMarkovLawIn.restrict_label_markovFDD
    {B : Type*} [MeasurableSpace B] {P : Measure Ω} {Z : Time → Ω → A}
    {Q : MarkovSemigroup A} (label : Ω → B)
    (h : HasMarkovLawIn P Z Q (fun s => naturalPast Z s ⊔ MeasurableSpace.comap label inferInstance))
    (V : Set B) (hV : MeasurableSet V) :
    HasMarkovFiniteDimensionalLaws (P.restrict (label ⁻¹' V)) Z
      ((P.restrict (label ⁻¹' V)).map (Z 0)) Q.transitionFamily := by
  let F : Filtration Time (inferInstance : MeasurableSpace Ω) :=
    ⟨naturalPast Z,by
      intro s t hst
      apply iSup_le
      intro u
      exact le_iSup_of_le ⟨u.val,u.property.trans hst⟩ le_rfl,
      naturalPast_le Z h.2.1⟩
  apply hasMarkovFiniteDimensionalLaws_of_earlier_event _ _ Q.transitionFamily F Z
    (fun t => measurable_naturalPast Z le_rfl) rfl
  intro s t hst C hC
  have hCm : MeasurableSet C := F.le s C hC
  rw [Measure.restrict_restrict hCm]
  have hCE : MeasurableSet[naturalPast Z s ⊔ MeasurableSpace.comap label inferInstance]
      (C ∩ label ⁻¹' V) := by
    apply MeasurableSet.inter
    · exact (show naturalPast Z s ≤ naturalPast Z s ⊔ MeasurableSpace.comap label inferInstance
        from le_sup_left) C hC
    · apply (show MeasurableSpace.comap label inferInstance ≤
        naturalPast Z s ⊔ MeasurableSpace.comap label inferInstance from le_sup_right)
      exact (Measurable.of_comap_le le_rfl : Measurable[MeasurableSpace.comap label inferInstance] label) hV
  ext D hD
  change ((P.restrict (C ∩ label ⁻¹' V)).map (Z t)) D =
    (((P.restrict (C ∩ label ⁻¹' V)).map (Z s)).bind (Q.kernel (t-s))) D
  rw [Measure.map_apply (h.2.1 t) hD,Measure.restrict_apply ((h.2.1 t) hD),
    Measure.bind_apply hD (Q.kernel (t-s)).measurable.aemeasurable,
    lintegral_map ((Q.kernel (t-s)).measurable_coe hD) (h.2.1 s)]
  have he := h.2.2 s (t-s) (C ∩ label ⁻¹' V) D hCE hD
  rw [add_tsub_cancel_of_le hst] at he
  simpa only [inter_comm] using he


/-- Common finite Markov laws identify the actual continuous physical
path laws even for unnormalized finite source measures. -/
theorem map_continuousPath_eq_of_common_finite_markov_laws
    {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsFiniteMeasure P] (Q : Measure Ξ)
    (F : Ω → C(Time,E)) (hF : Measurable F) (G : Ξ → C(Time,E)) (hG : Measurable G)
    (X : Time → Ω → A) (hX : ∀ t, Measurable (X t))
    (Y : Time → Ξ → A) (hY : ∀ t, Measurable (Y t))
    (read : A → E) (hRead : Measurable read)
    (hP : ∀ t, (fun ω => read (X t ω)) =ᵐ[P] fun ω => F ω t)
    (hQ : ∀ t, (fun ω => read (Y t ω)) =ᵐ[Q] fun ω => G ω t)
    (init : Measure A) (M : MarkovTransitionFamily A)
    (hPX : HasMarkovFiniteDimensionalLaws P X init M)
    (hQY : HasMarkovFiniteDimensionalLaws Q Y init M) : P.map F = Q.map G := by
  apply measure_eq_of_finite_evaluations_eq
  intro I
  have hEval : Measurable (fun f : C(Time,E) => fun i : I => f i.val) :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval i.val
  rw [Measure.map_map hEval hF,Measure.map_map hEval hG]
  let r : (I → A) → (I → E) := fun q i => read (q i)
  have hr : Measurable r := Measurable.of_eval fun i => hRead.comp (measurable_pi_apply i)
  have hL := congrArg (Measure.map r)
    (map_finite_evaluations_eq_of_finite_markov_laws P Q X hX Y hY init M hPX hQY I)
  rw [Measure.map_map hr (Measurable.of_eval fun i => hX i.val),
    Measure.map_map hr (Measurable.of_eval fun i => hY i.val)] at hL
  have hp : (r ∘ fun ω (i : I) => X i.val ω) =ᵐ[P] fun ω i => F ω i.val :=
    (ae_all_iff.mpr fun i : I => hP i.val).mono fun _ h => funext h
  have hq : (r ∘ fun ω (i : I) => Y i.val ω) =ᵐ[Q] fun ω i => G ω i.val :=
    (ae_all_iff.mpr fun i : I => hQ i.val).mono fun _ h => funext h
  exact (Measure.map_congr hp).symm.trans (hL.trans (Measure.map_congr hq))

/-- Autonomy after retaining an initial label proves the reverse path
readout: conditioning the label on the entire continuous path is the
same as conditioning it on the initial state. -/
theorem HasMarkovLawIn.hasCondDistrib_initial_label_given_path
    {B E : Type*} [MeasurableSpace B]
    [TopologicalSpace A] [MetrizableSpace A] [SecondCountableTopology A] [BorelSpace A]
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (path : Ω → C(Time,E)) (hPath : Measurable path)
    (label : Ω → B) (hLabel : Measurable label)
    (obs : Time → C(Time,E) → A) (hObs : ∀ t, Measurable (obs t))
    (read : A → E) (hRead : Measurable read)
    (hPhysical : ∀ᵐ ω ∂P, ∀ t, read (obs t (path ω)) = path ω t)
    (Q : MarkovSemigroup A)
    (hAut : HasMarkovLawIn P (fun t ω => obs t (path ω)) Q
      (fun s => naturalPast (fun t ω => obs t (path ω)) s ⊔ MeasurableSpace.comap label inferInstance))
    (reverse : Kernel A B) [IsMarkovKernel reverse]
    (hInitialReverse : HasCondDistrib label (fun ω => obs 0 (path ω)) reverse P) :
    HasCondDistrib label path (reverse.comap (obs 0) (hObs 0)) P := by
  let Z : Time → Ω → A := fun t ω => obs t (path ω)
  have hZ (t : Time) : Measurable (Z t) := (hObs t).comp hPath
  have hM : HasMarkovLaw P Z Q := hAut.mono fun _ => le_sup_left
  have hNat : HasNaturalMarkovProperty P Z (fun t => (hZ t).stronglyMeasurable) Q.transitionFamily := by
    intro s t hst f hf C hBound
    exact hM.condExp_bounded f hf C hBound hst
  have hLaw (V : Set B) (hV : MeasurableSet V) :
      (P.restrict (label ⁻¹' V)).map path =
        (P.map path).withDensity (fun f => reverse (obs 0 f) V) := by
    let w : A → ℝ≥0∞ := fun a => reverse a V
    have hw : Measurable w := reverse.measurable_coe hV
    have hR := hAut.restrict_label_markovFDD label V hV
    have hInit := map_restrict_initial_label_eq_withDensity P (Z 0) (hZ 0)
      label reverse hInitialReverse V hV
    rw [hInit] at hR
    have hW := hasMarkovFiniteDimensionalLaws_withDensity_initial P Z
      (fun t => (hZ t).stronglyMeasurable) Q.transitionFamily hNat w hw
    have hEq := map_continuousPath_eq_of_common_finite_markov_laws
      (P.restrict (label ⁻¹' V)) (P.withDensity (w ∘ Z 0)) path hPath path hPath
      Z hZ Z hZ read hRead
      (fun t => ae_restrict_of_ae (hPhysical.mono fun _ hh => hh t))
      (fun t => (withDensity_absolutelyContinuous P (w ∘ Z 0)).ae_le
        (hPhysical.mono fun _ hh => hh t))
      ((P.map (Z 0)).withDensity w) Q.transitionFamily hR hW
    have hWeight : w ∘ Z 0 = (w ∘ obs 0) ∘ path := rfl
    rw [hWeight,map_withDensity_observable P path (w ∘ obs 0) hPath (hw.comp (hObs 0))] at hEq
    exact hEq
  refine ⟨(hPath.prodMk hLabel).aemeasurable,?_⟩
  apply Measure.ext_prod
  intro S V hS hV
  rw [Measure.map_apply (hPath.prodMk hLabel) (hS.prod hV),Set.mk_preimage_prod,
    Measure.compProd_apply_prod hS hV]
  change P (path ⁻¹' S ∩ label ⁻¹' V) = ∫⁻ f in S, reverse (obs 0 f) V ∂P.map path
  rw [← withDensity_apply _ hS,← hLaw V hV,Measure.map_apply hPath hS,
    Measure.restrict_apply (hPath hS)]



/-- A measurable observation factor transports the full natural Markov
law to its actual pushforward measure. -/
theorem hasMarkovLaw_map_observation {W : Type*} [MeasurableSpace W]
    {P : Measure Ω} (path : Ω → W) (hPath : Measurable path)
    (obs : Time → W → A) (hObs : ∀ t, Measurable (obs t)) {Q : MarkovSemigroup A}
    (h : HasMarkovLaw P (fun t ω => obs t (path ω)) Q) :
    HasMarkovLaw (P.map path) obs Q := by
  refine ⟨by have := h.1; infer_instance,hObs,?_⟩
  intro s t C D hC hD
  have hCm : MeasurableSet C := naturalPast_le obs hObs s C hC
  have hPast : MeasurableSet[naturalPast (fun t ω => obs t (path ω)) s] (path ⁻¹' C) := by
    rw [naturalPast_eq_comap_restriction] at hC ⊢
    obtain ⟨U,hU,rfl⟩ := hC
    exact ⟨U,hU,rfl⟩
  have hh := h.2.2 s t (path ⁻¹' C) D hPast hD
  rw [Measure.map_apply hPath (hCm.inter (hObs (s+t) hD)),Measure.restrict_map hPath hCm]
  have hg : Measurable (fun w : W => Q.kernel t (obs s w) D) :=
    ((Q.kernel t).measurable_coe hD).comp (hObs s)
  rw [lintegral_map hg hPath]
  exact hh



/-- A measurable state readout transports the retained-initial-label
Markov law, using the actual transition-kernel map on visited states. -/
theorem HasMarkovLawIn.map_observation_retaining_label
    {E B : Type*} [MeasurableSpace E] [MeasurableSpace B]
    {P : Measure Ω} {Z : Time → Ω → E} {Q : MarkovSemigroup E}
    (label : Ω → B)
    (h : HasMarkovLawIn P Z Q (fun s => naturalPast Z s ⊔ MeasurableSpace.comap label inferInstance))
    (f : E → A) (hf : Measurable f) (R : MarkovSemigroup A) (good : E → Prop)
    (hStay : ∀ t, ∀ᵐ ω ∂P, good (Z t ω))
    (hKernel : ∀ t z, good z → (Q.kernel t z).map f = R.kernel t (f z)) :
    HasMarkovLawIn P (fun t ω => f (Z t ω)) R
      (fun s => naturalPast (fun t ω => f (Z t ω)) s ⊔ MeasurableSpace.comap label inferInstance) := by
  refine ⟨h.1,fun t => hf.comp (h.2.1 t),?_⟩
  intro s t C D hC hD
  have hPast : naturalPast (fun t ω => f (Z t ω)) s ≤ naturalPast Z s := by
    apply iSup_le
    intro r
    exact (MeasurableSpace.comap_le_comap_of_eq_comp _ hf rfl).trans
      (le_iSup (fun u : Iic s => MeasurableSpace.comap (Z u.val) inferInstance) r)
  have hPast' : naturalPast (fun t ω => f (Z t ω)) s ⊔ MeasurableSpace.comap label inferInstance ≤
      naturalPast Z s ⊔ MeasurableSpace.comap label inferInstance := sup_le_sup hPast le_rfl
  change P (C ∩ Z (s+t) ⁻¹' (f ⁻¹' D)) = _
  rw [h.2.2 s t C (f ⁻¹' D) (hPast' C hC) (hf hD)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (hStay s)] with ω hω
  have hk := congrArg (fun m : Measure A => m D) (hKernel t (Z s ω) hω)
  rw [Measure.map_apply hf hD] at hk
  exact hk



lemma naturalPast_sup_label_eq_comap {B : Type*} [MeasurableSpace B]
    (X : Time → Ω → A) (label : Ω → B) (s : Time) :
    naturalPast X s ⊔ MeasurableSpace.comap label inferInstance =
      MeasurableSpace.comap (fun ω => ((fun u : Iic s => X u.val ω),label ω)) inferInstance := by
  rw [naturalPast_eq_comap_restriction]
  exact (MeasurableSpace.comap_prodMk (fun ω => fun u : Iic s => X u.val ω) label).symm

/-- A common all-time process version and an almost-sure label version
preserve the full retained-label Markov law. -/
theorem HasMarkovLawIn.congr_retained_label
    {B : Type*} [MeasurableSpace B] {P : Measure Ω} {X Y : Time → Ω → A}
    {label label' : Ω → B} {Q : MarkovSemigroup A}
    (h : HasMarkovLawIn P X Q (fun s => naturalPast X s ⊔ MeasurableSpace.comap label inferInstance))
    (hY : ∀ t, Measurable (Y t))
    (heq : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) (hLabel : label =ᵐ[P] label') :
    HasMarkovLawIn P Y Q (fun s => naturalPast Y s ⊔ MeasurableSpace.comap label' inferInstance) := by
  refine ⟨h.1,hY,?_⟩
  intro s t C D hC hD
  change MeasurableSet[naturalPast Y s ⊔ MeasurableSpace.comap label' inferInstance] C at hC
  rw [naturalPast_sup_label_eq_comap] at hC
  obtain ⟨U,hU,rfl⟩ := hC
  let CX := (fun ω => ((fun u : Iic s => X u.val ω),label ω)) ⁻¹' U
  let CY := (fun ω => ((fun u : Iic s => Y u.val ω),label' ω)) ⁻¹' U
  have hCX : MeasurableSet[naturalPast X s ⊔ MeasurableSpace.comap label inferInstance] CX := by
    rw [naturalPast_sup_label_eq_comap]
    exact ⟨U,hU,rfl⟩
  have hCC : CX =ᵐ[P] CY := by
    filter_upwards [heq,hLabel] with ω hh hl
    have he : (fun u : Iic s => X u.val ω) = fun u : Iic s => Y u.val ω := funext fun u => hh u
    change (((fun u : Iic s => X u.val ω),label ω) ∈ U) =
      (((fun u : Iic s => Y u.val ω),label' ω) ∈ U)
    rw [he,hl]
  have hEvent : CX ∩ X (s+t) ⁻¹' D =ᵐ[P] CY ∩ Y (s+t) ⁻¹' D := by
    filter_upwards [hCC,heq] with ω hc hh
    change (ω ∈ CX ∧ X (s+t) ω ∈ D) = (ω ∈ CY ∧ Y (s+t) ω ∈ D)
    rw [hc,hh]
  change P (CY ∩ Y (s+t) ⁻¹' D) = ∫⁻ ω in CY, Q.kernel t (Y s ω) D ∂P
  rw [← measure_congr hEvent,h.2.2 s t CX D hCX hD,← Measure.restrict_congr_set hCC]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae heq] with ω hh
  rw [hh s]

/-- Push a retained-label Markov law to the actual canonical path measure.
Both the process and its initial label are observable from that path. -/
theorem hasMarkovLawIn_map_observation_retaining_label
    {W B : Type*} [MeasurableSpace W] [MeasurableSpace B]
    {P : Measure Ω} (path : Ω → W) (hPath : Measurable path)
    (obs : Time → W → A) (hObs : ∀ t, Measurable (obs t))
    (label : W → B) (hLabel : Measurable label) {Q : MarkovSemigroup A}
    (h : HasMarkovLawIn P (fun t ω => obs t (path ω)) Q
      (fun s => naturalPast (fun t ω => obs t (path ω)) s ⊔
        MeasurableSpace.comap (label ∘ path) inferInstance)) :
    HasMarkovLawIn (P.map path) obs Q
      (fun s => naturalPast obs s ⊔ MeasurableSpace.comap label inferInstance) := by
  refine ⟨by have := h.1; infer_instance,hObs,?_⟩
  intro s t C D hC hD
  have hCm : MeasurableSet C :=
    (sup_le (naturalPast_le obs hObs s) hLabel.comap_le) C hC
  have hPast : MeasurableSet[naturalPast (fun t ω => obs t (path ω)) s ⊔
      MeasurableSpace.comap (label ∘ path) inferInstance] (path ⁻¹' C) := by
    change MeasurableSet[naturalPast obs s ⊔ MeasurableSpace.comap label inferInstance] C at hC
    rw [naturalPast_sup_label_eq_comap] at hC ⊢
    obtain ⟨U,hU,rfl⟩ := hC
    exact ⟨U,hU,rfl⟩
  have hh := h.2.2 s t (path ⁻¹' C) D hPast hD
  rw [Measure.map_apply hPath (hCm.inter (hObs (s+t) hD)),Measure.restrict_map hPath hCm]
  have hg : Measurable (fun w : W => Q.kernel t (obs s w) D) :=
    ((Q.kernel t).measurable_coe hD).comp (hObs s)
  rw [lintegral_map hg hPath]
  exact hh


/-- Transfer retained-label autonomy to an actual path law when the path
readouts agree almost surely with the original process and initial label. -/
theorem HasMarkovLawIn.map_observation_retaining_label_ae
    {W B : Type*} [MeasurableSpace W] [MeasurableSpace B]
    {P : Measure Ω} {X : Time → Ω → A} {initialLabel : Ω → B}
    {Q : MarkovSemigroup A}
    (h : HasMarkovLawIn P X Q
      (fun s => naturalPast X s ⊔ MeasurableSpace.comap initialLabel inferInstance))
    (path : Ω → W) (hPath : Measurable path)
    (obs : Time → W → A) (hObs : ∀ t, Measurable (obs t))
    (label : W → B) (hLabel : Measurable label)
    (hProcess : ∀ᵐ ω ∂P, ∀ t, X t ω = obs t (path ω))
    (hInitial : initialLabel =ᵐ[P] label ∘ path) :
    HasMarkovLawIn (P.map path) obs Q
      (fun s => naturalPast obs s ⊔ MeasurableSpace.comap label inferInstance) := by
  apply hasMarkovLawIn_map_observation_retaining_label path hPath obs hObs label hLabel
  exact h.congr_retained_label (fun t => (hObs t).comp hPath) hProcess hInitial


end MatrixBMDrift
