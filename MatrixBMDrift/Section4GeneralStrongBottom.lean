module

public import MatrixBMDrift.Section4StrongBesqBottom
public import MatrixBMDrift.Section4GeneralScalarRegularity
public import MatrixBMDrift.Section3LifetimeIdentification

/-! The general conservative scalar bottom on the original supplied
Brownian basis, with its exact admissible transition and causal readouts. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open LaguerreGeneral.Internal
open MatrixBougerol.InitiallyKnownItoReversal MatrixBougerol.CanonicalItoLeftSum

namespace MatrixBMDrift

section Identification
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Time → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration Time mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {D : DiffusionFamily} {θ : ℝ} {E : ScalarInteriorExhaustion (Ioi 0) (1 : ℝ)}

/-- Every original-basis actual wide lifetime kernel equals the supplied
admissible scalar transition; no model-specific transition identification is used. -/
theorem DiffusionFamily.IsAdmissibleAt.wideLifetimeKernelIdentification
    (hθ : D.IsAdmissibleAt θ) (hθ0 : 0 ≤ θ) (hI : D.interval = Ioi 0)
    (hcoef : D.HasSmoothCoefficients)
    (F : LifetimeScalarKernelFamily D.a (wideDrift D.a D.b (D.eigenfunction θ)) E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn D.a (wideDrift D.a D.b (D.eigenfunction θ)) (Ioi 0))
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (t : Time) (x : Ioi (0 : ℝ)) :
    (D.transitions θ).kernel t x.val = F.kernel R (x,t) := by
  have hx : x.val ∈ D.interval := hI.ge x.property
  let : IsProbabilityMeasure (D.paths θ x.val) := hθ.isProbabilityMeasure hx
  have hp := (hθ.2.2.2 x.val hx).1
  have hi := hp.mono fun _ hw => hw.1
  have hMP := (hθ.2.2.2 x.val hx).2.2.1
  rw [hI] at hMP
  have he := hMP.lifetimeKilledLaw_eq_kernel F R (hI ▸ hcoef.2.1)
    (hI ▸ hcoef.wideDrift_contDiffOn hθ hθ0) zero_lt_one hNull x hi t
  have hs : ∀ᵐ w ∂D.paths θ x.val, w ∈ {w : RealPath | ∀ s ≤ t, w.val s ∈ Ioi 0} :=
    hp.mono fun _ hw s _ => hI ▸ hw.2 s
  rw [scalarPathKilledLaw, Measure.restrict_eq_self_of_ae_mem hs] at he
  exact ((hθ.2.2.2 x.val hx).2.1.map_eq_kernel hi t).symm.trans he

end Identification

/-- A measurable modification preserves a Markov law in the same
specified filtration. -/
theorem HasMarkovLawIn.congr_ae_process
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {X Y : Time → Ω → S} {Q : MarkovSemigroup S}
    {past : Time → MeasurableSpace Ω} (h : HasMarkovLawIn P X Q past)
    (hY : ∀ t, Measurable (Y t)) (heq : ∀ t, X t =ᵐ[P] Y t) :
    HasMarkovLawIn P Y Q past := by
  refine ⟨h.1,hY,?_⟩
  intro s t A C hA hC
  calc
    P (A ∩ Y (s+t) ⁻¹' C) = P (A ∩ X (s+t) ⁻¹' C) := by
      apply measure_congr
      filter_upwards [heq (s+t)] with ω hω
      simp only [mem_inter_iff,mem_preimage,hω]
    _ = ∫⁻ ω in A, Q.kernel t (X s ω) C ∂P := h.2.2 s t A C hA hC
    _ = ∫⁻ ω in A, Q.kernel t (Y s ω) C ∂P :=
      lintegral_congr_ae (ae_restrict_of_ae ((heq s).mono
        fun _ hω => congrArg (fun z => Q.kernel t z C) hω))

section RandomBottom
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Time → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration Time mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind}
  {R : ScalarDiffusionRegularOn a b I} {ξ : Ω → I}

/-- The actual conservative random-start scalar bottom is Markov in the
original Brownian filtration with any exactly identified transition semigroup. -/
theorem section4GeneralBottom_hasMarkovLawIn
    (X : RandomInitialBottomLifetime F R ξ)
    (hOne : ∀ t x, F.interiorTransition R t x univ = 1)
    (Q : MarkovSemigroup ℝ)
    (hIdent : ∀ t (x : I), Q.kernel t x.val = F.kernel R (x,t)) :
    HasMarkovLawIn P X.path Q (fun s => ℱ s) := by
  have hm (r : Time) := ((X.adapted r).mono (ℱ.le r)).measurable
  have hGeom := X.ae_live_geometry hOne
  refine ⟨inferInstance,hm,?_⟩
  intro s t A C hA hC
  have hAlive (r : Time) : P.restrict (A ∩ {ω | (r : WithTop Time) < X.lifetime ω}) =
      P.restrict A := by
    apply Measure.restrict_congr_set
    filter_upwards [X.ae_lifetime_eq_top hOne] with ω hω
    simp only [hω,WithTop.coe_lt_top,mem_inter_iff,mem_ofPred_eq,and_true]
  have he := X.restart s t A hA
  rw [hAlive (s+t),hAlive s] at he
  have hAE : ∀ᵐ z ∂(P.restrict A).map (X.path s), z ∈ I :=
    (ae_map_iff (hm s).aemeasurable R.isOpen.measurableSet).mpr
      (ae_restrict_of_ae (hGeom.mono fun _ h => h.2 s))
  have hBind : ((P.restrict A).map (X.path s)).bind (fun z => F.realStartKernel R (z,t)) =
      ((P.restrict A).map (X.path s)).bind (Q.kernel t) := by
    apply Measure.bind_congr_right
    filter_upwards [hAE] with z hz
    exact (F.realStartKernel_apply_of_mem R (z,t) hz).trans (hIdent t ⟨z,hz⟩).symm
  rw [hBind] at he
  have heC := congrArg (fun μ : Measure ℝ => μ C) he
  rw [Measure.map_apply (hm (s+t)) hC,Measure.restrict_apply ((hm (s+t)) hC),
    Measure.bind_apply hC (Q.kernel t).aemeasurable,
    lintegral_map ((Q.kernel t).measurable_coe hC) (hm s)] at heC
  simpa only [inter_comm] using heC

end RandomBottom

structure Section4GeneralStrongBottom
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration Time mΩ) (B : Time → Ω → ℝ) (ζ : Ω → ℝ)
    (D : DiffusionFamily) (rate : ℝ) where
  path : Time → Ω → ℝ
  initial : path 0 = ζ
  adapted : StronglyAdapted ℱ path
  raw_adapted : ∀ t, Measurable[naturalPast B t ⊔ MeasurableSpace.comap ζ inferInstance] (path t)
  geometry : ∀ᵐ ω ∂P, Continuous (fun t => path t ω) ∧ ∀ t, 0 < path t ω
  markov : HasMarkovLawIn P path (D.transitions rate) (fun s => ℱ s)
  itoSum_tendsto : ∀ T, TendstoInMeasure P
    (itoSum (fun s ω => Real.sqrt (2*D.a (path s ω))) B T) atTop
    (fun ω => path T ω - path 0 ω - ∫ r in (0 : ℝ)..(T : ℝ),
      wideDrift D.a D.b (D.eigenfunction rate) (path r.toNNReal ω))
  prefix_factor : ∀ T, ∃ g : ℝ × (Iic T → ℝ) → Iic T → ℝ, Measurable g ∧
    ∀ᵐ ω ∂P, ∀ s : Iic T, g (ζ ω,fun u => B u.val ω) s = path s.val ω

private def section4GeneralPositiveLabel (x : ℝ) : Ioi (0 : ℝ) :=
  ⟨if 0 < x then x else 1, by
    change 0 < (if 0 < x then x else 1)
    split
    · assumption
    · exact zero_lt_one⟩

private theorem measurable_section4GeneralPositiveLabel : Measurable section4GeneralPositiveLabel := by
  have h : Measurable (fun x : ℝ => if 0 < x then x else 1) :=
    measurable_id.ite measurableSet_Ioi measurable_const
  exact h.subtype_mk

private theorem section4GeneralPositiveLabel_of_pos {x : ℝ} (hx : 0 < x) : (section4GeneralPositiveLabel x).val = x := by
  change (if 0 < x then x else 1) = x
  exact ite_eq_left hx

/-- Construct the actual scalar bottom without imposing strictness on
exceptional initial samples. Its raw version retains their initial labels as
well, and is indistinguishable from the conservative strong solution. -/
theorem exists_section4GeneralStrongBottom
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Time → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration Time mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {rate : ℝ} (hr : 0 ≤ rate) (hrD : D.IsAdmissibleAt rate)
    (hYW : YamadaWatanabe D.a (wideDrift D.a D.b (D.eigenfunction rate)))
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (ζ : Ω → ℝ) (hζ : Measurable[ℱ 0] ζ) (hζPos : ∀ᵐ ω ∂P, 0 < ζ ω) :
    Nonempty (Section4GeneralStrongBottom P ℱ B ζ D rate) := by
  classical
  let ξ := section4GeneralPositiveLabel ∘ ζ
  have hξ : Measurable[ℱ 0] ξ := measurable_section4GeneralPositiveLabel.comp hζ
  let R := hcoef.wideDrift_regularOn hrD hr hI
  have hBoundary := hcoef.entranceZeroNaturalInfinity_wideDrift hrD hr hI hentrance hYW
  have hL := (hBoundary.interlacing_nonregular_bounds R).1
  have hU := (hBoundary.interlacing_nonregular_bounds R).2.1
  obtain ⟨E,F,X,hGeom,hPrefix,hCausal⟩ := exists_section4StrongBottom_of_regular
    hB ℱ hBa hind R zero_lt_one zero_lt_one zero_lt_one hL hU hNull ξ hξ
  let lower : Time → Ω → Unit := fun _ _ => ()
  have hLower (t : Time) : Measurable[ℱ t] (lower t) := measurable_const
  let H := reflectedRowHistoryFiltration ℱ ζ B lower hζ (fun t => (hBa t).measurable) hLower
  have hH : H ≤ ℱ := reflectedRowHistoryFiltration_le ℱ ζ B lower hζ
    (fun t => (hBa t).measurable) hLower
  have hData (t : Time) : Measurable[H t] (reflectedRowHistory ζ B lower t) :=
    Measurable.of_comap_le le_rfl
  let X₀ (t : Time) (ω : Ω) := if t = 0 then ζ ω else X.path t ω
  have hPatch : ∀ᵐ ω ∂P, ∀ t, X₀ t ω = X.path t ω := by
    filter_upwards [hζPos] with ω hω t
    by_cases ht : t = 0
    · subst t
      rw [show X₀ 0 ω = ζ ω from ite_eq_left rfl, X.initial]
      exact (section4GeneralPositiveLabel_of_pos hω).symm
    · exact ite_eq_right ht
  have hXC : ∀ᵐ ω ∂P, Continuous (fun t => X₀ t ω) := by
    filter_upwards [hGeom,hPatch] with ω hG hX
    exact hG.1.congr fun t => (hX t).symm
  have hRepresent (t : Time) : ∃ f : Ω → ℝ, Measurable[H t] f ∧ f =ᵐ[P] X₀ t := by
    obtain ⟨g,hg,he⟩ := hCausal t
    let f (e : ReflectedRowHistory ℝ ℝ Unit t) := g (section4GeneralPositiveLabel e.1,e.2.1) ⟨t,le_rfl⟩
    have hf : Measurable f := (measurable_pi_apply _).comp
      (hg.comp ((measurable_section4GeneralPositiveLabel.comp measurable_fst).prodMk measurable_snd.fst))
    refine ⟨f ∘ reflectedRowHistory ζ B lower t, hf.comp (hData t), ?_⟩
    filter_upwards [he,hPatch] with ω h1 h2
    exact (h1 ⟨t,le_rfl⟩).trans (h2 t).symm
  have hInit : Measurable[H 0] (X₀ 0) := by
    simpa only [X₀, ite_true, Function.comp_def, reflectedRowHistory] using measurable_fst.comp (hData 0)
  obtain ⟨Y,hYA,hY0,hYEq,hYC⟩ := exists_raw_stronglyAdapted_indistinguishable P H X₀ hXC hRepresent hInit
  have hEq : ∀ᵐ ω ∂P, ∀ t, Y t ω = X.path t ω := by
    filter_upwards [hYEq,hPatch] with ω hY hX t
    exact (hY t).trans (hX t)
  have hStart : Y 0 = ζ := by simpa only [X₀,ite_true] using hY0
  have hYF : StronglyAdapted ℱ Y := fun t => (hYA t).mono (hH t)
  have hYGeom : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) ∧ ∀ t, 0 < Y t ω := by
    filter_upwards [hGeom,hEq,hYC] with ω hG hE hC
    exact ⟨hC,fun t => hE t ▸ hG.2 t⟩
  have hRaw (t : Time) : Measurable[naturalPast B t ⊔ MeasurableSpace.comap ζ inferInstance] (Y t) := by
    apply (hYA t).measurable.mono _ le_rfl
    apply Measurable.comap_le
    let m := naturalPast B t ⊔ MeasurableSpace.comap ζ inferInstance
    have hζm : Measurable[m] ζ :=
      (Measurable.of_comap_le le_rfl).mono (show MeasurableSpace.comap ζ inferInstance ≤ m from le_sup_right) le_rfl
    have hBm (s : Iic t) : Measurable[m] (B s.val) :=
      (measurable_naturalPast B s.property).mono (show naturalPast B t ≤ m from le_sup_left) le_rfl
    have hC : Measurable[m] (fun _ : Ω => fun _ : Iic t => ()) := measurable_const
    change Measurable[m] (fun ω => (ζ ω, (fun s : Iic t => B s.val ω), (fun _ : Iic t => ())))
    exact hζm.prodMk ((Measurable.of_eval hBm).prodMk hC)
  have hSum (T : Time) : TendstoInMeasure P (itoSum (fun s ω => Real.sqrt (2*D.a (Y s ω))) B T) atTop
      (fun ω => Y T ω - Y 0 ω - ∫ r in (0 : ℝ)..(T : ℝ),
        wideDrift D.a D.b (D.eigenfunction rate) (Y r.toNNReal ω)) := by
    obtain ⟨U,hU⟩ := hPrefix T
    have hUY : ∀ᵐ ω ∂P, ∀ t, Y t ω = U.path t ω := hU.symm ▸ hEq
    have hLeft (m : ℕ) : randomLeftSum B U.noise T m =ᵐ[P]
        itoSum (fun t ω => Real.sqrt (2*D.a (Y t ω))) B T m := by
      rw [itoSum_eq_randomLeftSum]
      filter_upwards [U.noise_prefix,hUY] with ω hσ hY
      simp only [randomLeftSum,simpleItoSum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hσ _ (uniformItoTime_le T m j (Nat.le_of_lt (Finset.mem_range.mp hj))),hY]
    apply (continuousLocalIto_leftSum_tendstoInMeasure hB ℱ hBa hind U.noise
      U.noise_adapted U.noise_continuous T).congr hLeft
    filter_upwards [U.integral_equation,U.drift_prefix,hUY] with ω hI hD hY
    rw [← hI T le_rfl, intervalIntegral.integral_of_le T.coe_nonneg, hY, hY]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hrT
    change U.drift r.toNNReal ω = wideDrift D.a D.b
      (D.eigenfunction rate) (Y r.toNNReal ω)
    rw [hD _ (Real.toNNReal_le_iff_le_coe.mpr hrT.2), hY]
  refine ⟨⟨Y,hStart,hYF,hRaw,hYGeom,?_,hSum,?_⟩⟩
  · have hOne := bottomInteriorTransition_mass_one_of_both_inaccessible F R
      zero_lt_one zero_lt_one zero_lt_one hL hU
    have hMarkov := section4GeneralBottom_hasMarkovLawIn X hOne (D.transitions rate)
      (fun t x => hrD.wideLifetimeKernelIdentification hr hI hcoef F R hNull t x)
    exact hMarkov.congr_ae_process
      (fun t => ((hYF t).mono (ℱ.le t)).measurable)
      (fun t => hEq.mono fun _ h => (h t).symm)
  · intro T
    obtain ⟨g,hg,he⟩ := hCausal T
    let f (p : ℝ × (Iic T → ℝ)) := g (section4GeneralPositiveLabel p.1,p.2)
    refine ⟨f,hg.comp ((measurable_section4GeneralPositiveLabel.comp measurable_fst).prodMk measurable_snd),?_⟩
    filter_upwards [he,hEq] with ω hF hX s
    exact (hF s).trans (hX s.val).symm

end MatrixBMDrift
