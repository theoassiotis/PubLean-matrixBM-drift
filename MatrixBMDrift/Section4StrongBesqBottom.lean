module

public import MatrixBMDrift.Section4StrongRowBottom
public import MatrixBMDrift.Section4CausalVersions
public import MatrixBMDrift.Section4BesqBottomLaw
public import MatrixBMDrift.BesqSection4Unequal
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCausalReflectedRow

/-! The actual autonomous BESQ bottom on a supplied Brownian basis,
with a raw causal version that retains the supplied initial label exactly. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open LaguerreGeneral.Internal
open MatrixBougerol.InitiallyKnownItoReversal MatrixBougerol.CanonicalItoLeftSum

namespace MatrixBMDrift

structure StrongWideBesqBottom
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration Time mΩ) (B : Time → Ω → ℝ) (ζ : Ω → ℝ)
    {ν rate : ℝ} (hν : 0 ≤ ν) (hr : 0 ≤ rate) where
  path : Time → Ω → ℝ
  initial : path 0 = ζ
  adapted : StronglyAdapted ℱ path
  raw_adapted : ∀ t, Measurable[naturalPast B t ⊔ MeasurableSpace.comap ζ inferInstance] (path t)
  geometry : ∀ᵐ ω ∂P, Continuous (fun t => path t ω) ∧ ∀ t, 0 < path t ω
  markov : HasMarkovLawIn P path (wideBesqMarkovSemigroup ν rate hν hr) (fun s => ℱ s)
  itoSum_tendsto : ∀ T, TendstoInMeasure P
    (itoSum (fun s ω => Real.sqrt (2*(2*path s ω))) B T) atTop
    (fun ω => path T ω - path 0 ω - ∫ r in (0 : ℝ)..(T : ℝ),
      wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν rate) (path r.toNNReal ω))
  prefix_factor : ∀ T, ∃ g : ℝ × (Iic T → ℝ) → Iic T → ℝ, Measurable g ∧
    ∀ᵐ ω ∂P, ∀ s : Iic T, g (ζ ω,fun u => B u.val ω) s = path s.val ω

private def strictPositiveLabel (x : ℝ) : Ioi (0 : ℝ) :=
  ⟨if 0 < x then x else 1, by
    change 0 < (if 0 < x then x else 1)
    split
    · assumption
    · exact zero_lt_one⟩

private theorem measurable_strictPositiveLabel : Measurable strictPositiveLabel := by
  have h : Measurable (fun x : ℝ => if 0 < x then x else 1) :=
    measurable_id.ite measurableSet_Ioi measurable_const
  exact h.subtype_mk

private theorem strictPositiveLabel_of_pos {x : ℝ} (hx : 0 < x) : (strictPositiveLabel x).val = x := by
  change (if 0 < x then x else 1) = x
  exact ite_eq_left hx

/-- Construct the actual scalar bottom without imposing strictness on
exceptional initial samples. Its raw version retains their initial labels as
well, and is indistinguishable from the conservative strong solution. -/
theorem exists_strongWideBesqBottom
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Time → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration Time mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    {ν rate : ℝ} (hν : 0 ≤ ν) (hr : 0 ≤ rate)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (ζ : Ω → ℝ) (hζ : Measurable[ℱ 0] ζ) (hζPos : ∀ᵐ ω ∂P, 0 < ζ ω) :
    Nonempty (StrongWideBesqBottom P ℱ B ζ hν hr) := by
  classical
  let ξ := strictPositiveLabel ∘ ζ
  have hξ : Measurable[ℱ 0] ξ := measurable_strictPositiveLabel.comp hζ
  obtain ⟨_, _, X, hGeom, hPrefix, hCausal⟩ := exists_section4StrongBottom_of_regular
    hB ℱ hBa hind (wideBesq_regularOn hν hr) zero_lt_one zero_lt_one zero_lt_one
    (wideBesqUnequal_lowerSigma hν hr) (wideBesqUnequal_upperSigma hν hr) hNull ξ hξ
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
      exact (strictPositiveLabel_of_pos hω).symm
    · exact ite_eq_right ht
  have hXC : ∀ᵐ ω ∂P, Continuous (fun t => X₀ t ω) := by
    filter_upwards [hGeom,hPatch] with ω hG hX
    exact hG.1.congr fun t => (hX t).symm
  have hRepresent (t : Time) : ∃ f : Ω → ℝ, Measurable[H t] f ∧ f =ᵐ[P] X₀ t := by
    obtain ⟨g,hg,he⟩ := hCausal t
    let f (e : ReflectedRowHistory ℝ ℝ Unit t) := g (strictPositiveLabel e.1,e.2.1) ⟨t,le_rfl⟩
    have hf : Measurable f := (measurable_pi_apply _).comp
      (hg.comp ((measurable_strictPositiveLabel.comp measurable_fst).prodMk measurable_snd.fst))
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
  have hSum (T : Time) : TendstoInMeasure P (itoSum (fun s ω => Real.sqrt (2*(2*Y s ω))) B T) atTop
      (fun ω => Y T ω - Y 0 ω - ∫ r in (0 : ℝ)..(T : ℝ),
        wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν rate) (Y r.toNNReal ω)) := by
    obtain ⟨U,hU⟩ := hPrefix T
    have hUY : ∀ᵐ ω ∂P, ∀ t, Y t ω = U.path t ω := hU.symm ▸ hEq
    have hLeft (m : ℕ) : randomLeftSum B U.noise T m =ᵐ[P]
        itoSum (fun t ω => Real.sqrt (2*(2*Y t ω))) B T m := by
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
    change U.drift r.toNNReal ω = wideDrift (fun z => 2*z) (fun _ => 2*(ν+1))
      (besselPhi ν rate) (Y r.toNNReal ω)
    rw [hD _ (Real.toNNReal_le_iff_le_coe.mpr hrT.2), hY]
  refine ⟨⟨Y,hStart,hYF,hRaw,hYGeom,?_,hSum,?_⟩⟩
  · exact section4_wideBesq_supplied_hasMarkovLawIn hν hr hB ℱ hBa hind hYF hYGeom hSum
  · intro T
    obtain ⟨g,hg,he⟩ := hCausal T
    let f (p : ℝ × (Iic T → ℝ)) := g (strictPositiveLabel p.1,p.2)
    refine ⟨f,hg.comp ((measurable_strictPositiveLabel.comp measurable_fst).prodMk measurable_snd),?_⟩
    filter_upwards [he,hEq] with ω hF hX s
    exact (hF s).trans (hX s.val).symm

end MatrixBMDrift
