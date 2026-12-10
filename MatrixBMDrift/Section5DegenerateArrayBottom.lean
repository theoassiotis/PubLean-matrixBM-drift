module

public import MatrixBMDrift.Section5DegenerateArrayBottomReference
public import MatrixBMDrift.Section4GeneralSuppliedBottom

/-! The supplied scalar bottom has the actual rank-one primal law. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw ContinuousPathHorizon
open LaguerreGeneral.Internal
open MatrixBougerol.InitiallyKnownItoReversal MatrixBougerol.CanonicalItoLeftSum
namespace MatrixBMDrift

theorem degenerateArray_supplied_bottom_row_law
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b) (hYW : YamadaWatanabe a b)
    {P : Measure Ω} [IsProbabilityMeasure P] {X W Kplus Kminus : Time → Ω → HalfArray n}
    (hRef : IsReflectedHalfArray P X W Kplus Kminus a (degenerateArrayDrift a b)) :
    HasMarkovLaw P (section4Row X 0 (halfArrayRow_width_even 0))
      (degenerateArrayPrimalSemigroup R hE 0) := by
  have hA := hRef
  obtain ⟨_,hW,hX₀,hB,hInd,hFresh,hAdapt,hGeom,_⟩ := hA
  let F₀ := halfArrayDriverFiltration W (X 0) hW hX₀
  let ℱ := section4StrongBesqBasis P W (X 0) hW hX₀
  let Y := section4Row X 0 (halfArrayRow_width_even 0)
  let B := section4Row W 0 (halfArrayRow_width_even 0)
  let j := section4Particle (by omega : 0 < 2*n-1) (halfArrayRow_width_even 0) 0
  have hDriver (t : Time) (ω : Ω) (i : Fin 1) : B t ω i = W t ω j.1 j.2 := by
    rw [show i = 0 from Subsingleton.elim _ _]
    exact section4BesqBottom_apply W hn t ω
  have hBrown (i : Fin 1) : IsBrownianReal (fun t ω => B t ω i) P := by
    simpa only [hDriver] using hB j
  have hBa : StronglyAdapted ℱ B := by
    intro t
    have hw : Measurable[F₀ t] (W t) :=
      (measurable_naturalPast W le_rfl).mono (show naturalPast W t ≤ F₀ t from le_sup_left) le_rfl
    exact ((measurable_section4Row W _ hw).mono
      (section4StrongBesqBasis_raw_le P W (X 0) hW hX₀ t) le_rfl).stronglyMeasurable
  have hXa : StronglyAdapted ℱ Y := fun t =>
    ((measurable_section4Row X _ (hAdapt t).1).mono
      (section4StrongBesqBasis_raw_le P W (X 0) hW hX₀ t) le_rfl).stronglyMeasurable
  have hind (i : Fin 1) (s t : Time) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun ω => B t ω i-B s ω i) inferInstance) (ℱ s) P := by
    simp only [hDriver]
    exact section4StrongBesqBasis_increment_indep W (X 0) hW hX₀ hB hInd hFresh j hst
  have hζ : Measurable[ℱ 0] (Y 0) := (hXa 0).measurable
  have hζPos : ∀ᵐ ω ∂P, Y 0 ω ∈ positiveChamber 1 := hGeom.mono fun ω h =>
    section4Row_positiveChamber X (by omega) _ 0 ω (h.1 0)
  let ξ : Ω → Ioi (0 : ℝ) := fun ω =>
    observationIn (⟨1,zero_lt_one⟩ : Ioi (0 : ℝ)) id (Y 0 ω 0)
  have hξ : Measurable[ℱ 0] ξ :=
    (measurable_observationIn measurableSet_Ioi ⟨1,zero_lt_one⟩ measurable_id).comp
      ((measurable_pi_apply 0).comp hζ)
  have hNull := section4StrongBesqBasis_null_initial P W (X 0) hW hX₀
  have hBoundary := hE.interlacing_nonregular_bounds R
  obtain ⟨E,F,U,hUG,hPrefix,_⟩ := exists_section4StrongBottom_of_regular
    (hBrown 0) ℱ (fun t => (continuous_apply 0).comp_stronglyMeasurable (hBa t))
    (hind 0) R zero_lt_one zero_lt_one zero_lt_one hBoundary.1 hBoundary.2.1 hNull ξ hξ
  have hOne := bottomInteriorTransition_mass_one_of_both_inaccessible F R
    zero_lt_one zero_lt_one zero_lt_one hBoundary.1 hBoundary.2.1
  let YU (t : Time) (ω : Ω) : Row 1 := fun _ => U.path t ω
  have hUa : StronglyAdapted ℱ YU := fun t =>
    (continuous_pi (fun _ : Fin 1 => (continuous_id : Continuous (fun x : ℝ => x)))).comp_stronglyMeasurable (U.adapted t)
  have hU0 : YU 0 =ᵐ[P] Y 0 := by
    filter_upwards [hζPos] with ω hω
    funext i
    change U.path 0 ω = Y 0 ω i
    rw [U.initial]
    change (observationIn (⟨1,zero_lt_one⟩ : Ioi (0 : ℝ)) id (Y 0 ω 0)).val = _
    rw [observationIn_coe_of_mem (⟨1,zero_lt_one⟩ : Ioi (0 : ℝ)) id (Y 0 ω 0) (hω.1 0)]
    rw [Subsingleton.elim i 0]
    rfl
  have hUMarkov := degenerateArray_bottomReference_hasMarkovLawIn (hBrown 0) ℱ
    (fun t => (continuous_apply 0).comp_stronglyMeasurable (hBa t)) (hind 0)
    F R hE hNull U hOne
  have hUSum (i : Fin 1) (T : Time) : TendstoInMeasure P
      (itoSum (fun s ω => Real.sqrt (2*a (YU s ω i))) (fun s ω => B s ω i) T) atTop
      (fun ω => YU T ω i-YU 0 ω i-∫ r in (0 : ℝ)..(T : ℝ), b (YU r.toNNReal ω i)) := by
    rw [show i = 0 from Subsingleton.elim _ _]
    obtain ⟨V,hV⟩ := hPrefix T
    have hUY : ∀ᵐ ω ∂P, ∀ t, YU t ω 0 = V.path t ω :=
      ae_of_all _ fun ω t => by change U.path t ω = V.path t ω; rw [hV]
    have hLeft (m : ℕ) : randomLeftSum (fun s ω => B s ω 0) V.noise T m =ᵐ[P]
        itoSum (fun t ω => Real.sqrt (2*a (YU t ω 0))) (fun s ω => B s ω 0) T m := by
      rw [itoSum_eq_randomLeftSum]
      filter_upwards [V.noise_prefix,hUY] with ω hσ hY
      simp only [randomLeftSum,simpleItoSum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hσ _ (uniformItoTime_le T m j (Nat.le_of_lt (Finset.mem_range.mp hj))),hY]
    apply (continuousLocalIto_leftSum_tendstoInMeasure (hBrown 0) ℱ
      (fun t => (continuous_apply 0).comp_stronglyMeasurable (hBa t)) (hind 0)
      V.noise V.noise_adapted V.noise_continuous T).congr hLeft
    filter_upwards [V.integral_equation,V.drift_prefix,hUY] with ω hI hD hY
    rw [← hI T le_rfl,intervalIntegral.integral_of_le T.coe_nonneg,hY,hY]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hrT
    change V.drift r.toNNReal ω = b (YU r.toNNReal ω 0)
    rw [hD _ (Real.toNNReal_le_iff_le_coe.mpr hrT.2),hY]
  obtain ⟨V,hV,hRead,hSDER⟩ := section4General_bottom_canonical hn a b
    (fun _ _ => 1) (fun _ => 0)
    (by rw [degenerateArray_wideDrift_one]; exact R)
    (degenerateArrayDrift_eq_levelDrift a b ▸ hRef)
  simp only [degenerateArray_wideDrift_one] at hSDER
  let lower : Time → Ω → Row 1 := fun _ _ _ => 1
  let push : Time → Ω → Row 1 := fun _ _ _ => 0
  have hReg (f : Time → ℝ) : IsWallRegulator f none (fun _ => 0) :=
    ⟨rfl,continuous_const,monotone_const,fun _ _ => rfl,by simp⟩
  have hV' := exists_canonicalReflectedSDER_of_adapted (X := lower) (Y := YU) (W := B)
    (Kplus := push) (Kminus := push) section4BottomNoWalls R ℱ
    (fun _ => stronglyMeasurable_const) hUa hBa
    (fun _ => stronglyMeasurable_const) (fun _ => stronglyMeasurable_const) hBrown hind
    (ae_of_all _ fun _ => continuous_const)
  obtain ⟨V',hV',hRead',hSDER'⟩ := hV'
    (by
      filter_upwards [hUG] with ω hω
      refine ⟨continuous_pi (fun _ => hω.1),fun t => ⟨fun _ => hω.2 t,fun i j hij => ?_⟩,fun i => ?_⟩
      · rw [Subsingleton.elim i j]
      · exact ⟨by simp [section4BottomNoWalls],by simp [section4BottomNoWalls],hReg _,hReg _⟩)
    (by
      intro i t
      simpa only [push,Pi.zero_apply,sub_zero,add_zero] using hUSum i t)
  have hInputs : ∀ᵐ ω ∂P, (V ω 0).1.1 = (V' ω 0).1.1 ∧
      ∀ t, (V ω t).1.2 = (V' ω t).1.2 ∧ (V ω t).2.2.2 = (V' ω t).2.2.2 := by
    filter_upwards [hRead,hRead',hU0] with ω hR hR' h0
    refine ⟨?_,fun t => ?_⟩
    · rw [hR 0,hR' 0]
      exact h0.symm
    · rw [hR t,hR' t]
      exact ⟨rfl,rfl⟩
  obtain ⟨ρ,L,_,_,hρ,hLip,hNoise⟩ := hYW.pinnedCompatibility
  have hEq := section4Canonical_path_agreement R L 2 hLip hρ
    (fun z hz z' hz' _ => hNoise z hz z' hz') section4BottomNoWalls V V' hV hV' hSDER hSDER'
    (section4_bottom_canonical_geometry (hRead.mono fun ω h t => by rw [h t]))
    (section4_bottom_canonical_geometry (hRead'.mono fun ω h t => by rw [h t])) hInputs
  have hYU : ∀ᵐ ω ∂P, ∀ t, Y t ω = YU t ω := by
    filter_upwards [hEq,hRead,hRead'] with ω he hR hR' t
    have hh := he t
    rw [hR t,hR' t] at hh
    exact hh
  have hM := hUMarkov.congr_ae_process
    (fun t => ((hXa t).mono (ℱ.le t)).measurable)
    (fun t => hYU.mono fun _ h => (h t).symm)
  exact hM.mono fun t => by
    apply iSup_le
    intro u
    exact ((hXa u.val).mono (ℱ.mono u.property)).measurable.comap_le

end MatrixBMDrift
