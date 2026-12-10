module

public import MatrixBMDrift.Section5RightEdgeArrayAdapterIto
public import MatrixBMDrift.Section5RightEdgeArrayAdapterStieltjes
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeChain

/-! The actual right edge of a supplied physical array is an ActualEdgeChain
on its original probability space, with its original Brownian drivers and
literal position and push readouts. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open MatrixBougerol.RelativeNullAugmentation
namespace MatrixBMDrift

/-- The only reindexing needed by the standalone edge API. -/
def section5RightEdgeArrayIndex {n : ℕ} (hn : 0<n) : Fin ((2*n-2)+1) → Level n :=
  Fin.cast (by omega)

def section5RightEdgeArrayReadout {n : ℕ} (hn : 0<n) (x : HalfArray n) : Row ((2*n-2)+1) :=
  fun i => section5RightEdge x (section5RightEdgeArrayIndex hn i)

@[fun_prop] theorem continuous_section5RightEdgeArrayReadout {n : ℕ} (hn : 0<n) :
    Continuous (section5RightEdgeArrayReadout hn) :=
  continuous_pi fun i => (continuous_apply (section5RightEdgeArrayIndex hn i)).comp continuous_section5RightEdge

/-- Any supplied initial array law, in particular a strict Gibbs law,
has its literal reindexed right-edge pushforward as standalone initial law. -/
theorem section5RightEdgeArray_initial_map
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0<n)
    {P : Measure Ω} {X₀ : Ω → HalfArray n} (hX₀ : Measurable X₀)
    {μ : Measure (HalfArray n)} (hInit : P.map X₀=μ) :
    P.map (fun ω => section5RightEdgeArrayReadout hn (X₀ ω))=
      μ.map (section5RightEdgeArrayReadout hn) := by
  rw [show (fun ω => section5RightEdgeArrayReadout hn (X₀ ω))=
    section5RightEdgeArrayReadout hn ∘ X₀ from rfl,
    ← Measure.map_map (continuous_section5RightEdgeArrayReadout hn).measurable hX₀,hInit]

/-- The true optional wall is exactly the preceding reindexed coordinate. -/
theorem section5RightEdgeArray_wall {n : ℕ} (hn : 0<n) (X : Time → HalfArray n)
    (i : Fin ((2*n-2)+1)) :
    section5RightEdgeWall X (section5RightEdgeArrayIndex hn i)=
      Fin.cases none (fun j => some (fun t => section5RightEdgeArrayReadout hn (X t) j.castSucc)) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [section5RightEdgeWall,section5RightEdgeArrayIndex]
  · have hj : (section5RightEdgeArrayIndex hn j.succ).val≠0 := by
      change j.val+1≠0
      omega
    rw [section5RightEdgeWall,dite_eq_right hj]
    apply congrArg some
    funext t
    unfold section5RightEdgeArrayReadout
    congr 1

/-- Original-space ActualEdgeChain extraction from the supplied array.
Interior regularity is used only for coefficient continuity and measurable
interior representatives. No existence, uniqueness or endpoint premise for
standalone edge equations is supplied. -/
theorem section5RightEdge_supplied_exists_actualChain
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} (hn : 0<n) {P : Measure Ω}
    {X W LP UP : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W LP UP a b)
    (regular : ∀ k, ScalarDiffusionRegularOn a (b k) (Ioi 0)) :
    letI : IsProbabilityMeasure P := hRef.1
    let B := fun i t ω => section5RightEdgeArrayReadout hn (W t ω) i
    ∃ (ℱ : Filtration Time mΩ) (hB : ∀ i, IsBrownianReal (B i) P)
      (hBa : ∀ i, StronglyAdapted ℱ (B i))
      (hind : ∀ i s t, s≤t → Indep
        (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
      (S : ActualEdgeChain hB hBa hind (Ioi 0) a
        (fun i => b (section5RightEdgeArrayIndex hn i)) false
        (fun ω => section5RightEdgeArrayReadout hn (X 0 ω))),
      S.path=(fun t ω => section5RightEdgeArrayReadout hn (X t ω)) ∧
      S.lowerPush=(fun t ω => section5RightEdgeArrayReadout hn (LP t ω)) ∧
      S.upperPush=(fun t ω => section5RightEdgeArrayReadout hn (UP t ω)) := by
  classical
  dsimp only
  let : IsProbabilityMeasure P := hRef.1
  let m := 2*n-2
  let e := section5RightEdgeArrayIndex hn
  let F := halfArrayDriverFiltration W (X 0) hRef.2.1 hRef.2.2.1
  let ℱ := section4StrongBesqBasis P W (X 0) hRef.2.1 hRef.2.2.1
  let Y := fun t ω => section5RightEdgeArrayReadout hn (X t ω)
  let A := fun t ω => section5RightEdgeArrayReadout hn (LP t ω)
  let C := fun t ω => section5RightEdgeArrayReadout hn (UP t ω)
  let B := fun i t ω => section5RightEdgeArrayReadout hn (W t ω) i
  have hB (i : Fin (m+1)) : IsBrownianReal (B i) P := (section5RightEdge_drivers hRef).1 (e i)
  have hBa (i : Fin (m+1)) : StronglyAdapted ℱ (B i) :=
    section4StrongBesqBasis_driver_adapted P W (X 0) hRef.2.1 hRef.2.2.1 (section5RightEdgeParticle (e i))
  have hind (i : Fin (m+1)) (s t : Time) (hst : s≤t) : Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P :=
    section4StrongBesqBasis_increment_indep W (X 0) hRef.2.1 hRef.2.2.1 hRef.2.2.2.1
      hRef.2.2.2.2.1 hRef.2.2.2.2.2.1 (section5RightEdgeParticle (e i)) hst
  have hRaw (Z : Time → Ω → HalfArray n)
      (hZ : ∀ t, Measurable[F t] (Z t)) : StronglyAdapted F (fun t ω => section5RightEdgeArrayReadout hn (Z t ω)) :=
    fun t => (continuous_section5RightEdgeArrayReadout hn).comp_stronglyMeasurable (hZ t).stronglyMeasurable
  have hYa0 : StronglyAdapted F Y := hRaw X (fun t => (hRef.2.2.2.2.2.2.1 t).1)
  have hAa0 : StronglyAdapted F A := hRaw LP (fun t => (hRef.2.2.2.2.2.2.1 t).2.1)
  have hCa0 : StronglyAdapted F C := hRaw UP (fun t => (hRef.2.2.2.2.2.2.1 t).2.2)
  have hYa : StronglyAdapted ℱ Y := stronglyAdapted_mono P F Y hYa0
  have hAa : StronglyAdapted ℱ A := stronglyAdapted_mono P F A hAa0
  have hCa : StronglyAdapted ℱ C := stronglyAdapted_mono P F C hCa0
  have hg := hRef.2.2.2.2.2.2.2.1
  have hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) := hg.mono fun _ h =>
    (continuous_section5RightEdgeArrayReadout hn).comp h.2.1
  have hYI : ∀ᵐ ω ∂P, ∀ t i, Y t ω i∈Ioi (0:ℝ) := hg.mono fun _ h t i =>
    (h.1 t).1 (e i) |>.1 (section5RightEdgeIndex (e i))
  have hReg : ∀ᵐ ω ∂P, ∀ i : Fin (m+1),
      IsWallRegulator (fun t => Y t ω i)
        (Fin.cases none (fun j => some (fun t => Y t ω j.castSucc)) i)
        (fun t => A t ω i) ∧ (∀ t, C t ω i=0) := by
    filter_upwards [section5RightEdge_regulators hRef] with ω h i
    have hi := h.2.2 (e i)
    rw [section5RightEdgeArray_wall hn (fun t => X t ω) i] at hi
    exact ⟨hi.1,hi.2.1⟩
  have hOrder : ∀ᵐ ω ∂P, ∀ t, Monotone (Y t ω) := by
    filter_upwards [section5RightEdge_regulators hRef] with ω h t i j hij
    exact (h.2.1 t).2 (by simpa only [e,section5RightEdgeArrayIndex,Fin.le_def,Fin.val_cast] using hij)
  have hAC (i : Fin (m+1)) : ∀ᵐ ω ∂P,
      (Continuous (fun t => A t ω i) ∧ Monotone (fun t => A t ω i)) ∧
      (Continuous (fun t => C t ω i) ∧ Monotone (fun t => C t ω i)) := hg.mono fun _ h =>
    ⟨⟨(h.2.2 (section5RightEdgeParticle (e i))).1.2.1,(h.2.2 (section5RightEdgeParticle (e i))).1.2.2.1⟩,
      ⟨(h.2.2 (section5RightEdgeParticle (e i))).2.2.1,(h.2.2 (section5RightEdgeParticle (e i))).2.2.2.1⟩⟩
  choose L hLm hLa hLc hLE using fun i : Fin (m+1) =>
    section5RightEdgeArrayAdapter_exists_stieltjes_version F (fun t ω => A t ω i)
      (fun t => (continuous_apply i).comp_stronglyMeasurable (hAa0 t)) ((hAC i).mono fun _ h => h.1)
  choose U hUm hUa hUc hUE using fun i : Fin (m+1) =>
    section5RightEdgeArrayAdapter_exists_stieltjes_version F (fun t ω => C t ω i)
      (fun t => (continuous_apply i).comp_stronglyMeasurable (hCa0 t)) ((hAC i).mono fun _ h => h.2)
  obtain ⟨V,hV,hVE⟩ := exists_measurable_lowerContinuousPath P Y
    (fun t => ((hYa0 t).mono (F.le t)).measurable) hYc
  let coord (i : Fin (m+1)) : C(Row (m+1),ℝ) := ⟨fun y => y i,continuous_apply i⟩
  let lower : Fin (m+1) → Ω → C(Time,ℝ) :=
    Fin.cases (fun ω => (coord 0).comp (V ω)-ContinuousMap.const _ 1)
      (fun j ω => (coord j.castSucc).comp (V ω))
  let upper (i : Fin (m+1)) (ω : Ω) : C(Time,ℝ) :=
    (coord i).comp (V ω)+ContinuousMap.const _ 1
  let K := fun i t ω => interiorCoefficient (Ioi 0) (fun z => Real.sqrt (2*a z)) (Y t ω i)
  let D := fun i t ω => interiorCoefficient (Ioi 0) (b (e i)) (Y t ω i)
  have hDriftA (i) : StronglyAdapted ℱ (D i) := fun t =>
    ((measurable_interiorCoefficient measurableSet_Ioi (regular (e i)).drift).comp
      ((continuous_apply i).comp_stronglyMeasurable (hYa t)).measurable).stronglyMeasurable
  have hDriftEq (i) : ∀ᵐ ω ∂P, ∀ t, D i t ω=b (e i) (Y t ω i) := hYI.mono fun _ h t =>
    interiorCoefficient_eq_of_mem _ (h t i)
  have hDriftC (i) : ∀ᵐ ω ∂P, Continuous (fun t => D i t ω) := by
    filter_upwards [hYc,hYI,hDriftEq i] with ω hc hi he
    exact ((regular (e i)).drift.comp_continuous ((continuous_apply i).comp hc) (fun t => hi t i)).congr
      (fun t => (he t).symm)
  have hItoSource := section5RightEdge_supplied_canonicalIto hRef regular
  dsimp only at hItoSource
  choose hKa hKc hPhysical hIto using fun i : Fin (m+1) => hItoSource (e i)
  have hPush0 : ∀ᵐ ω ∂P, ∀ i,
      A 0 ω i=0 ∧ C 0 ω i=0 := hg.mono fun _ h i =>
    ⟨(h.2.2 (section5RightEdgeParticle (e i))).1.1,(h.2.2 (section5RightEdgeParticle (e i))).2.1⟩
  have hLeftContact (i : Fin (m+1)) : ∀ᵐ ω ∂P,
      ∀ᵐ t ∂(L i ω).measure, Y t ω i=lower i ω t := by
    refine Fin.cases ?_ (fun j => ?_) i
    · filter_upwards [hReg,hLE 0] with ω hr hl
      have hz : L 0 ω=0 := by
        apply StieltjesFunction.ext
        intro t
        exact (hl t).trans ((hr 0).1.2.2.2.1 rfl t)
      rw [hz,StieltjesFunction.measure_zero]
      simp
    · filter_upwards [hReg,hLE j.succ,hVE,hYc] with ω hr hl hv hc
      have h := ((hr j.succ).1).stieltjes_ae_wall
        ((continuous_apply j.succ).comp hc) (by
          intro f hf
          simp only [Fin.cases_succ,Option.mem_some_iff] at hf
          subst f
          exact (continuous_apply j.castSucc).comp hc) (L j.succ ω) hl
      filter_upwards [h] with t ht
      rcases ht with ⟨f,hf,he⟩
      simp only [Fin.cases_succ,Option.mem_some_iff] at hf
      subst f
      change Y t ω j.succ=V ω t j.castSucc
      rw [hv t]
      exact he
  have hUpperZero : ∀ᵐ ω ∂P, ∀ i, U i ω=0 := by
    filter_upwards [hReg,ae_all_iff.mpr hUE] with ω hr hu i
    apply StieltjesFunction.ext
    intro t
    exact (hu i t).trans ((hr i).2 t)
  have hEquation (i) : ∀ᵐ ω ∂P, ∀ t,
      Y t ω i-Y 0 ω i-(∫ r in Ioc (0:ℝ) (t:ℝ), D i r.toNNReal ω)-
        (L i ω t-U i ω t)=continuousLocalIto (hB i) ℱ (hBa i) (hind i) (K i) (hKa i) (hKc i) t ω := by
    filter_upwards [hIto i,hDriftEq i,hLE i,hUE i] with ω he hd hl hu t
    have hi : (∫ r in Ioc (0:ℝ) (t:ℝ), D i r.toNNReal ω)=
        ∫ r in Ioc (0:ℝ) (t:ℝ), b (e i) (Y r.toNNReal ω i) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r _
      exact hd r.toNNReal
    rw [hi,hl t,hu t]
    have ht := he t
    change Y t ω i-Y 0 ω i-(∫ r in Ioc (0:ℝ) (t:ℝ), b (e i) (Y r.toNNReal ω i))-A t ω i+C t ω i=
      continuousLocalIto (hB i) ℱ (hBa i) (hind i) (K i) (hKa i) (hKc i) t ω at ht
    linarith only [ht]
  let eqn (r : Ω → Time) (i : Fin (m+1)) : ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun z => Real.sqrt (2*a z)) (b (e i)) (lower i) (upper i) r := {
    path := fun t ω => Y t ω i
    noise := K i
    drift := D i
    lowerPush := L i
    upperPush := U i
    adapted := fun t => (continuous_apply i).comp_stronglyMeasurable (hYa t)
    continuous_path := hYc.mono fun _ h => (continuous_apply i).comp h
    continuous_lower := ae_of_all _ (hLc i)
    continuous_upper := ae_of_all _ (hUc i)
    lower_zero := by filter_upwards [hLE i,hPush0] with ω he hz; exact (he 0).trans (hz i).1
    upper_zero := by filter_upwards [hUE i,hPush0] with ω he hz; exact (he 0).trans (hz i).2
    regulator_adapted := fun t => (hLa i t).sub (hUa i t)
    lower_bound := by
      filter_upwards [hVE,hOrder] with ω hv ho t _
      refine Fin.cases ?_ (fun j => ?_) i
      · change V ω t 0-1≤Y t ω 0
        rw [hv t]
        linarith
      · change V ω t j.castSucc≤Y t ω j.succ
        rw [hv t]
        exact ho t (Fin.castSucc_le_succ j)
    upper_bound := by
      filter_upwards [hVE] with ω hv t _
      change Y t ω i≤V ω t i+1
      rw [hv t]
      linarith
    lower_contact := (hLeftContact i).mono fun _ h => ae_restrict_of_ae h
    upper_contact := by
      filter_upwards [hUpperZero] with ω hz
      rw [hz i,StieltjesFunction.measure_zero,Measure.restrict_zero]
      simp
    noise_adapted := hKa i
    noise_continuous := hKc i
    drift_adapted := hDriftA i
    drift_continuous := hDriftC i
    drift_integrable := (hDriftC i).mono fun _ h s t => (h.comp continuous_real_toNNReal).intervalIntegrable s t
    noise_prefix := (hPhysical i).mono fun _ h t _ => h t
    drift_prefix := (hDriftEq i).mono fun _ h t _ => h t
    integral_equation := (hEquation i).mono fun _ h t _ => h t }
  let S : ActualEdgeChain hB hBa hind (Ioi 0) a (fun i => b (e i)) false (Y 0) := {
    path := Y
    adapted := hYa
    continuous := hYc
    initial := ae_of_all _ fun _ => rfl
    interior := hYI
    lowerPush := A
    upperPush := C
    lowerPush_adapted := hAa
    upperPush_adapted := hCa
    push_regular := by
      filter_upwards [ae_all_iff.mpr hAC,hPush0] with ω hc hz i
      exact ⟨⟨(hc i).1.1,(hc i).1.2,(hz i).1⟩,⟨(hc i).2.1,(hc i).2.2,(hz i).2⟩⟩
    finitePrefix := fun r => ⟨{
      lower := lower
      upper := upper
      equation := eqn r
      lower_adapted := hLa
      upper_adapted := hUa
      path_eq := ae_of_all _ fun _ _ _ _ => rfl
      push_eq := by
        filter_upwards [ae_all_iff.mpr hLE,ae_all_iff.mpr hUE] with ω hl hu t _ i
        exact ⟨hl i t,hu i t⟩
      base_walls := by
        filter_upwards [hVE] with ω hv t _
        exact ⟨by change V ω t 0-1=Y t ω 0-1; rw [hv t],
          by change V ω t 0+1=Y t ω 0+1; rw [hv t]⟩
      successor_walls := by
        filter_upwards [hVE] with ω hv t _ j
        exact ⟨by change V ω t j.castSucc=Y t ω j.castSucc; rw [hv t],
          by change V ω t j.succ+1=Y t ω j.succ+1; rw [hv t]⟩ }⟩ }
  exact ⟨ℱ,hB,hBa,hind,S,rfl,rfl,rfl⟩

end MatrixBMDrift
