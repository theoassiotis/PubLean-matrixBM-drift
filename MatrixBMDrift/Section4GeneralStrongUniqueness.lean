module

public import MatrixBMDrift.Section4BesqBottomCausal
public import MatrixBMDrift.Section4GeneralScalarRegularity

/-! Same-basis pathwise uniqueness for general Section 4 arrays. The actual
canonical scalar SDER comparison is independent of the BESQ model. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace MatrixBMDrift

theorem section4GeneralBottom_source
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (P : Measure Ω) (X W Kplus Kminus : Time → Ω → HalfArray n)
    (a b : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (parameter : ℕ → ℝ)
    (hReflected : IsReflectedHalfArray P X W Kplus Kminus a
      (levelDrift a b ψ
        (gibbsRatePrefix parameter n))) :
    IsBrownianReal (section4BesqBottom W) P ∧
    (∀ᵐ ω ∂P, Continuous (fun t => section4BesqBottom X t ω) ∧
      ∀ t, 0 < section4BesqBottom X t ω) ∧
    ∀ t, TendstoInMeasure P
      (itoSum (fun s ω => Real.sqrt (2*a (section4BesqBottom X s ω)))
        (section4BesqBottom W) t) atTop
      (fun ω => section4BesqBottom X t ω-section4BesqBottom X 0 ω-
        (∫ r in (0 : ℝ)..(t : ℝ),
          wideDrift a b (ψ (parameter 0))
            (section4BesqBottom X r.toNNReal ω))) := by
  rcases hReflected with ⟨hP,hW,hX0,hBrown,hInd,hFresh,hAdapt,hGeom,hSum⟩
  let j := section4Particle (by omega : 0 < 2*n-1) (halfArrayRow_width_even 0) 0
  have hRead (Y : Time → Ω → HalfArray n) :
      section4BesqBottom Y = fun t ω => Y t ω j.1 j.2 := by
    funext t ω
    exact section4BesqBottom_apply Y hn t ω
  refine ⟨?_,?_,?_⟩
  · rw [hRead W]
    exact hBrown j
  · filter_upwards [hGeom] with ω hω
    constructor
    · rw [hRead X]
      exact (continuous_apply j.2).comp ((continuous_apply j.1).comp hω.2.1)
    · intro t
      exact (section4Row_positiveChamber X (by omega) _ t ω (hω.1 t)).1 0
  · intro t
    have h := hSum j t
    apply h.congr
    · intro k
      exact ae_of_all _ fun ω => by simp only [hRead X, hRead W]
    · filter_upwards [hGeom] with ω hω
      have hz := section4_bottom_regulators_zero X Kplus Kminus hn ω hω.2.2 t 0
      change section4BesqBottom Kplus t ω = 0 ∧ section4BesqBottom Kminus t ω = 0 at hz
      have hd (z : ℝ) :
          levelDrift a b ψ
            (gibbsRatePrefix parameter n) j.1 z =
          wideDrift a b (ψ (parameter 0)) z :=
        section4_levelDrift_bottom hn _ _ _ _ z
      simp only [hRead X, hRead Kplus, hRead Kminus] at hz ⊢
      simp only [hd, hz.1, hz.2, sub_zero, add_zero]

theorem section4General_bottom_canonical
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (a b : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (parameter : ℕ → ℝ)
    (R : ScalarDiffusionRegularOn a (wideDrift a b (ψ (parameter 0))) (Ioi 0))
    {P : Measure Ω} [IsProbabilityMeasure P] {X W Kplus Kminus : Time → Ω → HalfArray n}
    (hRef : IsReflectedHalfArray P X W Kplus Kminus a
      (levelDrift a b ψ (gibbsRatePrefix parameter n))) :
    ∃ (V : Ω → Section4CanonicalRowPath 1 0) (hV : Measurable V),
      (∀ᵐ ω ∂P, ∀ t, V ω t =
        ((section4Row X 0 (halfArrayRow_width_even 0) t ω, fun _ => 1),
          0, 0, section4Row W 0 (halfArrayRow_width_even 0) t ω)) ∧
      @HasCanonicalReflectedSDER (Fin 1) (Fin 1) _ _ _ (P.map V)
        ((Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance)
        a (wideDrift a b (ψ (parameter 0)))
        (Ioi 0) section4BottomNoWalls := by
  have hSource := section4GeneralBottom_source hn P X W Kplus Kminus a b ψ parameter hRef
  obtain ⟨_, hXC, hSum⟩ := hSource
  obtain ⟨_, hW, hZ, hBs, hInd, hFresh, hAdapt, _, _⟩ := hRef
  let ℱ := halfArrayDriverFiltration W (X 0) hW hZ
  let Y := section4Row X 0 (halfArrayRow_width_even 0)
  let B := section4Row W 0 (halfArrayRow_width_even 0)
  let lower : Time → Ω → Row 1 := fun _ _ _ => 1
  let push : Time → Ω → Row 1 := fun _ _ _ => 0
  let walls := section4BottomNoWalls
  let j := section4Particle (by omega : 0 < 2*n-1) (halfArrayRow_width_even 0) 0
  have hY (t : Time) (ω : Ω) (i : Fin 1) : Y t ω i = section4BesqBottom X t ω := by
    rw [show i = 0 from Subsingleton.elim _ _]
    rfl
  have hDriver (t : Time) (ω : Ω) (i : Fin 1) : B t ω i = W t ω j.1 j.2 := by
    rw [show i = 0 from Subsingleton.elim _ _]
    exact section4BesqBottom_apply W hn t ω
  have hYa : StronglyAdapted ℱ Y :=
    fun t => (measurable_section4Row X _ (hAdapt t).1).stronglyMeasurable
  have hBa : StronglyAdapted ℱ B := by
    intro t
    have hw : Measurable[naturalPast W t] (W t) := measurable_naturalPast W le_rfl
    exact (measurable_section4Row W _ (hw.mono
      (show naturalPast W t ≤ ℱ t from le_sup_left) le_rfl)).stronglyMeasurable
  have hBrown (i : Fin 1) : IsBrownianReal (fun t ω => B t ω i) P := by
    simpa only [hDriver] using hBs j
  have hind (i : Fin 1) (s t : Time) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun ω => B t ω i - B s ω i) inferInstance) (ℱ s) P := by
    simp only [hDriver]
    exact halfArrayDriverFiltration_increment_indep W (X 0) hW hZ hBs hInd hFresh j hst
  have hReg (f : Time → ℝ) : IsWallRegulator f none (fun _ => 0) := by
    exact ⟨rfl, continuous_const, monotone_const, fun _ _ => rfl, by simp⟩
  have hV := exists_canonicalReflectedSDER_of_adapted (X := lower) (Y := Y) (W := B)
    (Kplus := push) (Kminus := push) walls R ℱ
    (fun _ => stronglyMeasurable_const) hYa hBa
    (fun _ => stronglyMeasurable_const) (fun _ => stronglyMeasurable_const) hBrown hind
    (ae_of_all _ fun _ => continuous_const)
  exact hV
    (by
      filter_upwards [hXC] with ω hω
      refine ⟨continuous_pi (fun i => by simpa only [hY] using hω.1),
        fun t => ⟨fun i => by simpa only [hY] using hω.2 t,
          fun i j _ => by simp only [hY, le_rfl]⟩, fun i => ?_⟩
      exact ⟨by simp [walls, section4BottomNoWalls],
        by simp [walls, section4BottomNoWalls], hReg _, hReg _⟩)
    (by
      intro i t
      change Fin 1 at i
      rw [show i = 0 from Subsingleton.elim _ _]
      have hBW : section4BesqBottom W = fun s ω => B s ω 0 := rfl
      simpa only [hY, hBW, push, sub_zero, add_zero] using hSum t)

theorem section4GeneralRow_agreement_of_supplied
    {Ω : Type*} [MeasurableSpace Ω] {n k l m r : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X X' W LP UP LP' UP' : Time → Ω → HalfArray n}
    {a : ℝ → ℝ} {b : Level n → ℝ → ℝ} {β : ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W LP UP a b)
    (hRef' : IsReflectedHalfArray P X' W LP' UP' a b)
    (hk : k < 2*n-1) (hl : l < 2*n-1) (hu : (k+2)/2 = m) (hd : (l+2)/2 = r+1)
    (hDrift : b ⟨k,hk⟩ = β)
    (walls : InterlacingWallIndices (Fin m) (Fin (r+1)))
    (R : ScalarDiffusionRegularOn a β (Ioi 0)) (hYW : YamadaWatanabe a β)
    (hBounds : ∀ᵐ ω ∂P, ∀ t,
      (∀ i j, walls.lower i = some j → section4Row X l hd t ω j ≤ section4Row X k hu t ω i) ∧
      (∀ i j, walls.upper i = some j → section4Row X k hu t ω i ≤ section4Row X l hd t ω j))
    (hBounds' : ∀ᵐ ω ∂P, ∀ t,
      (∀ i j, walls.lower i = some j → section4Row X' l hd t ω j ≤ section4Row X' k hu t ω i) ∧
      (∀ i j, walls.upper i = some j → section4Row X' k hu t ω i ≤ section4Row X' l hd t ω j))
    (hPush : ∀ᵐ ω ∂P, ∀ i,
      IsWallRegulator (fun t => section4Row X k hu t ω i)
        ((walls.lower i).map fun j t => section4Row X l hd t ω j)
        (fun t => section4Row LP k hu t ω i) ∧
      IsWallRegulator (fun t => section4Row X k hu t ω i)
        ((walls.upper i).map fun j t => section4Row X l hd t ω j)
        (fun t => section4Row UP k hu t ω i))
    (hPush' : ∀ᵐ ω ∂P, ∀ i,
      IsWallRegulator (fun t => section4Row X' k hu t ω i)
        ((walls.lower i).map fun j t => section4Row X' l hd t ω j)
        (fun t => section4Row LP' k hu t ω i) ∧
      IsWallRegulator (fun t => section4Row X' k hu t ω i)
        ((walls.upper i).map fun j t => section4Row X' l hd t ω j)
        (fun t => section4Row UP' k hu t ω i))
    (hStart : X 0 =ᵐ[P] X' 0)
    (hLower : ∀ᵐ ω ∂P, ∀ t, halfArrayRowProcess X l t ω = halfArrayRowProcess X' l t ω) :
    ∀ᵐ ω ∂P, ∀ t, halfArrayRowProcess X k t ω = halfArrayRowProcess X' k t ω := by
  obtain ⟨V,hV,hRead,hSDER⟩ := section4Row_canonical_of_supplied
    hRef hk hl hu hd hDrift walls R hBounds hPush
  obtain ⟨V',hV',hRead',hSDER'⟩ := section4Row_canonical_of_supplied
    hRef' hk hl hu hd hDrift walls R hBounds' hPush'
  obtain ⟨ρ,L,_,_,hρ,hLip,hNoise⟩ := hYW.pinnedCompatibility
  have hGeo : ∀ᵐ ω ∂P, Section4CanonicalAdmissibleWalls walls (V ω) := by
    filter_upwards [hRead,hBounds,hRef.2.2.2.2.2.2.2.1] with ω hR hWall hPath
    refine ⟨fun t => ?_, fun t => ?_⟩
    · rw [hR t]
      exact section4Row_positiveChamber X hl hd t ω (hPath.1 t)
    · rw [hR t]
      exact hWall t
  have hGeo' : ∀ᵐ ω ∂P, Section4CanonicalAdmissibleWalls walls (V' ω) := by
    filter_upwards [hRead',hBounds',hRef'.2.2.2.2.2.2.2.1] with ω hR hWall hPath
    refine ⟨fun t => ?_, fun t => ?_⟩
    · rw [hR t]
      exact section4Row_positiveChamber X' hl hd t ω (hPath.1 t)
    · rw [hR t]
      exact hWall t
  have hInputs : ∀ᵐ ω ∂P, (V ω 0).1.1 = (V' ω 0).1.1 ∧
      ∀ t, (V ω t).1.2 = (V' ω t).1.2 ∧ (V ω t).2.2.2 = (V' ω t).2.2.2 := by
    filter_upwards [hRead,hRead',hStart,hLower] with ω hR hR' h0 hL
    refine ⟨?_,fun t => ?_⟩
    · rw [hR 0,hR' 0]
      exact congrArg (fun z => halfArrayRowEquiv hu (halfArrayRow z k)) h0
    · rw [hR t,hR' t]
      exact ⟨congrArg (halfArrayRowEquiv hd) (hL t),rfl⟩
  have hEq := section4Canonical_path_agreement R L 2 hLip hρ
    (fun z hz z' hz' _ => hNoise z hz z' hz') walls V V' hV hV' hSDER hSDER' hGeo hGeo' hInputs
  filter_upwards [hEq,hRead,hRead'] with ω he hR hR' t
  have h := he t
  rw [hR t,hR' t] at h
  exact (halfArrayRowEquiv hu).injective h

theorem section4General_supplied_bottom_agreement
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (a b : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (parameter : ℕ → ℝ)
    (R : ScalarDiffusionRegularOn a (wideDrift a b (ψ (parameter 0))) (Ioi 0))
    (hYW : YamadaWatanabe a (wideDrift a b (ψ (parameter 0))))
    {P : Measure Ω} [IsProbabilityMeasure P] {X X' W LP UP LP' UP' : Time → Ω → HalfArray n}
    (hRef : IsReflectedHalfArray P X W LP UP a
      (levelDrift a b ψ (gibbsRatePrefix parameter n)))
    (hRef' : IsReflectedHalfArray P X' W LP' UP' a
      (levelDrift a b ψ (gibbsRatePrefix parameter n)))
    (hStart : X 0 =ᵐ[P] X' 0) :
    ∀ᵐ ω ∂P, ∀ t, halfArrayRowProcess X 0 t ω = halfArrayRowProcess X' 0 t ω := by
  obtain ⟨V,hV,hRead,hSDER⟩ := section4General_bottom_canonical hn a b ψ parameter R hRef
  obtain ⟨V',hV',hRead',hSDER'⟩ := section4General_bottom_canonical hn a b ψ parameter R hRef'
  obtain ⟨ρ,L,_,_,hρ,hLip,hNoise⟩ := hYW.pinnedCompatibility
  have hInputs : ∀ᵐ ω ∂P, (V ω 0).1.1 = (V' ω 0).1.1 ∧
      ∀ t, (V ω t).1.2 = (V' ω t).1.2 ∧ (V ω t).2.2.2 = (V' ω t).2.2.2 := by
    filter_upwards [hRead,hRead',hStart] with ω hR hR' h0
    refine ⟨?_,fun t => ?_⟩
    · rw [hR 0,hR' 0]
      exact congrArg (fun z => halfArrayRowEquiv (halfArrayRow_width_even 0) (halfArrayRow z 0)) h0
    · rw [hR t,hR' t]
      exact ⟨rfl,rfl⟩
  have hEq := section4Canonical_path_agreement R L 2 hLip hρ
    (fun z hz z' hz' _ => hNoise z hz z' hz')
    section4BottomNoWalls V V' hV hV' hSDER hSDER'
    (section4_bottom_canonical_geometry (hRead.mono fun ω h t => by rw [h t]))
    (section4_bottom_canonical_geometry (hRead'.mono fun ω h t => by rw [h t]))
    hInputs
  filter_upwards [hEq,hRead,hRead'] with ω he hR hR' t
  have h := he t
  rw [hR t,hR' t] at h
  exact (halfArrayRowEquiv (halfArrayRow_width_even 0)).injective h

/-- Two supplied general Section 4 arrays on the same Brownian basis with the
same initial array have indistinguishable particle positions. -/
theorem section4General_supplied_array_pathwise_unique
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (parameter : ℕ → ℝ) (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (hYW : ∀ i : Fin n,
      let b := wideDrift D.a D.b (D.eigenfunction (parameter i.val))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z))
    {P : Measure Ω} {X X' W LP UP LP' UP' : Time → Ω → HalfArray n}
    (hRef : IsReflectedHalfArray P X W LP UP D.a
      (levelDrift D.a D.b D.eigenfunction (gibbsRatePrefix parameter n)))
    (hRef' : IsReflectedHalfArray P X' W LP' UP' D.a
      (levelDrift D.a D.b D.eigenfunction (gibbsRatePrefix parameter n)))
    (hStart : X 0 =ᵐ[P] X' 0) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = X' t ω := by
  let : IsProbabilityMeasure P := hRef.1
  have hRegs (i : Fin n) := hcoef.wideDrift_regularOn (hrD i) (hr0 i) hI
  have hRows (k : ℕ) (hk : k < 2*n-1) :
      ∀ᵐ ω ∂P, ∀ t, halfArrayRowProcess X k t ω = halfArrayRowProcess X' k t ω := by
    induction k with
    | zero => exact section4General_supplied_bottom_agreement hn D.a D.b D.eigenfunction parameter (hRegs ⟨0,hn⟩) (hYW ⟨0,hn⟩).1 hRef hRef' hStart
    | succ k ih =>
      have hLower := ih (by omega)
      have hGeom := hRef.2.2.2.2.2.2.2.1
      have hGeom' := hRef'.2.2.2.2.2.2.2.1
      by_cases hmod : k % 2 = 0
      · obtain ⟨m,rfl⟩ : ∃ m, k = 2*m := ⟨k/2,by omega⟩
        have hm : m+1 < n := by omega
        have hRate := hr0 ⟨m+1,hm⟩
        exact section4GeneralRow_agreement_of_supplied hRef hRef' hk (by omega)
          (halfArrayRow_width_odd m) (halfArrayRow_width_even m)
          (funext fun z => section4_levelDrift_odd hm hk _ _ _ parameter z)
          (InterlacingWallIndices.equal (m+1)) (hRegs ⟨m+1,hm⟩).dual
          (hYW ⟨m+1,hm⟩).2
          (hGeom.mono fun ω h t => (section4_equal_geometry X hm t ω (h.1 t)).2.2)
          (hGeom'.mono fun ω h t => (section4_equal_geometry X' hm t ω (h.1 t)).2.2)
          (hGeom.mono fun ω h => section4_equal_regulators X LP UP hm ω h.2.2)
          (hGeom'.mono fun ω h => section4_equal_regulators X' LP' UP' hm ω h.2.2)
          hStart hLower
      · obtain ⟨m,rfl⟩ : ∃ m, k = 2*m+1 := ⟨k/2,by omega⟩
        have hm : m+1 < n := by omega
        have hRate := hr0 ⟨m+1,hm⟩
        exact section4GeneralRow_agreement_of_supplied hRef hRef' hk (by omega)
          (halfArrayRow_width_even (m+1)) (halfArrayRow_width_odd m)
          (funext fun z => section4_levelDrift_next_even hm hk _ _ _ parameter z)
          (InterlacingWallIndices.unequal (m+1)) (hRegs ⟨m+1,hm⟩)
          (hYW ⟨m+1,hm⟩).1
          (hGeom.mono fun ω h t => (section4_unequal_geometry X hm t ω (h.1 t)).2.2)
          (hGeom'.mono fun ω h t => (section4_unequal_geometry X' hm t ω (h.1 t)).2.2)
          (hGeom.mono fun ω h => section4_unequal_regulators X LP UP hm ω h.2.2)
          (hGeom'.mono fun ω h => section4_unequal_regulators X' LP' UP' hm ω h.2.2)
          hStart hLower
  filter_upwards [ae_all_iff.mpr (fun k : Level n => hRows k.val k.isLt)] with ω hω t
  funext k i
  obtain ⟨k, hk⟩ := k
  obtain ⟨i, hi⟩ := i
  have he := congrFun (hω ⟨k,hk⟩ t) ⟨i,hi⟩
  simpa only [halfArrayRowProcess,halfArrayRow_of_lt _ _ hk] using he

end MatrixBMDrift
