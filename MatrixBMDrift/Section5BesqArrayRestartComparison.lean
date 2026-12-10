module

public import MatrixBMDrift.Section5BesqArrayRestartCanonical
public import MatrixBMDrift.Section4GeneralStrongUniqueness
public import MatrixBMDrift.Section4BesqUniqueness

/-! Same-original-space comparison of filtered reflected arrays. The two
records may use different Brownian filtrations; no cross-space law theorem
or raw causality of the literal restarted path is assumed. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
namespace MatrixBMDrift

theorem section5Restart_row_agreement_of_filtered
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ 𝒢 : Filtration Time mΩ} {n k l m r : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X X' W LP UP LP' UP' : Time → Ω → HalfArray n}
    {a : ℝ → ℝ} {b : Level n → ℝ → ℝ} {β : ℝ → ℝ}
    (hRef : Section5FilteredArrayEquation P ℱ X W LP UP a b)
    (hRef' : Section5FilteredArrayEquation P 𝒢 X' W LP' UP' a b)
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
  obtain ⟨V,hV,hRead,hSDER⟩ := section5Restart_row_canonical_of_filtered
    hRef hk hl hu hd hDrift walls R hBounds hPush
  obtain ⟨V',hV',hRead',hSDER'⟩ := section5Restart_row_canonical_of_filtered
    hRef' hk hl hu hd hDrift walls R hBounds' hPush'
  obtain ⟨ρ,L,_,_,hρ,hLip,hNoise⟩ := hYW.pinnedCompatibility
  have hGeo : ∀ᵐ ω ∂P, Section4CanonicalAdmissibleWalls walls (V ω) := by
    filter_upwards [hRead,hBounds,hRef.geometry] with ω hR hWall hPath
    refine ⟨fun t => ?_, fun t => ?_⟩
    · rw [hR t]
      exact section4Row_positiveChamber X hl hd t ω (hPath.1 t)
    · rw [hR t]
      exact hWall t
  have hGeo' : ∀ᵐ ω ∂P, Section4CanonicalAdmissibleWalls walls (V' ω) := by
    filter_upwards [hRead',hBounds',hRef'.geometry] with ω hR hWall hPath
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


theorem section5Restart_bottom_agreement_of_filtered
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ 𝒢 : Filtration Time mΩ} {n : ℕ} (hn : 0 < n)
    {a : ℝ → ℝ} {b : Level n → ℝ → ℝ} {β : ℝ → ℝ}
    (hDrift : b ⟨0,by omega⟩=β)
    (R : ScalarDiffusionRegularOn a β (Ioi 0)) (hYW : YamadaWatanabe a β)
    {P : Measure Ω} [IsProbabilityMeasure P] {X X' W LP UP LP' UP' : Time → Ω → HalfArray n}
    (hRef : Section5FilteredArrayEquation P ℱ X W LP UP a b)
    (hRef' : Section5FilteredArrayEquation P 𝒢 X' W LP' UP' a b)
    (hStart : X 0 =ᵐ[P] X' 0) :
    ∀ᵐ ω ∂P, ∀ t, halfArrayRowProcess X 0 t ω = halfArrayRowProcess X' 0 t ω := by
  obtain ⟨V,hV,hRead,hSDER⟩ := section5Restart_bottom_canonical_of_filtered hn hRef hDrift R
  obtain ⟨V',hV',hRead',hSDER'⟩ := section5Restart_bottom_canonical_of_filtered hn hRef' hDrift R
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


/-- Two supplied wide BESQ arrays on the same Brownian basis with the
same initial array have indistinguishable particle positions. -/
theorem section5Restart_wideBesq_filtered_pathwise_unique
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ 𝒢 : Filtration Time mΩ} {n : ℕ} (hn : 0 < n)
    {ν : ℝ} (hν : 0 ≤ ν) (parameter : ℕ → ℝ)
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    {P : Measure Ω} [IsProbabilityMeasure P] {X X' W LP UP LP' UP' : Time → Ω → HalfArray n}
    (hRef : Section5FilteredArrayEquation P ℱ X W LP UP (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) (gibbsRatePrefix parameter n)))
    (hRef' : Section5FilteredArrayEquation P 𝒢 X' W LP' UP' (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) (gibbsRatePrefix parameter n)))
    (hStart : X 0 =ᵐ[P] X' 0) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = X' t ω := by
  have hRows (k : ℕ) (hk : k < 2*n-1) :
      ∀ᵐ ω ∂P, ∀ t, halfArrayRowProcess X k t ω = halfArrayRowProcess X' k t ω := by
    induction k with
    | zero =>
      exact section5Restart_bottom_agreement_of_filtered hn
        (funext fun z => section4_levelDrift_bottom hn _ _ _ parameter z)
        (wideBesq_regularOn hν (hr0 ⟨0,hn⟩)) (yamadaWatanabe_wideBessel hν (hr0 ⟨0,hn⟩)).1
        hRef hRef' hStart
    | succ k ih =>
      have hLower := ih (by omega)
      have hGeom := hRef.geometry
      have hGeom' := hRef'.geometry
      by_cases hmod : k % 2 = 0
      · obtain ⟨m,rfl⟩ : ∃ m, k = 2*m := ⟨k/2,by omega⟩
        have hm : m+1 < n := by omega
        have hRate := hr0 ⟨m+1,hm⟩
        exact section5Restart_row_agreement_of_filtered hRef hRef' hk (by omega)
          (halfArrayRow_width_odd m) (halfArrayRow_width_even m)
          (funext fun z => section4_levelDrift_odd hm hk _ _ _ parameter z)
          (InterlacingWallIndices.equal (m+1)) (wideBesqDual_regularOn hν hRate)
          (yamadaWatanabe_wideBessel hν hRate).2
          (hGeom.mono fun ω h t => (section4_equal_geometry X hm t ω (h.1 t)).2.2)
          (hGeom'.mono fun ω h t => (section4_equal_geometry X' hm t ω (h.1 t)).2.2)
          (hGeom.mono fun ω h => section4_equal_regulators X LP UP hm ω h.2.2)
          (hGeom'.mono fun ω h => section4_equal_regulators X' LP' UP' hm ω h.2.2)
          hStart hLower
      · obtain ⟨m,rfl⟩ : ∃ m, k = 2*m+1 := ⟨k/2,by omega⟩
        have hm : m+1 < n := by omega
        have hRate := hr0 ⟨m+1,hm⟩
        exact section5Restart_row_agreement_of_filtered hRef hRef' hk (by omega)
          (halfArrayRow_width_even (m+1)) (halfArrayRow_width_odd m)
          (funext fun z => section4_levelDrift_next_even hm hk _ _ _ parameter z)
          (InterlacingWallIndices.unequal (m+1)) (wideBesq_regularOn hν hRate)
          (yamadaWatanabe_wideBessel hν hRate).1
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
