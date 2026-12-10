module

public import MatrixBMDrift.Section4GeneralStrongBottomRow
public import MatrixBMDrift.Section4GeneralStrongCausal
public import MatrixBMDrift.Section4StrongBesqBasis

/-! The actual supplied bottom row has the admissible scalar Markov law.
The comparison retains its original initial state and Brownian driver. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace MatrixBMDrift

/-- The scalar bottom law on the literal one-coordinate row carrier. -/
theorem section4General_supplied_bottom_row_law
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ) (hr : 0 ≤ parameter 0) (hrD : D.IsAdmissibleAt (parameter 0))
    (hYW : YamadaWatanabe D.a (wideDrift D.a D.b (D.eigenfunction (parameter 0))))
    {P : Measure Ω} [IsProbabilityMeasure P] {X W Kplus Kminus : Time → Ω → HalfArray n}
    (hRef : IsReflectedHalfArray P X W Kplus Kminus D.a
      (levelDrift D.a D.b D.eigenfunction (gibbsRatePrefix parameter n))) :
    HasMarkovLaw P (section4Row X 0 (halfArrayRow_width_even 0))
        (section4ScalarRowSemigroup (D.transitions (parameter 0))) ∧
      HasInteriorDensity (section4ScalarRowSemigroup (D.transitions (parameter 0)))
        (generalConditionedDensity D.eigenfunction D.p (gibbsRatePrefix parameter 1)) := by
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
  obtain ⟨U,hU0,hUa,_,hUG,hUMarkov,_,hDensity,hUSum,_⟩ :=
    exists_section4GeneralStrongBottomRow B (hBrown 0) ℱ hBa (hind 0)
      D hI hcoef hentrance hr hrD hYW
      (section4StrongBesqBasis_null_initial P W (X 0) hW hX₀) (Y 0) hζ hζPos
  let R := hcoef.wideDrift_regularOn hrD hr hI
  obtain ⟨V,hV,hRead,hSDER⟩ := section4General_bottom_canonical hn D.a D.b
    D.eigenfunction parameter R hRef
  let lower : Time → Ω → Row 1 := fun _ _ _ => 1
  let push : Time → Ω → Row 1 := fun _ _ _ => 0
  have hReg (f : Time → ℝ) : IsWallRegulator f none (fun _ => 0) :=
    ⟨rfl,continuous_const,monotone_const,fun _ _ => rfl,by simp⟩
  have hV' := exists_canonicalReflectedSDER_of_adapted (X := lower) (Y := U) (W := B)
    (Kplus := push) (Kminus := push) section4BottomNoWalls R ℱ
    (fun _ => stronglyMeasurable_const) hUa hBa
    (fun _ => stronglyMeasurable_const) (fun _ => stronglyMeasurable_const) hBrown hind
    (ae_of_all _ fun _ => continuous_const)
  obtain ⟨V',hV',hRead',hSDER'⟩ := hV'
    (by
      filter_upwards [hUG] with ω hω
      refine ⟨hω.1,fun t => ⟨(hω.2 t).1,fun i j _ => ?_⟩,fun i => ?_⟩
      · rw [Subsingleton.elim i j]
      · exact ⟨by simp [section4BottomNoWalls],by simp [section4BottomNoWalls],hReg _,hReg _⟩)
    (by
      intro i t
      simpa only [push,Pi.zero_apply,sub_zero,add_zero] using hUSum i t)
  have hInputs : ∀ᵐ ω ∂P, (V ω 0).1.1 = (V' ω 0).1.1 ∧
      ∀ t, (V ω t).1.2 = (V' ω t).1.2 ∧ (V ω t).2.2.2 = (V' ω t).2.2.2 := by
    filter_upwards [hRead,hRead'] with ω hR hR'
    refine ⟨?_,fun t => ?_⟩
    · rw [hR 0,hR' 0,hU0]
    · rw [hR t,hR' t]
      exact ⟨rfl,rfl⟩
  obtain ⟨ρ,L,_,_,hρ,hLip,hNoise⟩ := hYW.pinnedCompatibility
  have hEq := section4Canonical_path_agreement R L 2 hLip hρ
    (fun z hz z' hz' _ => hNoise z hz z' hz') section4BottomNoWalls V V' hV hV' hSDER hSDER'
    (section4_bottom_canonical_geometry (hRead.mono fun ω h t => by rw [h t]))
    (section4_bottom_canonical_geometry (hRead'.mono fun ω h t => by rw [h t])) hInputs
  have hYU : ∀ᵐ ω ∂P, ∀ t, Y t ω = U t ω := by
    filter_upwards [hEq,hRead,hRead'] with ω he hR hR' t
    have hh := he t
    rw [hR t,hR' t] at hh
    exact hh
  have hMarkov := hUMarkov.congr_ae_process
    (fun t => ((hXa t).mono (ℱ.le t)).measurable)
    (fun t => hYU.mono fun _ h => (h t).symm)
  refine ⟨hMarkov.mono ?_,?_⟩
  · intro t
    apply iSup_le
    intro u
    exact ((hXa u.val).mono (ℱ.mono u.property)).measurable.comap_le
  · have he : gibbsRatePrefix parameter 1 = fun _ => parameter 0 := by
      funext i
      rw [show i = 0 from Subsingleton.elim _ _]
      rfl
    rw [he]
    exact hDensity

end MatrixBMDrift
