module

public import MatrixBMDrift.Section4BesqBottomIto
public import MatrixBMDrift.Section4ArrayCausalMaps
public import MatrixBMDrift.Section4CanonicalUniqueness

/-! The autonomous bottom row has a causal prefix factor on the original
supplied space. Both wall slots are empty, so the auxiliary lower input to
the canonical readout is constant. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw InterlacingDiffusions.Multilevel

namespace MatrixBMDrift

def section4BottomNoWalls : InterlacingWallIndices (Fin 1) (Fin 1) :=
  ⟨fun _ => none, fun _ => none, by simp⟩

/-- Record the original bottom equation on the same canonical carrier
as the upper-row equations, with neither a lower nor an upper wall. -/
theorem section4_wideBesq_bottom_canonical
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {ν : ℝ} (hν : 0 ≤ ν) (parameter : ℕ → ℝ) (hr : 0 ≤ parameter 0)
    {P : Measure Ω} [IsProbabilityMeasure P] {X W Kplus Kminus : Time → Ω → HalfArray n}
    (hRef : IsReflectedHalfArray P X W Kplus Kminus (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) (gibbsRatePrefix parameter n))) :
    ∃ (V : Ω → Section4CanonicalRowPath 1 0) (hV : Measurable V),
      (∀ᵐ ω ∂P, ∀ t, V ω t =
        ((section4Row X 0 (halfArrayRow_width_even 0) t ω, fun _ => 1),
          0, 0, section4Row W 0 (halfArrayRow_width_even 0) t ω)) ∧
      @HasCanonicalReflectedSDER (Fin 1) (Fin 1) _ _ _ (P.map V)
        ((Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance)
        (fun z => 2*z) (wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν (parameter 0)))
        (Ioi 0) section4BottomNoWalls := by
  have hSource := section4BesqBottom_source hn P X W Kplus Kminus ν parameter hRef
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
    (Kplus := push) (Kminus := push) walls (wideBesq_regularOn hν hr) ℱ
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

/-- A bottom record's auxiliary lower history is constantly one, and
both wall conditions are vacuous. -/
theorem section4_bottom_canonical_geometry {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {V : Ω → Section4CanonicalRowPath 1 0}
    (hRead : ∀ᵐ ω ∂P, ∀ t, (V ω t).1.2 = fun _ => 1) :
    ∀ᵐ ω ∂P, Section4CanonicalAdmissibleWalls section4BottomNoWalls (V ω) := by
  filter_upwards [hRead] with ω hω
  refine ⟨fun t => ?_, fun _ => by simp [section4BottomNoWalls]⟩
  rw [hω t]
  refine ⟨fun _ => zero_lt_one, ?_⟩
  intro i j hlt
  change Fin 1 at i j
  have he : i = j := @Subsingleton.elim (Fin 1) inferInstance i j
  exact (hlt.ne he).elim

/-- Recover the supplied bottom history from its actual initial state
and Brownian driver alone. -/
theorem wideBesq_array_bottomPrefixReadout
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {ν : ℝ} (hν : 0 ≤ ν) (parameter : ℕ → ℝ) (hr : 0 ≤ parameter 0)
    {P : Measure Ω} [IsProbabilityMeasure P] {X W Kplus Kminus : Time → Ω → HalfArray n}
    (hRef : IsReflectedHalfArray P X W Kplus Kminus (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) (gibbsRatePrefix parameter n)))
    (T : Time) :
    ∃ F : HalfArrayRow 0 × (Time → HalfArrayRow 0) → Iic T → HalfArrayRow 0,
      Measurable F ∧ ∀ᵐ ω ∂P,
        F (halfArrayRowProcess X 0 0 ω, halfArrayDriverPath W 0 ω) =
          fun s : Iic T => halfArrayRowProcess X 0 s.val ω := by
  obtain ⟨V, hV, hRead, hSDER⟩ := section4_wideBesq_bottom_canonical hn hν parameter hr hRef
  let : IsProbabilityMeasure (P.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  let Y := section4Row X 0 (halfArrayRow_width_even 0)
  let B := section4Row W 0 (halfArrayRow_width_even 0)
  let lower : Time → Ω → Row 1 := fun _ _ _ => 1
  let push : Time → Ω → Row 1 := fun _ _ => 0
  have hGeom := (ae_map_iff hV.aemeasurable
    (measurableSet_section4CanonicalAdmissibleWalls section4BottomNoWalls)).mpr
    (section4_bottom_canonical_geometry (hRead.mono fun ω h t => by rw [h t]))
  obtain ⟨ρ, L, _, _, hρ, hLip, hNoise⟩ := (yamadaWatanabe_wideBessel hν hr).1.pinnedCompatibility
  obtain ⟨F, hF, hEq⟩ := section4_original_prefixUpperReadout_of_canonical
    (wideBesq_regularOn hν hr) L 2 hLip hρ (fun z hz z' hz' _ => hNoise z hz z' hz')
    section4BottomNoWalls (P.map V) hSDER
      (hGeom.mono fun _ h t => ⟨(h.1 t).2, (h.1 t).1⟩) (hGeom.mono fun _ h => h.2)
      P V hV rfl Y lower push push B hRead T
  let e := halfArrayRowEquiv (halfArrayRow_width_even 0)
  let read (p : HalfArrayRow 0 × (Time → HalfArrayRow 0)) :
      (Iic T → Row 1) × (Row 1 × (Time → Row 1)) :=
    (fun _ _ => 1, e p.1, fun s => e (p.2 s))
  have hRead' : Measurable read := measurable_const.prodMk
    ((e.measurable.comp measurable_fst).prodMk
      (Measurable.of_eval fun s => e.measurable.comp ((measurable_pi_apply s).comp measurable_snd)))
  refine ⟨fun p s => e.symm (F (read p) s),
    Measurable.of_eval fun s => e.symm.measurable.comp ((measurable_pi_apply s).comp (hF.comp hRead')),
    ?_⟩
  filter_upwards [hEq] with ω hEq
  funext s
  exact (congrArg e.symm (congrFun hEq s)).trans (e.symm_apply_apply _)

end MatrixBMDrift
