module

public import MatrixBMDrift.Section5DegenerateArrayStrongBottom

/-! The constructed degenerate scalar bottom on the literal Row 1 carrier. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
namespace MatrixBMDrift

/-- The actual original-basis bottom row, with exact supplied initial row,
raw own-driver adaptation, full path factor and literal primal semigroup. -/
theorem exists_degenerateStrongBottomRow
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (W : Time → Ω → Row 1) (hB : IsBrownianReal (fun t ω => W t ω 0) P)
    (ℱ : Filtration Time mΩ) (hWa : StronglyAdapted ℱ W)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W t ω 0-W s ω 0) inferInstance) (ℱ s) P)
    {a b : ℝ → ℝ} (R : InterlacingDiffusions.ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (ζ : Ω → Row 1) (hζ : Measurable[ℱ 0] ζ) (hζPos : ∀ᵐ ω ∂P, ζ ω ∈ positiveChamber 1) :
    ∃ X : Time → Ω → Row 1,
      X 0=ζ ∧ StronglyAdapted ℱ X ∧
      (∀ t, Measurable[naturalPast W t ⊔ MeasurableSpace.comap ζ inferInstance] (X t)) ∧
      (∀ᵐ ω ∂P, Continuous (fun t => X t ω) ∧ ∀ t, X t ω ∈ positiveChamber 1) ∧
      HasMarkovLawIn P X (degenerateArrayPrimalSemigroup R hE 0) (fun s => ℱ s) ∧
      HasMarkovLaw P X (degenerateArrayPrimalSemigroup R hE 0) ∧
      HasInteriorDensity (degenerateArrayPrimalSemigroup R hE 0) (degenerateArrayPrimalDensity R 0) ∧
      (∀ i : Fin 1, ∀ T, TendstoInMeasure P
        (itoSum (fun s ω => Real.sqrt (2*a (X s ω i))) (fun s ω => W s ω i) T) atTop
        (fun ω => X T ω i-X 0 ω i-∫ r in (0 : ℝ)..(T : ℝ), b (X r.toNNReal ω i))) ∧
      ∃ g : Row 1 × (Time → Row 1) → Time → Row 1, Measurable g ∧
        ∀ᵐ ω ∂P, g (ζ ω,fun t => W t ω)=fun t => X t ω := by
  let B (t : Time) (ω : Ω) := W t ω 0
  let ξ (ω : Ω) := ζ ω 0
  have hBa : StronglyAdapted ℱ B := fun s => (continuous_apply 0).comp_stronglyMeasurable (hWa s)
  obtain ⟨S⟩ := exists_degenerateStrongBottom hB ℱ hBa hind R hE hNull ξ
    ((measurable_pi_apply 0).comp hζ) (hζPos.mono fun _ h => h.1 0)
  let e := section4ScalarRowEquiv
  let X (t : Time) (ω : Ω) := e.symm (S.path t ω)
  have hX (t : Time) (ω : Ω) (i : Fin 1) : X t ω i = S.path t ω :=
    section4ScalarRowEquiv_symm_apply _ _
  have hZ (ω : Ω) : ξ ω = e (ζ ω) := (section4ScalarRowEquiv_apply (ζ ω)).symm
  have hW (t : Time) (ω : Ω) : B t ω = e (W t ω) := (section4ScalarRowEquiv_apply (W t ω)).symm
  have hA : StronglyAdapted ℱ X := fun t =>
    (e.symm.measurable.comp (S.adapted t).measurable).stronglyMeasurable
  refine ⟨X, ?_, hA, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext ω
    change e.symm (S.path 0 ω) = ζ ω
    rw [S.initial,hZ,e.symm_apply_apply]
  · intro t
    apply e.symm.measurable.comp ((S.raw_adapted t).mono _ le_rfl)
    apply sup_le_sup
    · apply iSup_le
      intro u
      exact (MeasurableSpace.comap_le_comap_of_eq_comp (fun z : Row 1 => z 0) (measurable_pi_apply 0)
        (show B u.val = (fun z : Row 1 => z 0) ∘ W u.val from rfl)).trans
        (le_iSup (fun r : Iic t => MeasurableSpace.comap (W r.val) inferInstance) u)
    · exact MeasurableSpace.comap_le_comap_of_eq_comp (fun z : Row 1 => z 0) (measurable_pi_apply 0) (show
        ξ = (fun z : Row 1 => z 0) ∘ ζ from rfl)
  · filter_upwards [S.geometry] with ω h
    refine ⟨continuous_pi (fun i => by simpa only [hX] using h.1),fun t => ?_⟩
    refine ⟨fun i => (hX t ω i).symm ▸ h.2 t, fun i j hlt => ?_⟩
    exact (hlt.ne (Subsingleton.elim i j)).elim
  · exact S.markov
  · apply (S.markov).mono
    intro t
    apply iSup_le
    intro u
    exact ((hA u.val).mono (ℱ.mono u.property)).measurable.comap_le
  · exact degenerateArrayPrimalSemigroup_hasInteriorDensity R hE 0
  · intro i T
    rw [show i = 0 from Subsingleton.elim _ _]
    simpa only [hX, B] using S.itoSum_tendsto T
  · choose f hf he using S.prefix_factor
    let h (t : Time) : ℕ := ⌈t⌉₊
    let s (t : Time) : Iic (h t : Time) := ⟨t, Nat.le_ceil t⟩
    let g (p : Row 1 × (Time → Row 1)) (t : Time) :=
      e.symm (f (h t) (e p.1,fun u => e (p.2 u.val)) (s t))
    have hg : Measurable g := Measurable.of_eval fun t => e.symm.measurable.comp
      ((measurable_pi_apply _).comp ((hf (h t)).comp ((e.measurable.comp measurable_fst).prodMk
        (Measurable.of_eval fun u => e.measurable.comp ((measurable_pi_apply u.val).comp measurable_snd)))))
    refine ⟨g, hg, ?_⟩
    filter_upwards [ae_all_iff.mpr fun j : ℕ => he (j : Time)] with ω hω
    funext t
    change e.symm (f (h t) (e (ζ ω), fun u => e (W u.val ω)) (s t)) =
      e.symm (S.path t ω)
    simp only [← hZ, ← hW]
    exact congrArg e.symm (hω (h t) (s t))

end MatrixBMDrift
