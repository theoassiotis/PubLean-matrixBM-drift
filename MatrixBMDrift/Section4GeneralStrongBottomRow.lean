module

public import MatrixBMDrift.Section4GeneralStrongBottom
public import MatrixBMDrift.Section4BesqBottomRow

/-! Exact general scalar bottom construction on the one-coordinate array
carrier, including the supplied density without global measurability assumptions. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory

namespace MatrixBMDrift

/-- Scalar densities transport to the one-coordinate row even when the
supplied real density is only measurable almost everywhere on the interior. -/
theorem section4GeneralScalarRow_hasDensityOn {μ : Measure ℝ} {f : ℝ → ℝ}
    (h : HasDensityOn μ volume (Ioi 0) f) :
    HasDensityOn (μ.map section4ScalarRowEquiv.symm) volume (positiveChamber 1)
      (fun y => f (y 0)) := by
  let e := section4ScalarRowEquiv
  have hvol : (volume : Measure (Row 1)).map e = volume :=
    (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).map_eq
  have hrestrict : ((volume : Measure (Row 1)).restrict (positiveChamber 1)).map e =
      volume.restrict (Ioi (0 : ℝ)) := by
    rw [section4ScalarRow_positiveChamber, ← hvol]
    ext A hA
    rw [Measure.map_apply e.measurable hA, Measure.restrict_apply (e.measurable hA),
      Measure.restrict_apply hA, Measure.map_apply e.measurable (hA.inter measurableSet_Ioi),
      preimage_inter]
  let g (x : ℝ) := max (h.1.mk f x) 0
  have hg : Measurable g := h.1.measurable_mk.max measurable_const
  have heq : f =ᵐ[volume.restrict (Ioi 0)] g := by
    filter_upwards [h.1.ae_eq_mk,h.2.1] with x hx hx0
    simp only [g,← hx,max_eq_left hx0]
  have hd := section4ScalarRow_hasDensityOn (h.congr_ae heq) hg (fun _ _ => le_max_right _ _)
  apply hd.congr_ae
  have heq' := heq.symm
  rw [← hrestrict] at heq'
  exact ae_of_ae_map e.measurable.aemeasurable heq'

/-- The scalar transformed transition is exactly the one-by-one
conditioned determinant, on the general supplied diffusion family. -/
theorem section4General_scalarRowSemigroup_hasDensity {D : DiffusionFamily}
    (hI : D.interval = Ioi 0) {rate : ℝ} (hrD : D.IsAdmissibleAt rate)
    {x : Row 1} (hx : x ∈ positiveChamber 1) {t : Time} (ht : 0 < t) :
    HasDensityOn ((section4ScalarRowSemigroup (D.transitions rate)).kernel t x)
      volume (positiveChamber 1)
      (generalConditionedDensity D.eigenfunction D.p (fun _ : Fin 1 => rate) t x) := by
  rw [section4ScalarRowSemigroup_kernel]
  have hd := (hrD.2.2.2 (x 0) (hI.ge (hx.1 0))).2.2.2 t ht
  rw [hI] at hd
  apply (section4GeneralScalarRow_hasDensityOn hd).congr_ae
  apply ae_of_all
  intro y
  simp only [generalConditionedDensity,determinantH,Fin.sum_univ_one,Matrix.det_fin_one,
    Matrix.of_apply]

/-- The constructed autonomous bottom on the row carrier used in the
alternating array, with a full path factor and its original driver. -/
theorem exists_section4GeneralStrongBottomRow
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (W : Time → Ω → Row 1) (hB : IsBrownianReal (fun t ω => W t ω 0) P)
    (ℱ : Filtration Time mΩ) (hWa : StronglyAdapted ℱ W)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => W t ω 0-W s ω 0) inferInstance) (ℱ s) P)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {rate : ℝ} (hr : 0 ≤ rate) (hrD : D.IsAdmissibleAt rate)
    (hYW : YamadaWatanabe D.a (wideDrift D.a D.b (D.eigenfunction rate)))
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (ζ : Ω → Row 1) (hζ : Measurable[ℱ 0] ζ) (hζPos : ∀ᵐ ω ∂P, ζ ω ∈ positiveChamber 1) :
    ∃ X : Time → Ω → Row 1,
      X 0 = ζ ∧ StronglyAdapted ℱ X ∧
      (∀ t, Measurable[naturalPast W t ⊔ MeasurableSpace.comap ζ inferInstance] (X t)) ∧
      (∀ᵐ ω ∂P, Continuous (fun t => X t ω) ∧ ∀ t, X t ω ∈ positiveChamber 1) ∧
      HasMarkovLawIn P X (section4ScalarRowSemigroup (D.transitions rate)) (fun s => ℱ s) ∧
      HasMarkovLaw P X (section4ScalarRowSemigroup (D.transitions rate)) ∧
      HasInteriorDensity (section4ScalarRowSemigroup (D.transitions rate))
        (generalConditionedDensity D.eigenfunction D.p (fun _ : Fin 1 => rate)) ∧
      (∀ i : Fin 1, ∀ T, TendstoInMeasure P
        (itoSum (fun s ω => Real.sqrt (2*D.a (X s ω i))) (fun s ω => W s ω i) T) atTop
        (fun ω => X T ω i - X 0 ω i - ∫ r in (0 : ℝ)..(T : ℝ),
          wideDrift D.a D.b (D.eigenfunction rate) (X r.toNNReal ω i))) ∧
      ∃ g : Row 1 × (Time → Row 1) → Time → Row 1, Measurable g ∧
        ∀ᵐ ω ∂P, g (ζ ω,fun t => W t ω) = fun t => X t ω := by
  let B (t : Time) (ω : Ω) := W t ω 0
  let ξ (ω : Ω) := ζ ω 0
  have hBa : StronglyAdapted ℱ B := fun s => (continuous_apply 0).comp_stronglyMeasurable (hWa s)
  obtain ⟨S⟩ := exists_section4GeneralStrongBottom hB ℱ hBa hind D hI hcoef hentrance hr hrD hYW hNull ξ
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
  · exact section4ScalarRowSemigroup_hasMarkovLawIn S.markov
  · apply (section4ScalarRowSemigroup_hasMarkovLawIn S.markov).mono
    intro t
    apply iSup_le
    intro u
    exact ((hA u.val).mono (ℱ.mono u.property)).measurable.comap_le
  · exact fun x hx t ht => section4General_scalarRowSemigroup_hasDensity hI hrD hx ht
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
