module

public import MatrixBMDrift.WideBesqSemigroup
public import MatrixBMDrift.MarkovHistory
public import MatrixBMDrift.GaussianTilt

/-! Scalar laws expressed on the literal one-coordinate row carrier. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators

namespace MatrixBMDrift

/-- Evaluation of the unique row coordinate. -/
def section4ScalarRowEquiv : Row 1 ≃ᵐ ℝ :=
  MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)

@[simp] theorem section4ScalarRowEquiv_apply (x : Row 1) :
    section4ScalarRowEquiv x = x 0 := by
  change x default = x 0
  congr 1

@[simp] theorem section4ScalarRowEquiv_symm_apply (x : ℝ) (i : Fin 1) :
    section4ScalarRowEquiv.symm x i = x := rfl

/-- Change only the state carrier of a scalar semigroup. -/
def section4ScalarRowSemigroup (Q : MarkovSemigroup ℝ) : MarkovSemigroup (Row 1) where
  kernel t := ((Q.kernel t).map section4ScalarRowEquiv.symm).comap
    section4ScalarRowEquiv section4ScalarRowEquiv.measurable
  isMarkov t := by
    let : IsMarkovKernel (Q.kernel t) := Q.isMarkov t
    let : IsMarkovKernel ((Q.kernel t).map section4ScalarRowEquiv.symm) :=
      Kernel.IsMarkovKernel.map _ section4ScalarRowEquiv.symm.measurable
    exact Kernel.IsMarkovKernel.comap _ _
  zero := by
    rw [Q.zero]
    ext x A hA
    simp [Kernel.comap_apply, Kernel.map_apply _ section4ScalarRowEquiv.symm.measurable,
      Kernel.id_apply,
      show section4ScalarRowEquiv.symm (x 0) = x by
        simpa only [section4ScalarRowEquiv_apply] using section4ScalarRowEquiv.symm_apply_apply x]
  add s t := by
    ext x A hA
    rw [Kernel.comap_apply, Kernel.map_apply _ section4ScalarRowEquiv.symm.measurable,
      Q.add, Kernel.comp_apply, Measure.map_apply section4ScalarRowEquiv.symm.measurable hA,
      Measure.bind_apply (section4ScalarRowEquiv.symm.measurable hA) (Kernel.aemeasurable _),
      Kernel.comp_apply', Kernel.comap_apply,
      Kernel.map_apply _ section4ScalarRowEquiv.symm.measurable,
      lintegral_map]
    · congr 1
      funext y
      simp [Kernel.comap_apply, Kernel.map_apply _ section4ScalarRowEquiv.symm.measurable,
        Measure.map_apply section4ScalarRowEquiv.symm.measurable hA]
    · exact (Kernel.measurable_coe _ hA)
    · exact section4ScalarRowEquiv.symm.measurable
    · exact hA

theorem section4ScalarRowSemigroup_kernel (Q : MarkovSemigroup ℝ)
    (t : Time) (x : Row 1) :
    (section4ScalarRowSemigroup Q).kernel t x =
      (Q.kernel t (x 0)).map section4ScalarRowEquiv.symm := by
  simp [section4ScalarRowSemigroup, Kernel.comap_apply,
    Kernel.map_apply _ section4ScalarRowEquiv.symm.measurable]

theorem section4ScalarRow_positiveChamber :
    positiveChamber 1 = section4ScalarRowEquiv ⁻¹' Ioi (0 : ℝ) := by
  ext x
  change (∀ i, 0 < x i) ∧ StrictMono x ↔ 0 < section4ScalarRowEquiv x
  rw [section4ScalarRowEquiv_apply]
  exact ⟨fun h => h.1 0, fun h =>
    ⟨fun i => (show i = 0 from Subsingleton.elim _ _) ▸ h,
      fun i j hij => (hij.ne (Subsingleton.elim i j)).elim⟩⟩

theorem section4ScalarRowSemigroup_hasMarkovLawIn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Time → Ω → ℝ} {Q : MarkovSemigroup ℝ}
    {past : Time → MeasurableSpace Ω} (h : HasMarkovLawIn P X Q past) :
    HasMarkovLawIn P (fun t ω => section4ScalarRowEquiv.symm (X t ω))
      (section4ScalarRowSemigroup Q) past := by
  refine ⟨h.1,fun t => section4ScalarRowEquiv.symm.measurable.comp (h.2.1 t),?_⟩
  intro s t A D hA hD
  have he := h.2.2 s t A (section4ScalarRowEquiv.symm ⁻¹' D) hA
    (section4ScalarRowEquiv.symm.measurable hD)
  simp only [section4ScalarRowSemigroup_kernel, section4ScalarRowEquiv_symm_apply,
    Measure.map_apply section4ScalarRowEquiv.symm.measurable hD]
  exact he

theorem section4ScalarRowSemigroup_hasMarkovLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Time → Ω → ℝ} {Q : MarkovSemigroup ℝ}
    (h : HasMarkovLaw P X Q) :
    HasMarkovLaw P (fun t ω => section4ScalarRowEquiv.symm (X t ω))
      (section4ScalarRowSemigroup Q) := by
  apply (section4ScalarRowSemigroup_hasMarkovLawIn h).mono
  intro s
  apply iSup_le
  intro r
  exact (section4ScalarRowEquiv.symm.measurable.comp (measurable_naturalPast X r.2)).comap_le

/-- The literal one-by-one determinant in the conditioned density is the
scalar wide BESQ density. -/
theorem section4_generalConditionedDensity_one (ν : ℝ) (rate : Row 1)
    (t : Time) (x y : Row 1) :
    generalConditionedDensity (besselPhi ν) (besqDensity ν) rate t x y =
      wideBesqDensity ν (rate 0) t (x 0) (y 0) := by
  simp only [generalConditionedDensity, determinantH, Fin.sum_univ_one, Matrix.det_fin_one,
    Matrix.of_apply, wideBesqDensity]

/-- Scalar Lebesgue density transported by the unique coordinate, with the
product Lebesgue measure used in the row theorems. -/
theorem section4ScalarRow_hasDensityOn {μ : Measure ℝ} {f : ℝ → ℝ}
    (h : HasDensityOn μ volume (Ioi 0) f) (hf : Measurable f)
    (hpos : ∀ y > 0, 0 ≤ f y) :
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
  refine ⟨(hf.comp (measurable_pi_apply 0)).aemeasurable,?_,?_⟩
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure (Row 1)))
      (show MeasurableSet (positiveChamber 1) by
        rw [section4ScalarRow_positiveChamber]; exact e.measurable measurableSet_Ioi)] with y hy
    exact hpos _ (hy.1 0)
  · apply e.measurableEmbedding.map_injective
    rw [Measure.map_map e.measurable e.symm.measurable]
    have he : e ∘ e.symm = id := funext e.apply_symm_apply
    rw [he, Measure.map_id, h.2.2]
    change densityOn volume (Ioi 0) f =
      (densityOn volume (positiveChamber 1) (fun y => f (e y))).map e
    rw [densityOn, densityOn, map_withDensity_comp _ e e.measurable _ hf.ennreal_ofReal,
      hrestrict]

theorem section4_wideBesqRowSemigroup_hasDensity {ν rate : ℝ}
    (hν : 0 ≤ ν) (hr : 0 ≤ rate) {x : Row 1} (hx : x ∈ positiveChamber 1)
    (t : Time) (ht : 0 < t) :
    HasDensityOn ((section4ScalarRowSemigroup (wideBesqMarkovSemigroup ν rate hν hr)).kernel t x)
      volume (positiveChamber 1)
      (generalConditionedDensity (besselPhi ν) (besqDensity ν) (fun _ => rate) t x) := by
  rw [section4ScalarRowSemigroup_kernel]
  apply (section4ScalarRow_hasDensityOn
    (wideBesqMarkovSemigroup_hasDensity hν hr (hx.1 0).le t ht)
    (continuous_wideBesqDensity hν rate t (x 0)).measurable
    (fun y hy => (wideBesqDensity_pos hν hr (hx.1 0).le hy t ht).le)).congr_ae
  exact ae_of_all _ fun y => (section4_generalConditionedDensity_one ν (fun _ => rate) t x y).symm

end MatrixBMDrift
