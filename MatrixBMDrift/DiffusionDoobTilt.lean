module

public import MatrixBMDrift.ConditionedSpectral
public import MatrixBMDrift.MarkovHistory
public import MatrixBMDrift.GaussianTilt
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.Probability.Kernel.Composition.WithDensity
public import InterlacingDiffusions.Kernel.KilledDoobTransition

/-! Finite-horizon likelihoods for the scalar diffusion eigenfunction transforms.
The two admissible transition densities identify each transformed kernel row.
The pinned weighted-bind identity telescopes these row weights on chronological
cylinders, and projective-limit uniqueness identifies the observed horizon law.
A positive measurable extension supports the intermediate algebra; interval
support recovers the original eigenfunction in every final likelihood formula. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace MatrixBMDrift

theorem HasDensityOn.ae_mem {E : Type*} [MeasurableSpace E]
    {ν μ : Measure E} {I : Set E} {f : E → ℝ}
    (h : HasDensityOn ν μ I f) (hI : MeasurableSet I) : ∀ᵐ y ∂ν, y ∈ I := by
  rw [h.2.2]
  exact (ae_restrict_mem hI).filter_mono (Measure.AbsolutelyContinuous.ae_le
    (withDensity_absolutelyContinuous _ _))

/-- The zero-parameter transition is the untransformed scalar density. -/
theorem DiffusionFamily.IsAdmissibleAt.base_hasDensityOn
    {D : DiffusionFamily} (h0 : D.IsAdmissibleAt 0) {x : ℝ} (hx : x ∈ D.interval)
    {t : Time} (ht : 0 < t) :
    HasDensityOn ((D.transitions 0).kernel t x) volume D.interval (D.p t x) := by
  obtain ⟨c, hc, hψ⟩ := h0.1 rfl
  apply ((h0.2.2.2 x hx).2.2.2 t ht).congr_ae
  filter_upwards [ae_restrict_mem D.isOpen_interval.measurableSet] with y hy
  simp only [zero_mul, neg_zero, Real.exp_zero, hψ x hx, hψ y hy,
    div_self hc.ne', one_mul]

/-- A positive measurable extension is used only to avoid imposing any regularity
on the eigenfunction outside the scalar state interval. -/
noncomputable def extendedEigenfunction (D : DiffusionFamily) (r : ℝ) : ℝ → ℝ := by
  classical
  exact D.interval.piecewise (D.eigenfunction r) (fun _ => 1)

theorem DiffusionFamily.IsAdmissibleAt.measurable_extendedEigenfunction
    {D : DiffusionFamily} {r : ℝ} (hr : D.IsAdmissibleAt r) (hnonneg : 0 ≤ r) :
    Measurable (extendedEigenfunction D r) := by
  classical
  exact ((hr.eigenfunction_smooth_generator_on hnonneg D.isOpen_interval
    (Set.Subset.refl _)).1.continuousOn).measurable_piecewise continuousOn_const
      D.isOpen_interval.measurableSet

theorem DiffusionFamily.IsAdmissibleAt.extendedEigenfunction_pos
    {D : DiffusionFamily} {r : ℝ} (hr : D.IsAdmissibleAt r) (y : ℝ) :
    0 < extendedEigenfunction D r y := by
  classical
  by_cases hy : y ∈ D.interval
  · simpa [extendedEigenfunction, hy] using hr.2.2.1 y hy
  · simp [extendedEigenfunction, hy]

/-- The genuine transition row change of measure, with no assumptions outside
the scalar interval. -/
theorem DiffusionFamily.IsAdmissibleAt.kernel_withDensity
    {D : DiffusionFamily} (h0 : D.IsAdmissibleAt 0) {r : ℝ}
    (hr : D.IsAdmissibleAt r) (hnonneg : 0 ≤ r) {x : ℝ} (hx : x ∈ D.interval)
    (t : Time) :
    (((D.transitions 0).kernel t x).withDensity (fun y => ENNReal.ofReal
      (Real.exp (-r * (t : ℝ)) *
        (extendedEigenfunction D r y / D.eigenfunction r x)))) =
      (D.transitions r).kernel t x := by
  classical
  rcases eq_or_lt_of_le (show (0 : Time) ≤ t from zero_le) with ht | ht
  · subst t
    rw [(D.transitions 0).zero, (D.transitions r).zero]
    simp [Kernel.id_apply, dirac_withDensity, extendedEigenfunction, hx,
      (hr.2.2.1 x hx).ne']
  · have hb := h0.base_hasDensityOn hx ht
    have hd := (hr.2.2.2 x hx).2.2.2 t ht
    rw [hb.2.2, hd.2.2]
    unfold densityOn
    rw [← withDensity_mul₀ hb.1.ennreal_ofReal
      ((hr.measurable_extendedEigenfunction hnonneg).div_const _ |>.const_mul _ |>.ennreal_ofReal
        |>.aemeasurable)]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem D.isOpen_interval.measurableSet, hb.2.1] with y hy hp
    simp only [Pi.mul_apply, extendedEigenfunction, Set.piecewise_eq_of_mem _ _ _ hy]
    rw [← ENNReal.ofReal_mul hp]
    congr 1
    ring


noncomputable def scalarDoobH (D : DiffusionFamily) (r : ℝ) (y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (extendedEigenfunction D r y)

noncomputable def scalarDoobDecay (r : ℝ) (t : Time) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-r * (t : ℝ)))

noncomputable def scalarDoobWeight (D : DiffusionFamily) (r x : ℝ) (t : Time)
    (y : ℝ) : ℝ≥0∞ := scalarDoobDecay r t * scalarDoobH D r y / scalarDoobH D r x

theorem scalarDoobDecay_add (r : ℝ) (s t : Time) :
    scalarDoobDecay r (s+t) = scalarDoobDecay r s * scalarDoobDecay r t := by
  simp only [scalarDoobDecay, NNReal.coe_add, mul_add, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_nonneg _)]

theorem DiffusionFamily.IsAdmissibleAt.measurable_scalarDoobH
    {D : DiffusionFamily} {r : ℝ} (hr : D.IsAdmissibleAt r) (hnonneg : 0 ≤ r) :
    Measurable (scalarDoobH D r) :=
  (hr.measurable_extendedEigenfunction hnonneg).ennreal_ofReal

theorem DiffusionFamily.IsAdmissibleAt.scalarDoobH_pos_finite
    {D : DiffusionFamily} {r : ℝ} (hr : D.IsAdmissibleAt r) (y : ℝ) :
    0 < scalarDoobH D r y ∧ scalarDoobH D r y < ∞ :=
  ⟨ENNReal.ofReal_pos.mpr (hr.extendedEigenfunction_pos y), ENNReal.ofReal_lt_top⟩

theorem DiffusionFamily.IsAdmissibleAt.kernel_withDoobWeight
    {D : DiffusionFamily} (h0 : D.IsAdmissibleAt 0) {r : ℝ}
    (hr : D.IsAdmissibleAt r) (hnonneg : 0 ≤ r) {x : ℝ} (hx : x ∈ D.interval)
    (t : Time) :
    (((D.transitions 0).kernel t x).withDensity (scalarDoobWeight D r x t)) =
      (D.transitions r).kernel t x := by
  classical
  convert DiffusionFamily.IsAdmissibleAt.kernel_withDensity h0 hr hnonneg hx t using 2
  funext y
  simp only [scalarDoobWeight, scalarDoobDecay, scalarDoobH,
    ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_div_of_pos (hr.2.2.1 x hx),
    extendedEigenfunction, Set.piecewise_eq_of_mem _ _ _ hx, mul_div_assoc]


private def scalarCylinder {Ω E : Type*} (X : Time → Ω → E)
    (ts : List Time) (U : Time → Set E) : Set Ω := {ω | ∀ t ∈ ts, X t ω ∈ U t}

private theorem scalarCylinder_measurable_past {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] (X : Time → Ω → E)
    (ts : List Time) (s : Time) (hts : ∀ t ∈ ts, t ≤ s)
    (U : Time → Set E) (hU : ∀ t, MeasurableSet (U t)) :
    MeasurableSet[naturalPast X s] (scalarCylinder X ts U) := by
  classical
  have heq : scalarCylinder X ts U =
      ⋂ t ∈ ts.toFinset, X t ⁻¹' U t := by ext ω; simp [scalarCylinder]
  rw [heq]
  exact Finset.measurableSet_biInter _ (fun t ht =>
    measurable_naturalPast X (hts t (List.mem_toFinset.mp ht)) (hU t))

private theorem scalarCylinder_snoc {Ω E : Type*} (X : Time → Ω → E)
    (ts : List Time) (s : Time) (U : Time → Set E) :
    scalarCylinder X (ts ++ [s]) U = (X s ⁻¹' U s) ∩ scalarCylinder X ts U := by
  ext ω
  simp only [scalarCylinder, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
    List.mem_append, List.mem_singleton]
  constructor
  · intro h
    exact ⟨h s (Or.inr rfl), fun t ht => h t (Or.inl ht)⟩
  · intro h t ht
    rcases ht with ht | rfl
    · exact h.2 t ht
    · exact h.1


private theorem scalar_restricted_marginal_mem
    {D : DiffusionFamily} {r x : ℝ} (hr : D.IsAdmissibleAt r) (hx : x ∈ D.interval)
    (A : Set RealPath) (s : Time) :
    ∀ᵐ y ∂((D.paths r x).restrict A).map (fun w => w.val s), y ∈ D.interval := by
  have hm := (hr.2.2.2 x hx).2.1.2.1 s
  apply (ae_map_iff hm.aemeasurable D.isOpen_interval.measurableSet).mpr
  exact ae_restrict_of_ae ((hr.2.2.2 x hx).1.mono fun _ hw => hw.2 s)

private theorem scalar_weighted_bind
    {D : DiffusionFamily} (h0 : D.IsAdmissibleAt 0) {r : ℝ}
    (hr : D.IsAdmissibleAt r) (hnonneg : 0 ≤ r) (x : ℝ)
    (μ : Measure ℝ) (hμ : ∀ᵐ z ∂μ, z ∈ D.interval)
    {s t : Time} (hst : s ≤ t) :
    (μ.bind ((D.transitions 0).kernel (t-s))).withDensity (scalarDoobWeight D r x t) =
      (μ.withDensity (scalarDoobWeight D r x s)).bind ((D.transitions r).kernel (t-s)) := by
  let _ := (D.transitions 0).isMarkov (t-s)
  let _ := (D.transitions r).isMarkov (t-s)
  let H := scalarDoobH D r
  let η := (scalarDoobDecay r (t-s))⁻¹
  let C := scalarDoobDecay r s / H x
  have hh : Measurable H := hr.measurable_scalarDoobH hnonneg
  have hpos : ∀ y, 0 < H y ∧ H y < ∞ := hr.scalarDoobH_pos_finite
  have hw : (fun y => (C*η⁻¹)*H y) = scalarDoobWeight D r x t := by
    funext y
    dsimp [C, η, scalarDoobWeight]
    rw [inv_inv, show scalarDoobDecay r t =
      scalarDoobDecay r s * scalarDoobDecay r (t-s) from by
        rw [← scalarDoobDecay_add, add_tsub_cancel_of_le hst]]
    simp only [H, div_eq_mul_inv]
    ac_rfl
  have hws : (fun y => C*H y) = scalarDoobWeight D r x s := by
    funext y
    dsimp [C, scalarDoobWeight, H]
    simp only [div_eq_mul_inv]
    ac_rfl
  have he := InterlacingDiffusions.withDensity_bind_eq_bind_hTransform_of_positive
    μ ((D.transitions 0).kernel (t-s)) hh hpos η C
  rw [hw, hws] at he
  rw [he]
  apply Measure.bind_congr_right
  have hμ' : ∀ᵐ z ∂μ.withDensity (scalarDoobWeight D r x s), z ∈ D.interval :=
    hμ.filter_mono (Measure.AbsolutelyContinuous.ae_le (withDensity_absolutelyContinuous _ _))
  filter_upwards [hμ'] with z hz
  change (InterlacingDiffusions.weightedKernel ((D.transitions 0).kernel (t-s)) η⁻¹ H H) z = _
  unfold InterlacingDiffusions.weightedKernel
  rw [Kernel.withDensity_apply _ (InterlacingDiffusions.measurable_weight hh hh _)]
  simp only [η, inv_inv]
  exact DiffusionFamily.IsAdmissibleAt.kernel_withDoobWeight h0 hr hnonneg hz (t-s)

private theorem scalarCylinder_restrict_map_snoc {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω)
    (X : Time → Ω → E) (ts : List Time) (s : Time) (hX : Measurable (X s))
    (U : Time → Set E) (hU : MeasurableSet (U s)) :
    (P.restrict (scalarCylinder X (ts ++ [s]) U)).map (X s) =
      ((P.restrict (scalarCylinder X ts U)).map (X s)).restrict (U s) := by
  rw [scalarCylinder_snoc, ← Measure.restrict_restrict (hX hU),
    ← Measure.restrict_map hX hU]

private theorem scalar_cylinder_terminal_withDensity
    {D : DiffusionFamily} (h0 : D.IsAdmissibleAt 0) {r : ℝ}
    (hr : D.IsAdmissibleAt r) (hnonneg : 0 ≤ r) {x : ℝ} (hx : x ∈ D.interval)
    (ts : List Time) (hts : ts.Pairwise (· ≤ ·)) (t : Time)
    (hbefore : ∀ s ∈ ts, s ≤ t) (U : Time → Set ℝ) (hU : ∀ s, MeasurableSet (U s)) :
    (((D.paths 0 x).restrict (scalarCylinder (fun s w => w.val s) ts U)).map
      (fun w => w.val t)).withDensity (scalarDoobWeight D r x t) =
      ((D.paths r x).restrict (scalarCylinder (fun s w => w.val s) ts U)).map
        (fun w => w.val t) := by
  have hm0 := (h0.2.2.2 x hx).2.1
  have hmr := (hr.2.2.2 x hx).2.1
  induction ts using List.reverseRecOn generalizing t with
  | nil =>
    have hc : scalarCylinder (fun s (w : RealPath) => w.val s) [] U = Set.univ := by
      ext w; simp [scalarCylinder]
    simp only [hc, Measure.restrict_univ]
    rw [hm0.map_eq_kernel ((h0.2.2.2 x hx).1.mono fun _ hw => hw.1),
      hmr.map_eq_kernel ((hr.2.2.2 x hx).1.mono fun _ hw => hw.1)]
    exact DiffusionFamily.IsAdmissibleAt.kernel_withDoobWeight h0 hr hnonneg hx t
  | append_singleton ts s ih =>
    have hst : s ≤ t := hbefore s (by simp)
    have horder : ts.Pairwise (· ≤ ·) := (List.pairwise_append.mp hts).1
    have hbs : ∀ u ∈ ts, u ≤ s := fun u hu =>
      (List.pairwise_append.mp hts).2.2 u hu s (by simp)
    have hA : MeasurableSet[naturalPast (fun s (w : RealPath) => w.val s) s]
        (scalarCylinder (fun s w => w.val s) (ts ++ [s]) U) :=
      scalarCylinder_measurable_past _ _ _ (by
        intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hbs u hu
        · simpa only [List.mem_singleton.mp hu] using le_rfl) U hU
    rw [hm0.restrict_map_eq_bind hst _ hA, hmr.restrict_map_eq_bind hst _ hA,
      scalar_weighted_bind h0 hr hnonneg x _
        (scalar_restricted_marginal_mem h0 hx _ s) hst]
    apply congrArg (fun μ : Measure ℝ => μ.bind ((D.transitions r).kernel (t-s)))
    rw [scalarCylinder_restrict_map_snoc (D.paths 0 x) (fun s (w : RealPath) => w.val s)
        ts s (hm0.2.1 s) U (hU s),
      scalarCylinder_restrict_map_snoc (D.paths r x) (fun s (w : RealPath) => w.val s)
        ts s (hmr.2.1 s) U (hU s),
      ← restrict_withDensity (hU s), ih horder s hbs]

/-- The terminal Doob weight on the original scalar path space. -/
noncomputable def scalarDoobMeasure (D : DiffusionFamily) (r x : ℝ) (T : Time) :
    Measure RealPath :=
  (D.paths 0 x).withDensity (fun w => scalarDoobWeight D r x T (w.val T))

private theorem measurable_scalarDoobWeight
    {D : DiffusionFamily} {r : ℝ} (hr : D.IsAdmissibleAt r) (hnonneg : 0 ≤ r)
    (x : ℝ) (t : Time) : Measurable (scalarDoobWeight D r x t) :=
  (measurable_const.mul (hr.measurable_scalarDoobH hnonneg)).div_const _

private theorem scalarDoobMeasure_cylinder
    {D : DiffusionFamily} (h0 : D.IsAdmissibleAt 0) {r : ℝ}
    (hr : D.IsAdmissibleAt r) (hnonneg : 0 ≤ r) {x : ℝ} (hx : x ∈ D.interval)
    (ts : List Time) (hts : ts.Pairwise (· ≤ ·)) (T : Time)
    (hbefore : ∀ s ∈ ts, s ≤ T) (U : Time → Set ℝ) (hU : ∀ s, MeasurableSet (U s)) :
    scalarDoobMeasure D r x T (scalarCylinder (fun s w => w.val s) ts U) =
      D.paths r x (scalarCylinder (fun s w => w.val s) ts U) := by
  have hm0 := (h0.2.2.2 x hx).2.1
  have hmr := (hr.2.2.2 x hx).2.1
  have hC := naturalPast_le _ hm0.2.1 T _
    (scalarCylinder_measurable_past _ ts T hbefore U hU)
  have he := congrArg (fun μ : Measure ℝ => μ Set.univ)
    (scalar_cylinder_terminal_withDensity h0 hr hnonneg hx ts hts T hbefore U hU)
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_map (measurable_scalarDoobWeight hr hnonneg x T) (hm0.2.1 T),
    Measure.map_apply (hmr.2.1 T) MeasurableSet.univ] at he
  simpa only [scalarDoobMeasure, withDensity_apply _ hC, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] using he

theorem DiffusionFamily.IsAdmissibleAt.isProbabilityMeasure_scalarDoobMeasure
    {D : DiffusionFamily} (h0 : D.IsAdmissibleAt 0) {r : ℝ}
    (hr : D.IsAdmissibleAt r) (hnonneg : 0 ≤ r) {x : ℝ} (hx : x ∈ D.interval)
    (T : Time) : IsProbabilityMeasure (scalarDoobMeasure D r x T) := by
  let _ := (hr.2.2.2 x hx).2.1.1
  have he := scalarDoobMeasure_cylinder h0 hr hnonneg hx [] (by simp) T
    (by simp) (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
  have hc : scalarCylinder (fun s (w : RealPath) => w.val s) [] (fun _ => Set.univ) =
      Set.univ := by ext w; simp [scalarCylinder]
  constructor
  simpa only [hc, measure_univ] using he

/-- The scalar path observed up to a fixed finite horizon. -/
def scalarHorizonPath (T : Time) (w : RealPath) : Set.Iic T → ℝ := fun s => w.val s

theorem measurable_scalarHorizonPath (T : Time) : Measurable (scalarHorizonPath T) := by
  exact Measurable.of_eval fun s =>
    (measurable_pi_apply s.val).comp measurable_subtype_coe

private theorem scalarDoobMeasure_finite_rectangle
    {D : DiffusionFamily} (h0 : D.IsAdmissibleAt 0) {r : ℝ}
    (hr : D.IsAdmissibleAt r) (hnonneg : 0 ≤ r) {x : ℝ} (hx : x ∈ D.interval)
    (T : Time) (I : Finset (Set.Iic T)) (U : I → Set ℝ)
    (hU : ∀ i, MeasurableSet (U i)) :
    (scalarDoobMeasure D r x T).map (fun w => I.restrict (scalarHorizonPath T w))
        (Set.univ.pi U) =
      (D.paths r x).map (fun w => I.restrict (scalarHorizonPath T w)) (Set.univ.pi U) := by
  classical
  let J := I.image (fun s : Set.Iic T => (s : Time))
  let V : Time → Set ℝ := fun t => if ht : t ≤ T then
    if hi : (⟨t, ht⟩ : Set.Iic T) ∈ I then U ⟨⟨t, ht⟩, hi⟩ else Set.univ else Set.univ
  have hV : ∀ t, MeasurableSet (V t) := by
    intro t
    dsimp [V]
    split_ifs <;> first | apply hU | exact MeasurableSet.univ
  have hbefore : ∀ t ∈ J.sort (· ≤ ·), t ≤ T := by
    intro t ht
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ((J.mem_sort (· ≤ ·)).mp ht)
    exact s.property
  have heq : (fun w => I.restrict (scalarHorizonPath T w)) ⁻¹' (Set.univ.pi U) =
      scalarCylinder (fun s w => w.val s) (J.sort (· ≤ ·)) V := by
    ext w
    simp only [Set.mem_preimage, Set.mem_univ_pi, scalarCylinder, Set.mem_ofPred_eq]
    constructor
    · intro hw t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ((J.mem_sort (· ≤ ·)).mp ht)
      have hsT : (s : Time) ≤ T := s.property
      simpa only [V, dite_eq_left hsT, dite_eq_left hs, scalarHorizonPath,
        Finset.restrict_def] using hw ⟨s, hs⟩
    · intro hw i
      have hi : (i.val : Time) ∈ J.sort (· ≤ ·) :=
        (J.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨i.val, i.property, rfl⟩)
      have hiT : (i.val : Time) ≤ T := i.val.property
      simpa only [V, dite_eq_left hiT, dite_eq_left i.property, scalarHorizonPath,
        Finset.restrict_def] using hw _ hi
  have hm : Measurable (fun w => I.restrict (scalarHorizonPath T w)) :=
    (Finset.measurable_restrict I).comp (measurable_scalarHorizonPath T)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hU),
    Measure.map_apply hm (MeasurableSet.univ_pi hU), heq]
  exact scalarDoobMeasure_cylinder h0 hr hnonneg hx _ (J.pairwise_sort _) T hbefore V hV

/-- The supplied tilted diffusion and the terminally weighted base law have
the same full finite-horizon path law. -/
theorem DiffusionFamily.IsAdmissibleAt.map_scalarDoobMeasure_horizon
    {D : DiffusionFamily} (h0 : D.IsAdmissibleAt 0) {r : ℝ}
    (hr : D.IsAdmissibleAt r) (hnonneg : 0 ≤ r) {x : ℝ} (hx : x ∈ D.interval)
    (T : Time) :
    (scalarDoobMeasure D r x T).map (scalarHorizonPath T) =
      (D.paths r x).map (scalarHorizonPath T) := by
  classical
  let _ := DiffusionFamily.IsAdmissibleAt.isProbabilityMeasure_scalarDoobMeasure
    h0 hr hnonneg hx T
  let _ := (hr.2.2.2 x hx).2.1.1
  let ν : (I : Finset (Set.Iic T)) → Measure (I → ℝ) := fun I =>
    (D.paths r x).map (fun w => I.restrict (scalarHorizonPath T w))
  have : ∀ I, IsFiniteMeasure (ν I) := fun I => inferInstanceAs
    (IsFiniteMeasure ((D.paths r x).map (fun w => I.restrict (scalarHorizonPath T w))))
  have hν : IsProjectiveLimit ((D.paths r x).map (scalarHorizonPath T)) ν :=
    isProjectiveLimit_map (measurable_scalarHorizonPath T).aemeasurable
  apply IsProjectiveLimit.unique (P := ν) ?_ hν
  intro I
  rw [Measure.map_map (Finset.measurable_restrict I) (measurable_scalarHorizonPath T)]
  apply ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi
  · rintro S ⟨U, hU, rfl⟩
    exact scalarDoobMeasure_finite_rectangle h0 hr hnonneg hx T I U
      (fun i => hU i (Set.mem_univ _))
  · simp [ν]

private theorem scalarDoobWeight_eq_of_mem
    {D : DiffusionFamily} {r x y : ℝ} (hr : D.IsAdmissibleAt r)
    (hx : x ∈ D.interval) (hy : y ∈ D.interval) (T : Time) :
    scalarDoobWeight D r x T y = ENNReal.ofReal
      (Real.exp (-r * (T : ℝ)) * (D.eigenfunction r y / D.eigenfunction r x)) := by
  classical
  simp only [scalarDoobWeight, scalarDoobH, scalarDoobDecay, extendedEigenfunction,
    Set.piecewise_eq_of_mem _ _ _ hx, Set.piecewise_eq_of_mem _ _ _ hy,
    ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_div_of_pos (hr.2.2.1 x hx),
    mul_div_assoc]

/-- The likelihood is strictly positive almost surely under the base path law. -/
theorem DiffusionFamily.IsAdmissibleAt.scalar_path_likelihood_pos
    {D : DiffusionFamily} (h0 : D.IsAdmissibleAt 0) {r : ℝ}
    (hr : D.IsAdmissibleAt r) {x : ℝ} (hx : x ∈ D.interval) (T : Time) :
    ∀ᵐ w ∂D.paths 0 x, 0 < Real.exp (-r * (T : ℝ)) *
      (D.eigenfunction r (w.val T) / D.eigenfunction r x) := by
  filter_upwards [(h0.2.2.2 x hx).1] with w hw
  exact mul_pos (Real.exp_pos _) (div_pos (hr.2.2.1 _ (hw.2 T)) (hr.2.2.1 x hx))

/-- The actual finite-horizon scalar likelihood, expressed using the original
eigenfunction rather than its auxiliary measurable extension. -/
theorem DiffusionFamily.IsAdmissibleAt.path_withDensity_horizon
    {D : DiffusionFamily} (h0 : D.IsAdmissibleAt 0) {r : ℝ}
    (hr : D.IsAdmissibleAt r) (hnonneg : 0 ≤ r) {x : ℝ} (hx : x ∈ D.interval)
    (T : Time) :
    ((D.paths 0 x).withDensity (fun w => ENNReal.ofReal
      (Real.exp (-r * (T : ℝ)) *
        (D.eigenfunction r (w.val T) / D.eigenfunction r x)))).map (scalarHorizonPath T) =
      (D.paths r x).map (scalarHorizonPath T) := by
  have heq : (fun w : RealPath => ENNReal.ofReal
      (Real.exp (-r * (T : ℝ)) *
        (D.eigenfunction r (w.val T) / D.eigenfunction r x))) =ᵐ[D.paths 0 x]
      (fun w => scalarDoobWeight D r x T (w.val T)) := by
    filter_upwards [(h0.2.2.2 x hx).1] with w hw
    exact (scalarDoobWeight_eq_of_mem hr hx (hw.2 T) T).symm
  rw [withDensity_congr_ae heq]
  exact DiffusionFamily.IsAdmissibleAt.map_scalarDoobMeasure_horizon h0 hr hnonneg hx T

/-- The measurable-extension version of the observed endpoint likelihood. -/
theorem DiffusionFamily.IsAdmissibleAt.horizon_withDoobWeight
    {D : DiffusionFamily} (h0 : D.IsAdmissibleAt 0) {r : ℝ}
    (hr : D.IsAdmissibleAt r) (hnonneg : 0 ≤ r) {x : ℝ} (hx : x ∈ D.interval)
    (T : Time) :
    ((D.paths 0 x).map (scalarHorizonPath T)).withDensity
      (fun path => scalarDoobWeight D r x T (path ⟨T, le_rfl⟩)) =
      (D.paths r x).map (scalarHorizonPath T) := by
  have hm := map_withDensity_comp (D.paths 0 x) (scalarHorizonPath T)
    (measurable_scalarHorizonPath T)
    (fun path : Set.Iic T → ℝ => scalarDoobWeight D r x T (path ⟨T, le_rfl⟩))
    ((measurable_scalarDoobWeight hr hnonneg x T).comp
      (measurable_pi_apply (⟨T, le_rfl⟩ : Set.Iic T)))
  exact hm.symm.trans
    (DiffusionFamily.IsAdmissibleAt.map_scalarDoobMeasure_horizon h0 hr hnonneg hx T)

/-- On the observed horizon itself, the density depends only on its endpoint. -/
theorem DiffusionFamily.IsAdmissibleAt.horizon_withDensity
    {D : DiffusionFamily} (h0 : D.IsAdmissibleAt 0) {r : ℝ}
    (hr : D.IsAdmissibleAt r) (hnonneg : 0 ≤ r) {x : ℝ} (hx : x ∈ D.interval)
    (T : Time) :
    ((D.paths 0 x).map (scalarHorizonPath T)).withDensity (fun path => ENNReal.ofReal
      (Real.exp (-r * (T : ℝ)) *
        (D.eigenfunction r (path ⟨T, le_rfl⟩) / D.eigenfunction r x))) =
      (D.paths r x).map (scalarHorizonPath T) := by
  have hmem : ∀ᵐ path ∂(D.paths 0 x).map (scalarHorizonPath T),
      path ⟨T, le_rfl⟩ ∈ D.interval := by
    apply (ae_map_iff (measurable_scalarHorizonPath T).aemeasurable
      ((measurable_pi_apply ⟨T, le_rfl⟩) D.isOpen_interval.measurableSet)).mpr
    exact (h0.2.2.2 x hx).1.mono fun _ hw => hw.2 T
  have heq : (fun path : Set.Iic T → ℝ => ENNReal.ofReal
      (Real.exp (-r * (T : ℝ)) *
        (D.eigenfunction r (path ⟨T, le_rfl⟩) / D.eigenfunction r x))) =ᵐ[
          (D.paths 0 x).map (scalarHorizonPath T)]
      (fun path => scalarDoobWeight D r x T (path ⟨T, le_rfl⟩)) := by
    filter_upwards [hmem] with path hp
    exact (scalarDoobWeight_eq_of_mem hr hx hp T).symm
  rw [withDensity_congr_ae heq]
  exact DiffusionFamily.IsAdmissibleAt.horizon_withDoobWeight h0 hr hnonneg hx T

/-- The likelihood identity on every event in the original path history
through time `T`, including events depending jointly on all intermediate times. -/
theorem DiffusionFamily.IsAdmissibleAt.path_likelihood_event
    {D : DiffusionFamily} (h0 : D.IsAdmissibleAt 0) {r : ℝ}
    (hr : D.IsAdmissibleAt r) (hnonneg : 0 ≤ r) {x : ℝ} (hx : x ∈ D.interval)
    (T : Time) (A : Set RealPath)
    (hA : MeasurableSet[naturalPast (fun s (w : RealPath) => w.val s) T] A) :
    D.paths r x A = ((D.paths 0 x).withDensity (fun w => ENNReal.ofReal
      (Real.exp (-r * (T : ℝ)) *
        (D.eigenfunction r (w.val T) / D.eigenfunction r x)))) A := by
  rw [naturalPast_eq_comap_restriction] at hA
  obtain ⟨S, hS, rfl⟩ := hA
  have he := congrArg (fun μ : Measure (Set.Iic T → ℝ) => μ S)
    (DiffusionFamily.IsAdmissibleAt.path_withDensity_horizon h0 hr hnonneg hx T)
  rw [Measure.map_apply (measurable_scalarHorizonPath T) hS,
    Measure.map_apply (measurable_scalarHorizonPath T) hS] at he
  exact he.symm

/-- Coordinatewise observation of a finite ensemble through a fixed horizon. -/
def ensembleHorizonPath {n : ℕ} (T : Time) (w : EnsemblePath n) :
    Fin n → Set.Iic T → ℝ := fun i => scalarHorizonPath T (w i)

theorem measurable_ensembleHorizonPath {n : ℕ} (T : Time) :
    Measurable (ensembleHorizonPath (n := n) T) :=
  Measurable.of_eval fun i => (measurable_scalarHorizonPath T).comp (measurable_pi_apply i)

private theorem scalarDoobWeight_eq_ofReal_extended
    {D : DiffusionFamily} {r x : ℝ} (hr : D.IsAdmissibleAt r)
    (hx : x ∈ D.interval) (T : Time) (y : ℝ) :
    scalarDoobWeight D r x T y = ENNReal.ofReal
      (Real.exp (-r * (T : ℝ)) *
        (extendedEigenfunction D r y / D.eigenfunction r x)) := by
  classical
  have hxE : extendedEigenfunction D r x = D.eigenfunction r x := by
    simp [extendedEigenfunction, hx]
  simp only [scalarDoobWeight, scalarDoobH, scalarDoobDecay, hxE,
    ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_div_of_pos (hr.2.2.1 x hx),
    mul_div_assoc]

private theorem map_pi_ensembleHorizon {n : ℕ} (T : Time) (μ : Fin n → Measure RealPath)
    [∀ i, IsFiniteMeasure (μ i)] :
    (Measure.pi μ).map (ensembleHorizonPath T) =
      Measure.pi (fun i => (μ i).map (scalarHorizonPath T)) := by
  exact Measure.pi_map_pi (fun _ => (measurable_scalarHorizonPath T).aemeasurable)

/-- The finite collection of independent tilted diffusions has the product
endpoint likelihood on the complete observed path horizon. -/
theorem independentLaw_path_withDensity_horizon
    {D : DiffusionFamily} (h0 : D.IsAdmissibleAt 0) {n : ℕ} (rate x : Row n)
    (hrate : ∀ i, D.IsAdmissibleAt (rate i)) (hnonneg : ∀ i, 0 ≤ rate i)
    (hx : ∀ i, x i ∈ D.interval) (T : Time) :
    ((independentLaw (fun _ => D.paths 0) x).withDensity (fun w => ENNReal.ofReal
      (Real.exp (-(∑ i, rate i) * (T : ℝ)) *
        ∏ i, D.eigenfunction (rate i) ((w i).val T) / D.eigenfunction (rate i) (x i)))).map
      (ensembleHorizonPath T) =
      (independentLaw (fun i => D.paths (rate i)) x).map (ensembleHorizonPath T) := by
  classical
  let μ : Fin n → Measure RealPath := fun i => D.paths 0 (x i)
  let ν : Fin n → Measure RealPath := fun i => scalarDoobMeasure D (rate i) (x i) T
  let f : Fin n → RealPath → ℝ := fun i w => Real.exp (-rate i * (T : ℝ)) *
    (extendedEigenfunction D (rate i) (w.val T) / D.eigenfunction (rate i) (x i))
  let (i : Fin n) : IsProbabilityMeasure (μ i) := (h0.2.2.2 (x i) (hx i)).2.1.1
  let (i : Fin n) : IsProbabilityMeasure (ν i) :=
    DiffusionFamily.IsAdmissibleAt.isProbabilityMeasure_scalarDoobMeasure h0 (hrate i)
      (hnonneg i) (hx i) T
  let (i : Fin n) : IsProbabilityMeasure (D.paths (rate i) (x i)) :=
    ((hrate i).2.2.2 (x i) (hx i)).2.1.1
  have hfm (i : Fin n) : Measurable (f i) :=
    (((hrate i).measurable_extendedEigenfunction (hnonneg i)).comp
      ((h0.2.2.2 (x i) (hx i)).2.1.2.1 T)).div_const _ |>.const_mul _
  have hpos (i : Fin n) (w : RealPath) : 0 ≤ f i w :=
    (mul_pos (Real.exp_pos _) (div_pos ((hrate i).extendedEigenfunction_pos _)
      ((hrate i).2.2.1 _ (hx i)))).le
  have hν (i : Fin n) : (μ i).withDensity (fun w => ENNReal.ofReal (f i w)) = ν i := by
    unfold ν scalarDoobMeasure
    apply withDensity_congr_ae
    exact Filter.Eventually.of_forall fun w =>
      (scalarDoobWeight_eq_ofReal_extended (hrate i) (hx i) T (w.val T)).symm
  have hfi (i : Fin n) : Integrable (f i) (μ i) := by
    have hd : HasDensityOn (ν i) (μ i) Set.univ (f i) :=
      ⟨(hfm i).aemeasurable, Filter.Eventually.of_forall (hpos i), by
        simpa only [densityOn, Measure.restrict_univ] using (hν i).symm⟩
    simpa only [Measure.restrict_univ] using hd.integrable_of_probability
  have hp := finite_pi_withDensity_ofReal μ ν f hfi hpos hν
  have hmem : ∀ᵐ w ∂Measure.pi μ, ∀ i, (w i).val T ∈ D.interval := by
    rw [ae_all_iff]
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := μ) (i := i)).eventually
      ((h0.2.2.2 (x i) (hx i)).1.mono fun _ hw => hw.2 T)
  have hExp : (∏ i, Real.exp (-rate i * (T : ℝ))) =
      Real.exp (-(∑ i, rate i) * (T : ℝ)) := by
    rw [← Real.exp_sum, ← Finset.sum_mul, ← Finset.sum_neg_distrib]
  have heq : (fun w : EnsemblePath n => ENNReal.ofReal
      (Real.exp (-(∑ i, rate i) * (T : ℝ)) *
        ∏ i, D.eigenfunction (rate i) ((w i).val T) / D.eigenfunction (rate i) (x i))) =ᵐ[
          Measure.pi μ] (fun w => ENNReal.ofReal (∏ i, f i (w i))) := by
    filter_upwards [hmem] with w hw
    congr 1
    have hfeq i : f i (w i) = Real.exp (-rate i * (T : ℝ)) *
        (D.eigenfunction (rate i) ((w i).val T) / D.eigenfunction (rate i) (x i)) := by
      simp [f, extendedEigenfunction, hw i]
    simp_rw [hfeq]
    rw [Finset.prod_mul_distrib, hExp]
  change ((Measure.pi μ).withDensity _).map _ = _
  rw [withDensity_congr_ae heq, hp, map_pi_ensembleHorizon]
  have hm (i : Fin n) : (ν i).map (scalarHorizonPath T) =
      (D.paths (rate i) (x i)).map (scalarHorizonPath T) :=
    DiffusionFamily.IsAdmissibleAt.map_scalarDoobMeasure_horizon h0 (hrate i)
      (hnonneg i) (hx i) T
  simp_rw [hm]
  exact (map_pi_ensembleHorizon T (fun i => D.paths (rate i) (x i))).symm

/-- The finite ensemble likelihood on every event observed through time `T`. -/
theorem independentLaw_path_likelihood_event
    {D : DiffusionFamily} (h0 : D.IsAdmissibleAt 0) {n : ℕ} (rate x : Row n)
    (hrate : ∀ i, D.IsAdmissibleAt (rate i)) (hnonneg : ∀ i, 0 ≤ rate i)
    (hx : ∀ i, x i ∈ D.interval) (T : Time) (A : Set (EnsemblePath n))
    (hA : MeasurableSet[naturalPast observe T] A) :
    independentLaw (fun i => D.paths (rate i)) x A =
      ((independentLaw (fun _ => D.paths 0) x).withDensity (fun w => ENNReal.ofReal
        (Real.exp (-(∑ i, rate i) * (T : ℝ)) *
          ∏ i, D.eigenfunction (rate i) ((w i).val T) / D.eigenfunction (rate i) (x i)))) A := by
  rw [naturalPast_eq_comap_restriction] at hA
  obtain ⟨S, hS, rfl⟩ := hA
  let R : (Fin n → Set.Iic T → ℝ) → Set.Iic T → Row n := fun path s i => path i s
  have hR : Measurable R := by unfold R; fun_prop
  have he := congrArg (fun μ : Measure (Fin n → Set.Iic T → ℝ) => μ (R ⁻¹' S))
    (independentLaw_path_withDensity_horizon h0 rate x hrate hnonneg hx T)
  rw [Measure.map_apply (measurable_ensembleHorizonPath T) (hR hS),
    Measure.map_apply (measurable_ensembleHorizonPath T) (hR hS)] at he
  exact he.symm

/-- The finite ensemble endpoint likelihood is strictly positive under the
independent base law, since every coordinate remains in the scalar interval. -/
theorem independentLaw_path_likelihood_pos
    {D : DiffusionFamily} (h0 : D.IsAdmissibleAt 0) {n : ℕ} (rate x : Row n)
    (hrate : ∀ i, D.IsAdmissibleAt (rate i)) (hx : ∀ i, x i ∈ D.interval) (T : Time) :
    ∀ᵐ w ∂independentLaw (fun _ => D.paths 0) x,
      0 < Real.exp (-(∑ i, rate i) * (T : ℝ)) *
        ∏ i, D.eigenfunction (rate i) ((w i).val T) / D.eigenfunction (rate i) (x i) := by
  let μ : Fin n → Measure RealPath := fun i => D.paths 0 (x i)
  let (i : Fin n) : IsProbabilityMeasure (μ i) := (h0.2.2.2 (x i) (hx i)).2.1.1
  have hmem : ∀ᵐ w ∂Measure.pi μ, ∀ i, (w i).val T ∈ D.interval := by
    rw [ae_all_iff]
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := μ) (i := i)).eventually
      ((h0.2.2.2 (x i) (hx i)).1.mono fun _ hw => hw.2 T)
  filter_upwards [hmem] with w hw
  exact mul_pos (Real.exp_pos _) (Finset.prod_pos (fun i _ =>
    div_pos ((hrate i).2.2.1 _ (hw i)) ((hrate i).2.2.1 _ (hx i))))

end MatrixBMDrift
