module

public import MatrixBMDrift.ConditionedSpectral
public import MatrixBMDrift.ConditionedSurvival
public import MatrixBMDrift.BaseKilledKarlinMcGregor
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Convex.Basic

/-! The Section 3 determinant positivity argument using open support of the
actual base collision-killed terminal law. Equation (11) supplies nonnegativity,
local generator independence supplies a nonzero evaluation, and equation (12)
transfers a positive killed-law integral back to the starting determinant. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace MatrixBMDrift

/-- Every nonempty ambient-open subset of the ordered scalar chamber has
positive mass for this actual terminal measure. -/
def HasOpenChamberSupport {n : ℕ} (ν : Measure (Row n)) (I : Set ℝ) : Prop :=
  ∀ U : Set (Row n), IsOpen U → U.Nonempty → U ⊆ orderedIn I n → 0 < ν U

/-- Positive mass where the second factor is positive forces a positive
density-weighted integral. The density itself may vanish on large sets. -/
theorem HasDensityOn.integral_mul_pos_of_positive_set
    {E : Type*} [MeasurableSpace E] {ν μ : Measure E} {C U : Set E}
    {d H : E → ℝ} (hd : HasDensityOn ν μ C d)
    (hfi : Integrable (fun y => d y * H y) (μ.restrict C))
    (hf0 : 0 ≤ᵐ[μ.restrict C] (fun y => d y * H y))
    (hU : MeasurableSet U) (hνU : 0 < ν U) (hHU : ∀ y ∈ U, 0 < H y) :
    0 < ∫ y in C, d y * H y ∂μ := by
  apply (integral_pos_iff_support_of_nonneg_ae hf0 hfi).mpr
  by_contra hnot
  have hzero : (μ.restrict C) (Function.support (fun y => d y * H y)) = 0 :=
    le_antisymm (not_lt.mp hnot) bot_le
  have hfzero : (fun y => d y * H y) =ᵐ[μ.restrict C] 0 :=
    (Measure.measure_support_eq_zero_iff _).mp hzero
  have hdU : (fun y => ENNReal.ofReal (d y)) =ᵐ[(μ.restrict C).restrict U] 0 := by
    filter_upwards [ae_restrict_of_ae hfzero, ae_restrict_mem hU] with y hy hyU
    have hd0 : d y = 0 := (mul_eq_zero.mp hy).resolve_right (hHU y hyU).ne'
    simp only [hd0, ENNReal.ofReal_zero, Pi.zero_apply]
  have hνzero : ν U = 0 := by
    rw [hd.2.2, densityOn, withDensity_apply _ hU]
    exact lintegral_eq_zero_of_ae_eq_zero hdU
  rw [hνzero] at hνU
  exact (lt_irrefl _) hνU

theorem DiffusionFamily.IsAdmissible.continuousAt_determinantH
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ} {rate x : Row n}
    (hr : ∀ i, 0 ≤ rate i) (hx : ∀ i, x i ∈ D.interval) :
    ContinuousAt (determinantH D.eigenfunction rate) x := by
  have hc (i j : Fin n) : ContinuousAt (fun y : Row n => D.eigenfunction (rate i) (y j)) x := by
    have hψ := ((hD.2 _ (hr i)).eigenfunction_smooth_generator_on (hr i)
      D.isOpen_interval Subset.rfl).1.continuousOn
    exact (hψ.continuousAt (D.isOpen_interval.mem_nhds (hx j))).comp'
      (f := fun y : Row n => y j) (continuous_apply j).continuousAt
  have hm : ContinuousAt (fun y : Row n =>
      Matrix.of fun (i j : Fin n) => D.eigenfunction (rate i) (y j)) x := by
    apply continuousAt_pi.2
    intro i
    apply continuousAt_pi.2
    exact hc i
  exact continuous_id.matrix_det.continuousAt.comp hm

theorem determinantH_nonneg_of_noCollision_formula {n : ℕ}
    {D : DiffusionFamily} {rate : Row n} (hD : D.IsAdmissible) (hr : ∀ i, 0 ≤ rate i)
    (hsurv : ∀ x ∈ orderedIn D.interval n,
      ((independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)).toReal =
        determinantH D.eigenfunction rate x / ∏ i, D.eigenfunction (rate i) (x i))
    {x : Row n} (hx : x ∈ orderedIn D.interval n) :
    0 ≤ determinantH D.eigenfunction rate x := by
  have hp : 0 < ∏ i, D.eigenfunction (rate i) (x i) :=
    Finset.prod_pos fun i _ => (hD.2 _ (hr i)).2.2.1 _ (hx.1 i)
  have hq : 0 ≤ determinantH D.eigenfunction rate x /
      ∏ i, D.eigenfunction (rate i) (x i) := hsurv x hx ▸ ENNReal.toReal_nonneg
  simpa only [div_mul_cancel₀ _ hp.ne'] using mul_nonneg hq hp.le

/-- Lemma 3.3 with open support of the actual base killed law as its sole
support input, instead of almost-everywhere strict positivity of its density. -/
theorem determinantH_pos_of_noCollision_and_baseOpenSupport {n : ℕ}
    {D : DiffusionFamily} {rate : Row n} (hD : D.IsAdmissible)
    (hstrict : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hsurv : ∀ y ∈ orderedIn D.interval n,
      ((independentLaw (fun i => D.paths (rate i)) y) (noCollision D.interval)).toReal =
        determinantH D.eigenfunction rate y / ∏ i, D.eigenfunction (rate i) (y i))
    {x : Row n} (hx : x ∈ orderedIn D.interval n) {t : Time} (ht : 0 < t)
    (hbase : HasDensityOn
      (((independentLaw (fun _ => D.paths 0) x).restrict
        (chamberSurvival D.interval t)).map (observe t)) volume (orderedIn D.interval n)
      (fun y => (Matrix.of fun i j : Fin n => D.p t (x i) (y j)).det))
    (hopen : HasOpenChamberSupport
      (((independentLaw (fun _ => D.paths 0) x).restrict
        (chamberSurvival D.interval t)).map (observe t)) D.interval) :
    0 < determinantH D.eigenfunction rate x := by
  let C := orderedIn D.interval n
  let H := determinantH D.eigenfunction rate
  let d : Row n → ℝ := fun y => (Matrix.of fun i j : Fin n => D.p t (x i) (y j)).det
  have hC : IsOpen C := isOpen_orderedIn D.isOpen_interval
  have hH0 (y : Row n) (hy : y ∈ C) : 0 ≤ H y :=
    determinantH_nonneg_of_noCollision_formula hD hr hsurv hy
  obtain ⟨y, hyC, hy⟩ := hD.exists_ordered_determinantH_ne_zero rate hstrict.injective hr
  have hyH : 0 < H y := lt_of_le_of_ne (hH0 y hyC) hy.symm
  have hn : C ∩ H ⁻¹' Ioi 0 ∈ 𝓝 y :=
    inter_mem (hC.mem_nhds hyC) ((hD.continuousAt_determinantH hr hyC.1).preimage_mem_nhds
      (isOpen_Ioi.mem_nhds hyH))
  obtain ⟨U, hUC, hU, hyU⟩ := mem_nhds_iff.mp hn
  have hνU := hopen U hU ⟨y, hyU⟩ (fun z hz => (hUC hz).1)
  have hf0 : 0 ≤ᵐ[volume.restrict C] (fun z => d z * H z) := by
    filter_upwards [hbase.2.1, ae_restrict_mem hC.measurableSet] with z hdz hz
    exact mul_nonneg hdz (hH0 z hz)
  obtain ⟨hfi, hI⟩ := hD.ordered_spectral_integral rate hr x hx.1 ht
  have hpos : 0 < ∫ z in C, d z * H z :=
    hbase.integral_mul_pos_of_positive_set hfi hf0 hU.measurableSet hνU
      (fun z hz => (hUC hz).2)
  rw [hI] at hpos
  exact pos_of_mul_pos_right hpos (Real.exp_nonneg _)

/-- A literal scalar uniform tube on a compact time horizon. -/
def scalarCompactTube (γ : RealPath) (T : Time) (ε : ℝ) : Set RealPath :=
  {w | ∀ s : Time, s ≤ T → dist (w.val s) (γ.val s) < ε}

theorem measurableSet_scalarCompactTube (γ : RealPath) (T : Time) (ε : ℝ) :
    MeasurableSet (scalarCompactTube γ T ε) := by
  have hIcc : Set.Icc (0 : Time) T = Set.Iic T := by ext t; simp
  let _ : CompactSpace (Set.Iic T) := isCompact_iff_compactSpace.mp (hIcc ▸ isCompact_Icc)
  have h := InterlacingDiffusions.Stochastic.measurableSet_forall_mem_open_of_continuous_paths
    (fun (t : Set.Iic T) (w : RealPath) => w.val t - γ.val t)
    (fun t => ((measurable_pi_apply t.val).comp measurable_subtype_coe).sub measurable_const)
    (fun w => (w.property.sub γ.property).comp continuous_subtype_val)
    (Metric.isOpen_ball : IsOpen (Metric.ball (0 : ℝ) ε))
  convert h using 1
  ext w
  simp [scalarCompactTube, Metric.mem_ball, Real.dist_eq]

/-- A continuous chamber path has a uniform scalar tube which stays in the
chamber and ends in a prescribed open neighborhood. -/
theorem exists_safe_compact_tube {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    (γ : EnsemblePath n) (T : Time) (hγ : γ ∈ chamberSurvival I T)
    {U : Set (Row n)} (hU : IsOpen U) (hγU : observe T γ ∈ U) :
    ∃ ε > 0, ∀ w : EnsemblePath n,
      (∀ i, w i ∈ scalarCompactTube (γ i) T ε) →
        w ∈ chamberSurvival I T ∧ observe T w ∈ U := by
  have hIcc : Set.Icc (0 : Time) T = Set.Iic T := by ext t; simp
  let _ : CompactSpace (Set.Iic T) := isCompact_iff_compactSpace.mp (hIcc ▸ isCompact_Icc)
  let K := (fun s : Set.Iic T => observe s.val γ) '' Set.univ
  have hK : IsCompact K := isCompact_univ.image
    ((continuous_observe γ).comp continuous_subtype_val)
  obtain ⟨δ, hδ, hδC⟩ := hK.exists_thickening_subset_open (isOpen_orderedIn hI) (by
    rintro z ⟨s, _, rfl⟩
    exact hγ s.val s.property)
  obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hγU)
  refine ⟨min δ η, lt_min hδ hη, ?_⟩
  intro w hw
  have hdist (s : Time) (hs : s ≤ T) : dist (observe s w) (observe s γ) < min δ η := by
    apply (dist_pi_lt_iff (lt_min hδ hη)).mpr
    intro i
    exact hw i s hs
  refine ⟨?_, ?_⟩
  · intro s hs
    apply hδC
    apply Metric.mem_thickening_iff.mpr
    exact ⟨observe s γ, ⟨⟨s, hs⟩, Set.mem_univ _, rfl⟩,
      (hdist s hs).trans_le (min_le_left _ _)⟩
  · apply hηU
    exact (hdist T le_rfl).trans_le (min_le_right _ _)

/-- Explicit scalar support input. Its derivation from an SDE support theorem
or a martingale problem is a separate stochastic obligation. -/
def DiffusionFamily.ScalarCompactTubePositiveAt (D : DiffusionFamily) (x : ℝ) (T : Time) : Prop :=
  ∀ γ : RealPath, γ.val 0 = x → (∀ s : Time, s ≤ T → γ.val s ∈ D.interval) →
    ∀ ε : ℝ, 0 < ε → 0 < D.paths 0 x (scalarCompactTube γ T ε)

/-- Independent scalar tube probabilities give positive mass for any
chamber-safe continuous path ending in the chosen open neighborhood. -/
theorem base_killed_open_mass_of_scalar_compact_tubes {n : ℕ}
    {D : DiffusionFamily} (hD : D.IsAdmissible) (x : Row n)
    (hx : ∀ i, x i ∈ D.interval) (T : Time)
    (htube : ∀ i, D.ScalarCompactTubePositiveAt (x i) T)
    (γ : EnsemblePath n) (hγ0 : observe 0 γ = x) (hγ : γ ∈ chamberSurvival D.interval T)
    {U : Set (Row n)} (hU : IsOpen U) (hγU : observe T γ ∈ U) :
    0 < (((independentLaw (fun _ => D.paths 0) x).restrict
      (chamberSurvival D.interval T)).map (observe T)) U := by
  obtain ⟨ε, hε, hsafe⟩ := exists_safe_compact_tube D.isOpen_interval γ T hγ hU hγU
  let A := fun i => scalarCompactTube (γ i) T ε
  let (i : Fin n) : IsProbabilityMeasure (D.paths 0 (x i)) :=
    (hD.2 0 le_rfl).isProbabilityMeasure (hx i)
  have hApos (i : Fin n) : 0 < D.paths 0 (x i) (A i) :=
    htube i (γ i) (congrFun hγ0 i) (fun s hs => (hγ s hs).1 i) ε hε
  have hprodpos : 0 < independentLaw (fun _ => D.paths 0) x (Set.univ.pi A) := by
    rw [independentLaw, Measure.pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => (hApos i).ne'))
  rw [Measure.map_apply (measurable_observe T) hU.measurableSet,
    Measure.restrict_apply ((measurable_observe T) hU.measurableSet)]
  apply hprodpos.trans_le
  apply measure_mono
  intro w hw
  have h := hsafe w (fun i => hw i (Set.mem_univ _))
  exact ⟨h.2, h.1⟩

/-- Full ensemble open support follows from the explicit scalar tube input
and deterministic chamber path connections to every open target. -/
theorem hasOpenChamberSupport_of_scalar_compact_tubes {n : ℕ}
    {D : DiffusionFamily} (hD : D.IsAdmissible) (x : Row n)
    (hx : ∀ i, x i ∈ D.interval) (T : Time)
    (htube : ∀ i, D.ScalarCompactTubePositiveAt (x i) T)
    (hconnect : ∀ U : Set (Row n), IsOpen U → U.Nonempty → U ⊆ orderedIn D.interval n →
      ∃ γ : EnsemblePath n, observe 0 γ = x ∧ γ ∈ chamberSurvival D.interval T ∧ observe T γ ∈ U) :
    HasOpenChamberSupport (((independentLaw (fun _ => D.paths 0) x).restrict
      (chamberSurvival D.interval T)).map (observe T)) D.interval := by
  intro U hU hUne hUC
  obtain ⟨γ, hγ0, hγ, hγU⟩ := hconnect U hU hUne hUC
  exact base_killed_open_mass_of_scalar_compact_tubes hD x hx T htube γ hγ0 hγ hU hγU

theorem DiffusionFamily.ordConnected_interval (D : DiffusionFamily) :
    OrdConnected D.interval := by
  constructor
  intro x hx y hy z hz
  exact ⟨hx.1.trans_le (EReal.coe_le_coe hz.1), (EReal.coe_le_coe hz.2).trans_lt hy.2⟩

/-- A straight interpolation through the horizon, extended constantly afterwards. -/
noncomputable def linearChamberPath {n : ℕ} (T : Time) (x y : Row n) : EnsemblePath n :=
  fun i => ⟨fun s => (1 - min ((s : ℝ) / (T : ℝ)) 1) * x i +
    min ((s : ℝ) / (T : ℝ)) 1 * y i, by fun_prop⟩

@[simp] theorem observe_linearChamberPath_zero {n : ℕ} (T : Time) (x y : Row n) :
    observe 0 (linearChamberPath T x y) = x := by
  ext i
  simp [observe, linearChamberPath]

@[simp] theorem observe_linearChamberPath_terminal {n : ℕ} {T : Time} (hT : 0 < T)
    (x y : Row n) : observe T (linearChamberPath T x y) = y := by
  ext i
  have hT' : (T : ℝ) ≠ 0 := (show (0 : ℝ) < T from hT).ne'
  simp [observe, linearChamberPath, hT']

theorem linearChamberPath_survives {n : ℕ} {D : DiffusionFamily} {T : Time} (hT : 0 < T)
    {x y : Row n} (hx : x ∈ orderedIn D.interval n) (hy : y ∈ orderedIn D.interval n) :
    linearChamberPath T x y ∈ chamberSurvival D.interval T := by
  have hI : Convex ℝ D.interval := D.ordConnected_interval.convex
  have hT' : (0 : ℝ) < T := hT
  intro s _
  let r : ℝ := min ((s : ℝ) / (T : ℝ)) 1
  have hr : 0 ≤ r ∧ r ≤ 1 :=
    ⟨le_min (div_nonneg s.property hT'.le) zero_le_one, min_le_right _ _⟩
  constructor
  · intro i
    change (1-r)*x i + r*y i ∈ D.interval
    simpa only [smul_eq_mul] using hI (hx.1 i) (hy.1 i)
      (sub_nonneg.mpr hr.2) hr.1 (by ring : (1-r)+r = 1)
  · intro i j hij
    change (1-r)*x i + r*y i < (1-r)*x j + r*y j
    have hxi := hx.2 hij
    have hyi := hy.2 hij
    by_cases hr0 : r = 0
    · simpa only [hr0, sub_zero, one_mul, zero_mul, add_zero] using hxi
    · have hpos := mul_pos (lt_of_le_of_ne hr.1 (Ne.symm hr0)) (sub_pos.mpr hyi)
      have hnonneg := mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hxi.le)
      nlinarith

/-- Explicit scalar compact-tube positivity yields open support of the actual
independent base killed law, using an ordered straight path to each target. -/
theorem baseKilled_hasOpenChamberSupport_of_scalar_tubes {n : ℕ}
    {D : DiffusionFamily} (hD : D.IsAdmissible) (x : Row n)
    (hx : x ∈ orderedIn D.interval n) {T : Time} (hT : 0 < T)
    (htube : ∀ i, D.ScalarCompactTubePositiveAt (x i) T) :
    HasOpenChamberSupport (((independentLaw (fun _ => D.paths 0) x).restrict
      (chamberSurvival D.interval T)).map (observe T)) D.interval := by
  apply hasOpenChamberSupport_of_scalar_compact_tubes hD x hx.1 T htube
  intro U _ hUne hUC
  obtain ⟨y, hyU⟩ := hUne
  refine ⟨linearChamberPath T x y, observe_linearChamberPath_zero _ _ _,
    linearChamberPath_survives hT hx (hUC hyU), ?_⟩
  simpa only [observe_linearChamberPath_terminal hT] using hyU

/-- Receiving positivity statement with the exact scalar tube support input
and the pinned base killed-law identification, without a strict density premise. -/
theorem determinantH_pos_of_noCollision_and_scalar_compact_tubes {n : ℕ}
    {D : DiffusionFamily} {rate : Row n} (hD : D.IsAdmissible)
    (hstrict : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hsurv : ∀ y ∈ orderedIn D.interval n,
      ((independentLaw (fun i => D.paths (rate i)) y) (noCollision D.interval)).toReal =
        determinantH D.eigenfunction rate y / ∏ i, D.eigenfunction (rate i) (y i))
    (hjoint : D.BaseIndependentJointFeller n)
    {x : Row n} (hx : x ∈ orderedIn D.interval n) {t : Time} (ht : 0 < t)
    (htube : ∀ i, D.ScalarCompactTubePositiveAt (x i) t) :
    0 < determinantH D.eigenfunction rate x :=
  determinantH_pos_of_noCollision_and_baseOpenSupport hD hstrict hr hsurv hx ht
    (hD.base_killed_hasDensityOn hjoint x hx ht)
    (baseKilled_hasOpenChamberSupport_of_scalar_tubes hD x hx ht htube)

end MatrixBMDrift
