module

public import MatrixBMDrift.ConditionedLimit
public import MatrixBMDrift.MarkovHistory
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import LaguerreEvolution.Internal.CountableStoppingApproximation

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace MatrixBMDrift

/-- Genuine admissible compact smooth tests whose germs are the coordinate
and coordinate-square functions throughout a compact interior interval. -/
structure DiffusionCoordinateCutoffs (I : Set ℝ) (l u : ℝ) where
  coordinate : ℝ → ℝ
  square : ℝ → ℝ
  coordinate_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) coordinate
  square_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) square
  coordinate_compact : HasCompactSupport coordinate
  square_compact : HasCompactSupport square
  coordinate_support : tsupport coordinate ⊆ I
  square_support : tsupport square ⊆ I
  coordinate_local : ∀ x ∈ Set.Icc l u, coordinate =ᶠ[𝓝 x] id
  square_local : ∀ x ∈ Set.Icc l u, square =ᶠ[𝓝 x] (fun y => y ^ 2)

theorem exists_diffusionCoordinateCutoffs_of_padding {I : Set ℝ} {p l u q : ℝ}
    (hpl : p < l) (hlu : l ≤ u) (huq : u < q) (hI : Set.Icc p q ⊆ I) :
    Nonempty (DiffusionCoordinateCutoffs I l u) := by
  let c := (p + q) / 2
  let R := (q - p) / 2
  let r := max |l - c| |u - c|
  have hpq : p < q := hpl.trans_le (hlu.trans huq.le)
  have hR : 0 < R := by dsimp [R]; linarith
  have hlR : |l - c| < R := by
    rw [abs_lt]
    dsimp [c, R]
    constructor <;> linarith
  have huR : |u - c| < R := by
    rw [abs_lt]
    dsimp [c, R]
    constructor <;> linarith
  have hrR : r < R := max_lt hlR huR
  have hr : 0 ≤ r := (abs_nonneg (l - c)).trans (le_max_left _ _)
  let χ : ContDiffBump c := ⟨(r + R) / 2, R, by linarith, by linarith⟩
  have hsupport : tsupport χ ⊆ I := by
    rw [χ.tsupport_eq, Real.closedBall_eq_Icc]
    have hleft : c - χ.rOut = p := by dsimp [χ, c, R]; ring
    have hright : c + χ.rOut = q := by dsimp [χ, c, R]; ring
    rwa [hleft, hright]
  have hlocal (x : ℝ) (hx : x ∈ Set.Icc l u) : χ =ᶠ[𝓝 x] 1 := by
    apply χ.eventuallyEq_one_of_mem_ball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hl := abs_le.mp (show |l - c| ≤ r from le_max_left _ _)
    have hu := abs_le.mp (show |u - c| ≤ r from le_max_right _ _)
    change -((r + R) / 2) < x - c ∧ x - c < (r + R) / 2
    constructor <;> linarith [hx.1, hx.2]
  refine ⟨{
    coordinate := fun x => χ x * x
    square := fun x => χ x * x ^ 2
    coordinate_smooth := χ.contDiff.mul contDiff_id
    square_smooth := χ.contDiff.mul (contDiff_id.pow 2)
    coordinate_compact := χ.hasCompactSupport.mul_right
    square_compact := χ.hasCompactSupport.mul_right
    coordinate_support := tsupport_mul_subset_left.trans hsupport
    square_support := tsupport_mul_subset_left.trans hsupport
    coordinate_local := ?_
    square_local := ?_ }⟩
  · intro x hx
    filter_upwards [hlocal x hx] with y hy
    change χ y = 1 at hy
    simp only [hy, one_mul, id_eq]
  · intro x hx
    filter_upwards [hlocal x hx] with y hy
    change χ y = 1 at hy
    simp only [hy, one_mul]

/-- Every compact subinterval of an open state set has actual compact smooth
coordinate tests with a positive margin around both endpoints. -/
theorem exists_diffusionCoordinateCutoffs {I : Set ℝ} (hI : IsOpen I) {l u : ℝ}
    (hlu : l ≤ u) (hseg : Set.Icc l u ⊆ I) : Nonempty (DiffusionCoordinateCutoffs I l u) := by
  have hlI : l ∈ I := hseg ⟨le_rfl, hlu⟩
  have huI : u ∈ I := hseg ⟨hlu, le_rfl⟩
  obtain ⟨ε, hε, hεI⟩ := Metric.isOpen_iff.mp hI l hlI
  obtain ⟨η, hη, hηI⟩ := Metric.isOpen_iff.mp hI u huI
  apply exists_diffusionCoordinateCutoffs_of_padding (p := l - ε / 2) (q := u + η / 2)
    (by linarith) hlu (by linarith)
  intro x hx
  by_cases hxl : x < l
  · apply hεI
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hxl)]
    linarith [hx.1]
  · by_cases hux : u < x
    · apply hηI
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hux)]
      linarith [hx.2]
    · exact hseg ⟨le_of_not_gt hxl, le_of_not_gt hux⟩

namespace DiffusionCoordinateCutoffs

theorem coordinate_eq {I : Set ℝ} {l u : ℝ} (C : DiffusionCoordinateCutoffs I l u)
    {x : ℝ} (hx : x ∈ Set.Icc l u) : C.coordinate x = x :=
  (C.coordinate_local x hx).eq_of_nhds

theorem square_eq {I : Set ℝ} {l u : ℝ} (C : DiffusionCoordinateCutoffs I l u)
    {x : ℝ} (hx : x ∈ Set.Icc l u) : C.square x = x ^ 2 :=
  (C.square_local x hx).eq_of_nhds

theorem coordinate_generator {I : Set ℝ} {l u : ℝ} (C : DiffusionCoordinateCutoffs I l u)
    (a b : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Icc l u) :
    diffusionGenerator a b C.coordinate x = b x := by
  unfold diffusionGenerator
  rw [(C.coordinate_local x hx).iteratedDeriv_eq 2, (C.coordinate_local x hx).deriv_eq]
  simp [iteratedDeriv_id, deriv_id]

theorem square_generator {I : Set ℝ} {l u : ℝ} (C : DiffusionCoordinateCutoffs I l u)
    (a b : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Icc l u) :
    diffusionGenerator a b C.square x = 2 * a x + 2 * x * b x := by
  have hd : deriv (fun y : ℝ => y ^ 2) x = 2 * x := by
    simp
  have hdd : iteratedDeriv 2 (fun y : ℝ => y ^ 2) x = 2 := by
    norm_num [iteratedDeriv_pow]
  unfold diffusionGenerator
  rw [(C.square_local x hx).iteratedDeriv_eq 2, (C.square_local x hx).deriv_eq, hd, hdd]
  ring

end DiffusionCoordinateCutoffs

 
noncomputable def diffusionTestCompensator (a b f : ℝ → ℝ) (t : Time) (w : RealPath) : ℝ :=
  f (w.val t) - f (w.val 0) - ∫ r in (0 : ℝ)..(t : ℝ),
    diffusionGenerator a b f (w.val (Real.toNNReal r))

/-- Integrability and all deterministic-history set-integral martingale identities.
This predicate does not assert an SDE representation or stopping-time theorem. -/
def HasDiffusionTestMartingaleIdentities (P : Measure RealPath) (a b f : ℝ → ℝ) : Prop :=
  (∀ t, Integrable (diffusionTestCompensator a b f t) P) ∧
    ∀ (s t : Time) (A : Set RealPath), s ≤ t →
      MeasurableSet[naturalPast (fun u (w : RealPath) => w.val u) s] A →
      ∫ w in A, diffusionTestCompensator a b f t w ∂P =
        ∫ w in A, diffusionTestCompensator a b f s w ∂P

theorem SolvesDiffusionMartingaleProblem.test_martingale_identities
    {I : Set ℝ} {a b : ℝ → ℝ} {P : Measure RealPath}
    (hMP : SolvesDiffusionMartingaleProblem I a b P) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hcompact : HasCompactSupport f) (hsupport : tsupport f ⊆ I) :
    HasDiffusionTestMartingaleIdentities P a b f :=
  hMP f hf hcompact hsupport

 
theorem SolvesDiffusionMartingaleProblem.coordinate_cutoff_identities
    {I : Set ℝ} {a b : ℝ → ℝ} {P : Measure RealPath} {l u : ℝ}
    (hMP : SolvesDiffusionMartingaleProblem I a b P) (C : DiffusionCoordinateCutoffs I l u) :
    HasDiffusionTestMartingaleIdentities P a b C.coordinate ∧
      HasDiffusionTestMartingaleIdentities P a b C.square :=
  ⟨hMP.test_martingale_identities C.coordinate C.coordinate_smooth C.coordinate_compact
      C.coordinate_support,
    hMP.test_martingale_identities C.square C.square_smooth C.square_compact C.square_support⟩

theorem SolvesDiffusionMartingaleProblem.exists_coordinate_cutoff_identities
    {I : Set ℝ} {a b : ℝ → ℝ} {P : Measure RealPath} {l u : ℝ}
    (hMP : SolvesDiffusionMartingaleProblem I a b P) (hI : IsOpen I)
    (hlu : l ≤ u) (hseg : Set.Icc l u ⊆ I) :
    ∃ C : DiffusionCoordinateCutoffs I l u,
      HasDiffusionTestMartingaleIdentities P a b C.coordinate ∧
        HasDiffusionTestMartingaleIdentities P a b C.square := by
  obtain ⟨C⟩ := exists_diffusionCoordinateCutoffs hI hlu hseg
  exact ⟨C, hMP.coordinate_cutoff_identities C⟩

namespace DiffusionCoordinateCutoffs

/-- Before an interior exit, the cutoff-coordinate compensator is literally
the coordinate drift compensator, including the endpoint of the compact interval. -/
theorem coordinate_compensator_eq {I : Set ℝ} {l u : ℝ}
    (C : DiffusionCoordinateCutoffs I l u) (a b : ℝ → ℝ) (t : Time) (w : RealPath)
    (hinside : ∀ s : Time, s ≤ t → w.val s ∈ Set.Icc l u) :
    diffusionTestCompensator a b C.coordinate t w =
      w.val t - w.val 0 - ∫ r in (0 : ℝ)..(t : ℝ), b (w.val (Real.toNNReal r)) := by
  unfold diffusionTestCompensator
  rw [C.coordinate_eq (hinside t le_rfl), C.coordinate_eq (hinside 0 bot_le)]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [Set.uIcc_of_le t.coe_nonneg] at hr
  have hrt : Real.toNNReal r ≤ t := by
    simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hr.2
  exact C.coordinate_generator a b (hinside (Real.toNNReal r) hrt)

theorem square_compensator_eq {I : Set ℝ} {l u : ℝ}
    (C : DiffusionCoordinateCutoffs I l u) (a b : ℝ → ℝ) (t : Time) (w : RealPath)
    (hinside : ∀ s : Time, s ≤ t → w.val s ∈ Set.Icc l u) :
    diffusionTestCompensator a b C.square t w =
      (w.val t) ^ 2 - (w.val 0) ^ 2 - ∫ r in (0 : ℝ)..(t : ℝ),
        2 * a (w.val (Real.toNNReal r)) +
          2 * w.val (Real.toNNReal r) * b (w.val (Real.toNNReal r)) := by
  unfold diffusionTestCompensator
  rw [C.square_eq (hinside t le_rfl), C.square_eq (hinside 0 bot_le)]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [Set.uIcc_of_le t.coe_nonneg] at hr
  have hrt : Real.toNNReal r ≤ t := by
    simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hr.2
  exact C.square_generator a b (hinside (Real.toNNReal r) hrt)

end DiffusionCoordinateCutoffs

def diffusionPathHistory : Filtration Time (inferInstance : MeasurableSpace RealPath) where
  seq := naturalPast (fun t (w : RealPath) => w.val t)
  mono' := by
    intro s t hst
    apply iSup_le
    intro r
    exact le_iSup_of_le ⟨r.val, r.property.trans hst⟩ le_rfl
  le' s := naturalPast_le _ (fun t => (measurable_pi_apply t).comp measurable_subtype_coe) s

theorem stronglyMeasurable_diffusionTestCompensator (a b f : ℝ → ℝ)
    (hf : Continuous f) (hG : Continuous (diffusionGenerator a b f)) (t : Time) :
    StronglyMeasurable[diffusionPathHistory t] (diffusionTestCompensator a b f t) := by
  let : MeasurableSpace RealPath := diffusionPathHistory t
  let H (r : ℝ) (w : RealPath) := diffusionGenerator a b f (w.val (min r.toNNReal t))
  have hH : Measurable (Function.uncurry H) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro w
      exact hG.comp (w.property.comp (continuous_real_toNNReal.min continuous_const))
    · intro r
      exact hG.measurable.comp (measurable_naturalPast
        (fun u (w : RealPath) => w.val u) (min_le_right r.toNNReal t))
  have hInt : Measurable (fun w : RealPath => ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), H r w) :=
    (hH.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have heq (w : RealPath) :
      (∫ r in (0 : ℝ)..(t : ℝ), diffusionGenerator a b f (w.val r.toNNReal)) =
        ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), H r w := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hrt : r.toNNReal ≤ t := by
      simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hr.2
    simp only [H, min_eq_left hrt]
  unfold diffusionTestCompensator
  simp_rw [heq]
  exact (((hf.measurable.comp (measurable_naturalPast
    (fun u (w : RealPath) => w.val u) le_rfl)).sub
      (hf.measurable.comp (measurable_naturalPast
        (fun u (w : RealPath) => w.val u) (bot_le : (0 : Time) ≤ t)))).sub hInt).stronglyMeasurable

theorem continuous_diffusionTestCompensator_path (a b f : ℝ → ℝ)
    (hf : Continuous f) (hG : Continuous (diffusionGenerator a b f)) (w : RealPath) :
    Continuous (fun t => diffusionTestCompensator a b f t w) := by
  have hg : Continuous (fun r : ℝ => diffusionGenerator a b f (w.val r.toNNReal)) :=
    hG.comp (w.property.comp continuous_real_toNNReal)
  have hp : Continuous (fun u : ℝ => ∫ r in (0 : ℝ)..u,
      diffusionGenerator a b f (w.val r.toNNReal)) := by
    exact continuous_iff_continuousAt.mpr fun u => (hg.integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt
  exact ((hf.comp w.property).sub continuous_const).sub (hp.comp continuous_subtype_val)

theorem HasDiffusionTestMartingaleIdentities.martingale
    {P : Measure RealPath} [IsProbabilityMeasure P] {a b f : ℝ → ℝ}
    (hM : HasDiffusionTestMartingaleIdentities P a b f)
    (hf : Continuous f) (hG : Continuous (diffusionGenerator a b f)) :
    Martingale (diffusionTestCompensator a b f) diffusionPathHistory P := by
  refine ⟨fun t => stronglyMeasurable_diffusionTestCompensator a b f hf hG t, ?_⟩
  intro s t hst
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (diffusionPathHistory.le s) (hM.1 t)
  · intro A _ _
    exact (hM.1 s).integrableOn
  · intro A hA _
    exact (hM.2 s t A hst hA).symm
  · exact (stronglyMeasurable_diffusionTestCompensator a b f hf hG s).aestronglyMeasurable

theorem HasDiffusionTestMartingaleIdentities.stopped_integral_zero
    {P : Measure RealPath} [IsProbabilityMeasure P] {a b f : ℝ → ℝ}
    (hM : HasDiffusionTestMartingaleIdentities P a b f)
    (hf : Continuous f) (hG : Continuous (diffusionGenerator a b f))
    (τ : RealPath → Time)
    (hτ : IsStoppingTime diffusionPathHistory (fun w => (τ w : WithTop Time)))
    (T : Time) (hT : ∀ w, τ w ≤ T) :
    Integrable (fun w => diffusionTestCompensator a b f (τ w) w) P ∧
      (∫ w, diffusionTestCompensator a b f (τ w) w ∂P) = 0 := by
  obtain ⟨hi, _, he⟩ := LaguerreGeneral.Internal.continuous_martingale_bounded_stopping_mean
    diffusionPathHistory (diffusionTestCompensator a b f) (hM.martingale hf hG)
    (Eventually.of_forall (continuous_diffusionTestCompensator_path a b f hf hG)) τ hτ T hT
  exact ⟨hi, he.trans (by simp [diffusionTestCompensator])⟩

/-- Interior coefficient continuity suffices for global continuity of the
generator of a smooth test whose topological support is inside the interior. -/
theorem continuous_diffusionGenerator_of_support {I : Set ℝ} (hI : IsOpen I)
    {a b f : ℝ → ℝ} (ha : ContinuousOn a I) (hb : ContinuousOn b I)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hsupport : tsupport f ⊆ I) :
    Continuous (diffusionGenerator a b f) := by
  have hd : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by simp)
  have hdd : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv 2 (by simp)
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ I
  · exact ((ha.continuousAt (hI.mem_nhds hx)).mul hdd.continuousAt).add
      ((hb.continuousAt (hI.mem_nhds hx)).mul hd.continuousAt)
  · have hnot : x ∉ tsupport f := fun h => hx (hsupport h)
    have hnb : (tsupport f)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hnot
    have heq : diffusionGenerator a b f =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hnb] with y hy
      have hd0 : deriv f y = 0 := deriv_of_notMem_tsupport hy
      have hdd0 : iteratedDeriv 2 f y = 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact deriv_of_notMem_tsupport (fun h => hy (tsupport_deriv_subset h))
      simp only [diffusionGenerator, hd0, hdd0, mul_zero, add_zero]
    exact continuousAt_const.congr_of_eventuallyEq heq



theorem SolvesDiffusionMartingaleProblem.coordinate_cutoff_martingales
    {I : Set ℝ} {a b : ℝ → ℝ} {P : Measure RealPath} [IsProbabilityMeasure P] {l u : ℝ}
    (hMP : SolvesDiffusionMartingaleProblem I a b P) (hI : IsOpen I)
    (ha : ContinuousOn a I) (hb : ContinuousOn b I) (C : DiffusionCoordinateCutoffs I l u) :
    Martingale (diffusionTestCompensator a b C.coordinate) diffusionPathHistory P ∧
      Martingale (diffusionTestCompensator a b C.square) diffusionPathHistory P := by
  obtain ⟨hc, hs⟩ := hMP.coordinate_cutoff_identities C
  exact ⟨hc.martingale C.coordinate_smooth.continuous
      (continuous_diffusionGenerator_of_support hI ha hb C.coordinate_smooth C.coordinate_support),
    hs.martingale C.square_smooth.continuous
      (continuous_diffusionGenerator_of_support hI ha hb C.square_smooth C.square_support)⟩



theorem SolvesDiffusionMartingaleProblem.stopped_coordinate_identity
    {I : Set ℝ} {a b : ℝ → ℝ} {P : Measure RealPath} [IsProbabilityMeasure P] {l u : ℝ}
    (hMP : SolvesDiffusionMartingaleProblem I a b P) (hI : IsOpen I)
    (ha : ContinuousOn a I) (hb : ContinuousOn b I) (C : DiffusionCoordinateCutoffs I l u)
    (τ : RealPath → Time)
    (hτ : IsStoppingTime diffusionPathHistory (fun w => (τ w : WithTop Time)))
    (T : Time) (hT : ∀ w, τ w ≤ T)
    (hinside : ∀ᵐ w ∂P, ∀ s : Time, s ≤ τ w → w.val s ∈ Set.Icc l u) :
    Integrable (fun w => w.val (τ w) - w.val 0 -
      ∫ r in (0 : ℝ)..(τ w : ℝ), b (w.val r.toNNReal)) P ∧
      (∫ w, w.val (τ w) - w.val 0 -
        (∫ r in (0 : ℝ)..(τ w : ℝ), b (w.val r.toNNReal)) ∂P) = 0 := by
  have hM := (hMP.coordinate_cutoff_identities C).1
  have hout := hM.stopped_integral_zero C.coordinate_smooth.continuous
    (continuous_diffusionGenerator_of_support hI ha hb C.coordinate_smooth C.coordinate_support)
    τ hτ T hT
  have heq := hinside.mono fun w hw => C.coordinate_compensator_eq a b (τ w) w hw
  exact ⟨hout.1.congr heq, (integral_congr_ae heq).symm.trans hout.2⟩

theorem SolvesDiffusionMartingaleProblem.stopped_square_identity
    {I : Set ℝ} {a b : ℝ → ℝ} {P : Measure RealPath} [IsProbabilityMeasure P] {l u : ℝ}
    (hMP : SolvesDiffusionMartingaleProblem I a b P) (hI : IsOpen I)
    (ha : ContinuousOn a I) (hb : ContinuousOn b I) (C : DiffusionCoordinateCutoffs I l u)
    (τ : RealPath → Time)
    (hτ : IsStoppingTime diffusionPathHistory (fun w => (τ w : WithTop Time)))
    (T : Time) (hT : ∀ w, τ w ≤ T)
    (hinside : ∀ᵐ w ∂P, ∀ s : Time, s ≤ τ w → w.val s ∈ Set.Icc l u) :
    Integrable (fun w => (w.val (τ w)) ^ 2 - (w.val 0) ^ 2 -
      ∫ r in (0 : ℝ)..(τ w : ℝ),
        2 * a (w.val r.toNNReal) + 2 * w.val r.toNNReal * b (w.val r.toNNReal)) P ∧
      (∫ w, (w.val (τ w)) ^ 2 - (w.val 0) ^ 2 -
        (∫ r in (0 : ℝ)..(τ w : ℝ),
          2 * a (w.val r.toNNReal) + 2 * w.val r.toNNReal * b (w.val r.toNNReal)) ∂P) = 0 := by
  have hM := (hMP.coordinate_cutoff_identities C).2
  have hout := hM.stopped_integral_zero C.square_smooth.continuous
    (continuous_diffusionGenerator_of_support hI ha hb C.square_smooth C.square_support)
    τ hτ T hT
  have heq := hinside.mono fun w hw => C.square_compensator_eq a b (τ w) w hw
  exact ⟨hout.1.congr heq, (integral_congr_ae heq).symm.trans hout.2⟩

end MatrixBMDrift
