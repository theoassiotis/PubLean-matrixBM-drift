module
public import MatrixBMDrift.Section4LocalTimeArrayContactCutoff

/-! Compact-chart exhaustion closes the third-contact null step from a
literal cumulative own-curvature limit and the verified Gibbs marginals. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.LinearTraceOccupation
namespace MatrixBMDrift

/-- Countable exhaustion removes the spatial localization without requiring
an ambient-open interlacing carrier. -/
theorem ae_array_contact_null_of_localized
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ} (hn : 0 < n)
    (X : Time → Ω → HalfArray n) (K : Ω → StieltjesFunction Time) (T : Time)
    (j k : Particle n) (hCarrier : ∀ᵐ ω ∂P, ∀ t, InHalfArray (X t ω))
    (hlocal : ∀ m : ℕ, ∀ᵐ ω ∂P,
      ((K ω).measure.restrict (Icc 0 T))
        {t | arrayLocalizedContactGap j k m (X t ω)=0}=0) :
    ∀ᵐ ω ∂P, ((K ω).measure.restrict (Icc 0 T))
      {t | X t ω j.1 j.2=X t ω k.1 k.2}=0 := by
  filter_upwards [hCarrier, ae_all_iff.mpr hlocal] with ω hc hl
  apply measure_mono_null _ (measure_iUnion_null hl)
  intro t ht
  obtain ⟨m,hm⟩ := exists_arrayContactCutoff_eq_one hn (hc t)
  exact mem_iUnion.mpr ⟨m, (arrayLocalizedContactGap_eq_zero_iff j k m (X t ω)).mpr ⟨ht,hm⟩⟩

/-- Continuous coefficients on the physical interval yield measurable
compositions on positive paths, regardless of their arbitrary extension. -/
lemma aestronglyMeasurable_of_positive_comp
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (a : ℝ → ℝ)
    (ha : ContinuousOn a (Ioi 0)) (Z : Ω → ℝ) (hZ : Measurable Z)
    (hpos : ∀ᵐ ω ∂P, 0 < Z ω) : AEStronglyMeasurable (fun ω => a (Z ω)) P := by
  classical
  let f := (Ioi (0:ℝ)).piecewise a (fun _ => 0)
  have hfm : Measurable f := ha.measurable_piecewise continuousOn_const measurableSet_Ioi
  apply ((hfm.comp hZ).stronglyMeasurable.aestronglyMeasurable).congr
  filter_upwards [hpos] with ω hω
  exact piecewise_eq_of_mem (Ioi (0:ℝ)) a (fun _ => 0) hω

/-- A genuine compact-localized Gibbs occupation bound gives the complete
third-contact null conclusion. All spatial cutoffs, domination, bracket
bounds, and countable exhaustion are constructed here. The only remaining
stochastic premise is the actual cumulative regulator curvature limit. -/
theorem gibbsArray_ae_third_contact_null_of_curvature
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (D : DiffusionFamily)
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (ha : ContinuousOn D.a (Ioi 0)) (ha0 : ∀ z > 0, 0 ≤ D.a z)
    (X : Time → Ω → HalfArray n) (hXm : ∀ t, Measurable (X t))
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hCarrier : ∀ᵐ ω ∂P, ∀ t, InHalfArray (X t ω))
    (M : Time → Measure (Row n)) (hM : ∀ t, IsProbabilityMeasure (M t))
    (hLaw : ∀ t, P.map (X t) = gibbsLaw hn D.a D.b D.eigenfunction rate (M t))
    (i j : Particle n) (hij : i ≠ j)
    (hi : i.1.val < (topLevel hn).val) (hj : j.1.val < (topLevel hn).val)
    (k : {k : Particle n // ¬(k=i ∨ k=j)})
    (K : Ω → StieltjesFunction Time)
    (hKm : ∀ t, AEStronglyMeasurable (fun ω => K ω t) P)
    (hKc : ∀ᵐ ω ∂P, Continuous (K ω))
    (hcurv : ∀ t, TendstoInMeasure P
      (fun (s : ℕ) ω => (1/2:ℝ)*curvatureIntegral
        (fun t ω => X t ω i.1 i.2-X t ω j.1 j.2)
        (fun t ω => 2*D.a (X t ω i.1 i.2)+2*D.a (X t ω j.1 j.2))
        (fun _ => t) (1/(s+1:ℝ)) ω) atTop (fun ω => K ω t)) (T : Time) :
    ∀ᵐ ω ∂P, ((K ω).measure.restrict (Icc 0 T))
      {t | X t ω j.1 j.2=X t ω k.val.1 k.val.2}=0 := by
  let Z := fun t ω => X t ω i.1 i.2-X t ω j.1 j.2
  let Q := fun t ω => 2*D.a (X t ω i.1 i.2)+2*D.a (X t ω j.1 j.2)
  have hcoord (p : Particle n) (t : Time) : Measurable (fun ω => X t ω p.1 p.2) :=
    (measurable_pi_apply p.2).comp ((measurable_pi_apply p.1).comp (hXm t))
  have hac (p : Particle n) : ∀ᵐ ω ∂P, Continuous (fun t => D.a (X t ω p.1 p.2)) := by
    filter_upwards [hXc,hCarrier] with ω hc hp
    have hpc : Continuous (fun x : HalfArray n => x p.1 p.2) :=
      (continuous_apply p.2).comp (continuous_apply p.1)
    exact ha.comp_continuous (hpc.comp hc) (fun t => (hp t).1 p.1 |>.1 p.2)
  have hQm (t : Time) : AEStronglyMeasurable (Q t) P := by
    have hm (p : Particle n) := aestronglyMeasurable_of_positive_comp P D.a ha
      (fun ω => X t ω p.1 p.2) (hcoord p t)
      (hCarrier.mono (fun ω hp => (hp t).1 p.1 |>.1 p.2))
    exact ((hm i).const_mul 2).add ((hm j).const_mul 2)
  have hQc : ∀ᵐ ω ∂P, Continuous (fun t => Q t ω) := by
    filter_upwards [hac i,hac j] with ω hi hj
    exact (continuous_const.mul hi).add (continuous_const.mul hj)
  have hQpos : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Q t ω := by
    filter_upwards [hCarrier] with ω hp t
    exact add_nonneg (mul_nonneg (by norm_num) (ha0 _ ((hp t).1 i.1 |>.1 i.2)))
      (mul_nonneg (by norm_num) (ha0 _ ((hp t).1 j.1 |>.1 j.2)))
  apply ae_array_contact_null_of_localized P hn X K T j k.val hCarrier
  intro m
  obtain ⟨B,hB,hQB⟩ := exists_arrayContactChart_bracket_bound m D.a ha i j
  obtain ⟨C,hC⟩ := gibbsArray_neighbor_curvature_occupation_bound hn D hI hcoef hzero hentrance
    rate hrate hr0 hrD X hXm hXc M hM hLaw (arrayContactChart m) (isCompact_arrayContactChart m)
    (fun x hx => arrayContactChart_carrier m hx) (arrayContactWeight m B)
    (measurable_arrayContactWeight m B) B hB (arrayContactWeight_le m B)
    (fun x hx => arrayContactWeight_eq_zero m B hx) i j hij hi hj (fun r => r k)
    (measurable_pi_apply k) (-(m+1:ℝ)) (m+1:ℝ) (m+1:ℝ) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  apply ae_neighbor_contact_null_of_array_curvature_domination P X i j hij (fun r => r k)
    (-(m+1:ℝ)) (m+1:ℝ) (m+1:ℝ) B (arrayContactWeight m B) C T
    Z Q (fun t ω => arrayLocalizedContactGap j k.val m (X t ω)) K
    (fun t => ((hcoord i t).sub (hcoord j t)).stronglyMeasurable.aestronglyMeasurable)
    hQm (fun t => ((continuous_arrayLocalizedContactGap j k.val m).measurable.comp
      (hXm t)).stronglyMeasurable.aestronglyMeasurable) hKm
    (hXc.mono (fun ω hc => (((continuous_apply i.2).comp (continuous_apply i.1)).comp hc).sub
      (((continuous_apply j.2).comp (continuous_apply j.1)).comp hc))) hQc
    (hXc.mono (fun ω hc => (continuous_arrayLocalizedContactGap j k.val m).comp hc)) hKc
    hQpos hcurv (fun d t ω => arrayContactTest i j hij k m d (X t ω))
    (fun d t => ((continuous_arrayContactTest i j hij k m d).measurable.comp
      (hXm t)).stronglyMeasurable.aestronglyMeasurable)
    (fun d => hXc.mono (fun ω hc => (continuous_arrayContactTest i j hij k m d).comp hc))
    (fun d => ae_of_all _ (fun ω t _ => (arrayContactTest_bounds i j hij k m d _).1))
    (fun d => ae_of_all _ (fun ω t _ ht => le_of_eq
      (arrayContactTest_eq_one_on_localizedContact i j hij k m d _ ht).symm))
  · intro d s
    filter_upwards [hCarrier] with ω hp
    exact ae_of_all _ (fun r => arrayContactTest_curvature_domination i j hij k m d B
      (Q r.toNNReal ω) (1/(s+1:ℝ)) hB (X r.toNNReal ω) (hp _) (hQB _))
  · intro d s
    exact hC _ _ (by positivity) (by positivity) T

end MatrixBMDrift
