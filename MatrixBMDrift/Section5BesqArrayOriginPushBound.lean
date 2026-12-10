module
public import MatrixBMDrift.Section5BesqArrayOriginPushCompact

/-! A finite expected compactly weighted individual BESQ push bound.
The constant is chart dependent; no uniform boundary or small-rate estimate is asserted. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.LinearTraceOccupation
namespace MatrixBMDrift

/-- A concrete finite compact-cutoff expectation for an actual individual
curvature-limit push. Only the wall coordinate must be below the top row. -/
theorem gibbsArray_besq_compact_push_expectation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (D : DiffusionFamily)
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (X : Time → Ω → HalfArray n) (hXm : ∀ t, Measurable (X t))
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hCarrier : ∀ᵐ ω ∂P, ∀ t, InHalfArray (X t ω))
    (M : Time → Measure (Row n)) (hM : ∀ t, IsProbabilityMeasure (M t))
    (hLaw : ∀ t, P.map (X t) = gibbsLaw hn D.a D.b D.eigenfunction rate (M t))
    (i j : Particle n) (hij : i ≠ j) (hi : i.1.val < (topLevel hn).val)
    (K : Ω → StieltjesFunction Time)
    (hcurv : ∀ t, TendstoInMeasure P (fun (k : ℕ) ω => (1/2:ℝ)*curvatureIntegral
      (fun t ω => X t ω i.1 i.2-X t ω j.1 j.2)
      (fun t ω => 4*X t ω i.1 i.2+4*X t ω j.1 j.2)
      (fun _ => t) (1/(k+1:ℝ)) ω) atTop (fun ω => K ω t))
    (m : ℕ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ T : Time,
      (∫⁻ ω, ENNReal.ofReal (∫ t in Icc 0 T, arrayContactCutoff m (X t ω)
        ∂(K ω).measure) ∂P) ≤ A*ENNReal.ofReal (T:ℝ) := by
  let R : ℝ := m+1
  let B : ℝ := 4*R
  let w := @arrayContactWeight n m B
  obtain ⟨C,hC⟩ := gibbsArray_one_lower_curvature_occupation_bound hn D hI hcoef hzero hentrance
    rate hrate hr0 hrD X hXm hXc M hM hLaw (arrayContactChart m) (isCompact_arrayContactChart m)
    (fun _ hx => arrayContactChart_carrier m hx) w (measurable_arrayContactWeight m B)
    B (by dsimp [B,R]; positivity) (arrayContactWeight_le m B)
    (fun _ hx => arrayContactWeight_eq_zero m B hx) i j hij hi R (by dsimp [R]; positivity)
  let A := (2*ENNReal.ofReal ((C:ℝ)*B))*ENNReal.ofReal (max 1 (2*R)) *
    (ENNReal.ofReal (max 1 (2*R))) ^ Fintype.card {k : Particle n // ¬(k=i ∨ k=j)}
  refine ⟨A,by dsimp [A]; finiteness,fun T => ?_⟩
  let Z := fun t ω => X t ω i.1 i.2-X t ω j.1 j.2
  let Q := fun t ω => 4*X t ω i.1 i.2+4*X t ω j.1 j.2
  let l := fun t ω => arrayContactCutoff m (X t ω)
  have hm (p : Particle n) (t : Time) : Measurable (fun ω => X t ω p.1 p.2) :=
    (measurable_pi_apply p.2).comp ((measurable_pi_apply p.1).comp (hXm t))
  have hc (p : Particle n) : ∀ᵐ ω ∂P, Continuous (fun t => X t ω p.1 p.2) :=
    hXc.mono (fun _ h => (continuous_apply p.2).comp ((continuous_apply p.1).comp h))
  have hQpos : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Q t ω := by
    filter_upwards [hCarrier] with ω hx t
    dsimp [Q]
    exact add_nonneg (mul_nonneg (by norm_num) (((hx t).1 i.1).1 i.2).le)
      (mul_nonneg (by norm_num) (((hx t).1 j.1).1 j.2).le)
  apply weighted_push_expectation_of_curvature_bound P Z Q l K T
    (fun t => ((hm i t).sub (hm j t)).aestronglyMeasurable)
    (fun t => ((measurable_const.mul (hm i t)).add (measurable_const.mul (hm j t))).aestronglyMeasurable)
    (fun t => ((continuous_arrayContactCutoff m).measurable.comp (hXm t)).aestronglyMeasurable)
    (by filter_upwards [hc i,hc j] with ω hi hj; exact hi.sub hj)
    (by filter_upwards [hc i,hc j] with ω hi hj; exact (continuous_const.mul hi).add (continuous_const.mul hj))
    (hXc.mono fun _ h => (continuous_arrayContactCutoff m).comp h) hQpos hcurv
  intro k
  apply le_trans (lintegral_half_curvature_le_of_domination P Z Q l
    (fun r ω => arrayNeighborCurvatureCost i j hij (fun _ => 0) (-R) R R (1/(k+1:ℝ)) R w
      (X r.toNNReal ω)) (1/(k+1:ℝ)) T hQpos
      (ae_of_all _ (fun ω t => (arrayContactCutoff_bounds m (X t ω)).1)) _) (hC _ (by positivity) T)
  filter_upwards [hCarrier] with ω hx
  exact ae_of_all _ (fun r => arrayContactCutoff_besq_curvature_domination i j hij m _
    (X r.toNNReal ω) (hx r.toNNReal))

end MatrixBMDrift
