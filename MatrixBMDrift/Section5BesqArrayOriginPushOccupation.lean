module
public import MatrixBMDrift.Section5BesqArrayOriginPushExpectation

/-! Actual Gibbs time occupation with one lower contact coordinate. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.LinearTraceOccupation
namespace MatrixBMDrift

theorem gibbsArray_one_lower_curvature_occupation_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (D : DiffusionFamily)
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (X : Time → Ω → HalfArray n) (hXm : ∀ t, Measurable (X t))
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (M : Time → Measure (Row n)) (hM : ∀ t, IsProbabilityMeasure (M t))
    (hLaw : ∀ t, P.map (X t) = gibbsLaw hn D.a D.b D.eigenfunction rate (M t))
    (K : Set (HalfArray n)) (hK : IsCompact K) (hCarrier : ∀ x ∈ K, InHalfArray x)
    (w : HalfArray n → ℝ≥0∞) (hwm : Measurable w) (B : ℝ) (hB : 0 ≤ B)
    (hwB : ∀ x, w x ≤ ENNReal.ofReal B) (hwsupp : ∀ x ∉ K, w x=0)
    (i j : Particle n) (hij : i ≠ j)
    (hi : i.1.val < (topLevel hn).val)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ T : Time,
      (∫⁻ ω, (∫⁻ r in Ioc (0:ℝ) (T:ℝ),
        arrayNeighborCurvatureCost i j hij (fun _ => 0) (-R) R R ε R w (X r.toNNReal ω)) ∂P) ≤
      ((2*ENNReal.ofReal ((C:ℝ)*B))*ENNReal.ofReal (max 1 (2*R)) *
        (ENNReal.ofReal (max 1 (2*R))) ^ Fintype.card {k : Particle n // ¬(k=i ∨ k=j)}) *
        ENNReal.ofReal (T:ℝ) := by
  classical
  obtain ⟨C,hC⟩ := gibbsLaw_compact_curvature_one_lower_bound hn D hI hcoef hzero hentrance
    rate hrate hr0 hrD K hK hCarrier w hwm B hB hwB hwsupp i j hij hi R hR
  obtain ⟨G,hG,hfull,hGc⟩ := exists_measurable_full_set hXc
  let Y := fun t ω => G.piecewise (X t) (fun _ => (0 : HalfArray n)) ω
  have hYc (ω : Ω) : Continuous (fun t => Y t ω) := by
    by_cases hω : ω ∈ G
    · simpa only [Y,piecewise_eq_of_mem G _ _ hω] using hGc ω hω
    · simpa only [Y,piecewise_eq_of_notMem G _ _ hω] using
        (continuous_const : Continuous (fun _ : Time => (0 : HalfArray n)))
  have hYm (t : Time) : StronglyMeasurable (Y t) :=
    (hXm t).stronglyMeasurable.piecewise hG stronglyMeasurable_const
  have hYjoint : StronglyMeasurable (Function.uncurry Y) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hYc hYm
  have hYX : ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω := by
    filter_upwards [hfull] with ω hω t
    exact piecewise_eq_of_mem G _ _ hω
  refine ⟨C,fun ε hε T => ?_⟩
  let cost := arrayNeighborCurvatureCost i j hij (fun _ => 0) (-R) R R ε R w
  have hcost : Measurable cost := measurable_arrayNeighborCurvatureCost i j hij (fun _ => 0) measurable_const (-R) R R ε R hε w hwm
  have hF : Measurable (fun p : ℝ × Ω => cost (Y p.1.toNNReal p.2)) := hcost.comp
    (hYjoint.measurable.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
  have hbound (t : Time) : (∫⁻ ω, cost (Y t ω) ∂P) ≤
      (2*ENNReal.ofReal ((C:ℝ)*B))*ENNReal.ofReal (max 1 (2*R)) *
        (ENNReal.ofReal (max 1 (2*R))) ^ Fintype.card {k : Particle n // ¬(k=i ∨ k=j)} := by
    calc
      _ = ∫⁻ ω, cost (X t ω) ∂P := lintegral_congr_ae (hYX.mono (fun _ h => congrArg cost (h t)))
      _ = ∫⁻ x, cost x ∂gibbsLaw hn D.a D.b D.eigenfunction rate (M t) := by
        rw [← hLaw t,lintegral_map hcost (hXm t)]
      _ ≤ _ := hC (M t) (hM t) ε hε
  calc
    _ = ∫⁻ ω, (∫⁻ r in Ioc (0:ℝ) (T:ℝ), cost (Y r.toNNReal ω)) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hYX] with ω hω
      simp only [hω]
      rfl
    _ ≤ _ := lintegral_timeOccupation_le_of_marginal_bound P
      (fun p => cost (Y p.1.toNNReal p.2)) hF T _ (ae_of_all _ (fun r => hbound r.toNNReal))


end MatrixBMDrift
