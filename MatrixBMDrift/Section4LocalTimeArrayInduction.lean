module
public import MatrixBMDrift.Section4LocalTimeArrayLimitCoefficients
public import MatrixBMDrift.Section4LocalTimeGibbsExpectation
public import MatrixBMDrift.Section4GeneralSuppliedLaws

/-! # Actual Gibbs array neighbor-curvature occupation estimates

The fixed-time Gibbs estimate is transported to the literal supplied array
and integrated in time. Joint measurability is obtained by one full-path
repair, and the resulting bound is returned for the original paths.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- The existing scalar-split neighboring strip test read on the actual array. -/
def arrayNeighborCurvatureCost {n : ℕ} (i j : Particle n) (hij : i ≠ j)
    (wall : ({k : Particle n // ¬(k=i ∨ k=j)} → ℝ) → ℝ)
    (a b R ε δ : ℝ) (w : HalfArray n → ℝ≥0∞) (x : HalfArray n) : ℝ≥0∞ :=
  neighborCurvatureTest (univ.pi (fun _ => Icc (-R) R)) wall a b ε δ (fun _ => 1)
    (twoCoordinateSplit i j hij
      ((MeasurableEquiv.piCurry (fun (k : Level n) (_ : Fin (rowWidth k)) => ℝ)).symm x))*w x

lemma measurable_arrayNeighborCurvatureCost {n : ℕ} (i j : Particle n) (hij : i ≠ j)
    (wall : ({k : Particle n // ¬(k=i ∨ k=j)} → ℝ) → ℝ) (hwall : Measurable wall)
    (a b R ε δ : ℝ) (hε : 0 < ε) (w : HalfArray n → ℝ≥0∞) (hw : Measurable w) :
    Measurable (arrayNeighborCurvatureCost i j hij wall a b R ε δ w) :=
  ((measurable_neighborCurvatureTest _ (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
    wall hwall a b ε δ hε _ measurable_const).comp
      ((twoCoordinateSplit i j hij).measurable.comp
        (MeasurableEquiv.piCurry (fun (k : Level n) (_ : Fin (rowWidth k)) => ℝ)).symm.measurable)).mul hw

/-- Uniform Gibbs marginals give the compact neighboring curvature bound
on literal continuous array paths, without assuming raw joint measurability. -/
theorem gibbsArray_neighbor_curvature_occupation_bound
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
    (hi : i.1.val < (topLevel hn).val) (hj : j.1.val < (topLevel hn).val)
    (wall : ({k : Particle n // ¬(k=i ∨ k=j)} → ℝ) → ℝ) (hwall : Measurable wall)
    (a b R : ℝ) (hab : a ≤ b) :
    ∃ C : ℝ≥0, ∀ ε δ : ℝ, 0 < ε → 0 ≤ δ → ∀ T : Time,
      (∫⁻ ω, (∫⁻ r in Ioc (0:ℝ) (T:ℝ),
        arrayNeighborCurvatureCost i j hij wall a b R ε δ w (X r.toNNReal ω)) ∂P) ≤
      (ENNReal.ofReal (4*(C:ℝ)*B*δ) *
        (ENNReal.ofReal (max 1 (2*R))) ^ Fintype.card {k : Particle n // ¬(k=i ∨ k=j)}) *
        ENNReal.ofReal (T:ℝ) := by
  classical
  obtain ⟨C,hC⟩ := gibbsLaw_compact_neighbor_curvature_bound hn D hI hcoef hzero hentrance
    rate hrate hr0 hrD K hK hCarrier w hwm B hB hwB hwsupp i j hij hi hj wall hwall a b R hab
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
  refine ⟨C,fun ε δ hε hδ T => ?_⟩
  let cost := arrayNeighborCurvatureCost i j hij wall a b R ε δ w
  have hcost : Measurable cost := measurable_arrayNeighborCurvatureCost i j hij wall hwall a b R ε δ hε w hwm
  have hF : Measurable (fun p : ℝ × Ω => cost (Y p.1.toNNReal p.2)) := hcost.comp
    (hYjoint.measurable.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
  have hbound (t : Time) : (∫⁻ ω, cost (Y t ω) ∂P) ≤
      ENNReal.ofReal (4*(C:ℝ)*B*δ) *
        (ENNReal.ofReal (max 1 (2*R))) ^ Fintype.card {k : Particle n // ¬(k=i ∨ k=j)} := by
    calc
      _ = ∫⁻ ω, cost (X t ω) ∂P := lintegral_congr_ae (hYX.mono (fun _ h => congrArg cost (h t)))
      _ = ∫⁻ x, cost x ∂gibbsLaw hn D.a D.b D.eigenfunction rate (M t) := by
        rw [← hLaw t,lintegral_map hcost (hXm t)]
      _ ≤ _ := hC (M t) (hM t) ε δ hε hδ
  calc
    _ = ∫⁻ ω, (∫⁻ r in Ioc (0:ℝ) (T:ℝ), cost (Y r.toNNReal ω)) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hYX] with ω hω
      simp only [hω]
      rfl
    _ ≤ _ := lintegral_timeOccupation_le_of_marginal_bound P
      (fun p => cost (Y p.1.toNNReal p.2)) hF T _ (ae_of_all _ (fun r => hbound r.toNNReal))

/-- For the actual supplied physical array, the evolved Gibbs marginals are
proved by Proposition 4.17, so the compact occupation estimate requires only
the original initialization and the explicit compact cutoff premises. -/
theorem IsReflectedHalfArray.gibbs_neighbor_curvature_occupation_bound
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (hYW : ∀ i, let b := wideDrift D.a D.b (D.eigenfunction (rate i))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z))
    (dualP : ℝ → Time → ℝ → ℝ → ℝ)
    (hdual : ∀ i, IsKilledDualDensity D.a
      (wideDrift D.a D.b (D.eigenfunction (rate i))) (dualP (rate i)))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X W L U : Time → Ω → HalfArray n)
    (hRef : IsReflectedHalfArray P X W L U D.a (levelDrift D.a D.b D.eigenfunction rate))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction rate M)
    (K : Set (HalfArray n)) (hK : IsCompact K) (hCarrier : ∀ x ∈ K, InHalfArray x)
    (w : HalfArray n → ℝ≥0∞) (hwm : Measurable w) (B : ℝ) (hB : 0 ≤ B)
    (hwB : ∀ x, w x ≤ ENNReal.ofReal B) (hwsupp : ∀ x ∉ K, w x=0)
    (i j : Particle n) (hij : i ≠ j)
    (hi : i.1.val < (topLevel hn).val) (hj : j.1.val < (topLevel hn).val)
    (wall : ({k : Particle n // ¬(k=i ∨ k=j)} → ℝ) → ℝ) (hwall : Measurable wall)
    (a b R : ℝ) (hab : a ≤ b) :
    ∃ C : ℝ≥0, ∀ ε δ : ℝ, 0 < ε → 0 ≤ δ → ∀ T : Time,
      (∫⁻ ω, (∫⁻ r in Ioc (0:ℝ) (T:ℝ),
        arrayNeighborCurvatureCost i j hij wall a b R ε δ w (X r.toNNReal ω)) ∂P) ≤
      (ENNReal.ofReal (4*(C:ℝ)*B*δ) *
        (ENNReal.ofReal (max 1 (2*R))) ^ Fintype.card {k : Particle n // ¬(k=i ∨ k=j)}) *
        ENNReal.ofReal (T:ℝ) := by
  obtain ⟨Qtop,Q,hMarkov,hDensity,hRows,hEvolution⟩ :=
    section4General_supplied_array_law_of_rate hn D hI hcoef hzero hentrance rate hrate hr0 hrD
      hYW dualP hdual P X W L U hRef M hM hLaw
  have hXm (t : Time) : Measurable (X t) := by
    have hm := hRef.2.2.2.2.2.2.1 t |>.1
    exact hm.mono (sup_le (naturalPast_le W hRef.2.1 t) hRef.2.2.1.comap_le) le_rfl
  let M' (t : Time) := M.bind (Qtop.kernel t)
  have hM' (t : Time) : IsProbabilityMeasure (M' t) := by
    let := Qtop.isMarkov t
    dsimp only [M']
    infer_instance
  exact gibbsArray_neighbor_curvature_occupation_bound hn D hI hcoef hzero hentrance rate hrate hr0 hrD
    X hXm (hRef.2.2.2.2.2.2.2.1.mono (fun _ h => h.2.1)) M' hM' hEvolution
    K hK hCarrier w hwm B hB hwB hwsupp i j hij hi hj wall hwall a b R hab

end MatrixBMDrift
