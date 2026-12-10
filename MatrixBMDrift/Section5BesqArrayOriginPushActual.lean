module
public import MatrixBMDrift.Section5BesqArrayOriginPushBound

/-! Actual separate lower and upper BESQ push expectations on compact carrier charts. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.LinearTraceOccupation
namespace MatrixBMDrift

theorem IsReflectedHalfArray.besq_lower_compact_push_expectation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (D : DiffusionFamily)
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    {X W L U : Time → Ω → HalfArray n} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U D.a b)
    (hBesq : D.a = fun z => 2*z)
    (hb : ∀ k, ContinuousOn (b k) (Ioi 0))
    (M : Time → Measure (Row n)) (hM : ∀ t, IsProbabilityMeasure (M t))
    (hLaw : ∀ t, P.map (X t) = gibbsLaw hn D.a D.b D.eigenfunction rate (M t))
    (i j : Particle n) (hij : i ≠ j)
    (hNeighbor : lowerNeighbor i = some (j.1.val,j.2.val)) (m : ℕ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ T : Time,
      (∫⁻ ω, ENNReal.ofReal (∫ t in Icc 0 T, arrayContactCutoff m (X t ω)
        ∂(localTimeArrayRegulator L i ω).measure) ∂P) ≤ A*ENNReal.ofReal (T:ℝ) := by
  have hg := hRef.2.2.2.2.2.2.2.1
  have hXm (t : Time) : Measurable (X t) :=
    (hRef.2.2.2.2.2.2.1 t).1.mono
      (sup_le (naturalPast_le W hRef.2.1 t) hRef.2.2.1.comap_le) le_rfl
  have ha : ContinuousOn D.a (Ioi 0) := by rw [hBesq]; fun_prop
  have ha0 : ∀ z > 0, 0 ≤ D.a z := by intro z hz; rw [hBesq]; positivity
  have hj := lowerNeighbor_below_top hn i j hNeighbor
  apply gibbsArray_besq_compact_push_expectation hn D hI hcoef hzero hentrance
    rate hrate hr0 hrD X hXm (hg.mono fun _ h => h.2.1) (hg.mono fun _ h => h.1)
    M hM hLaw j i hij.symm hj (localTimeArrayRegulator L i) _ m
  intro t
  have hlimit := hRef.lower_gap_half_curvature_tendsto_of_gibbs_marginals hn D hI hcoef
    hzero hentrance rate hrate hr0 hrD ha hb ha0 M hM hLaw i j hij hNeighbor t
  have hswap (k : ℕ) (ω : Ω) :
      curvatureIntegral (fun t ω => X t ω j.1 j.2-X t ω i.1 i.2)
        (fun t ω => 4*X t ω j.1 j.2+4*X t ω i.1 i.2) (fun _ => t) (1/(k+1:ℝ)) ω =
      curvatureIntegral (fun t ω => X t ω i.1 i.2-X t ω j.1 j.2)
        (fun t ω => 2*D.a (X t ω i.1 i.2)+2*D.a (X t ω j.1 j.2))
        (fun _ => t) (1/(k+1:ℝ)) ω := by
    have he := curvatureIntegral_swap_array_difference X (fun z => 2*z) j i t (1/(k+1:ℝ)) ω
    simp only [hBesq]
    convert he using 1 <;> congr 1 <;> funext t ω <;> ring
  apply hlimit.congr
  · intro k
    exact ae_of_all _ (fun ω => congrArg ((1/2:ℝ)*·) (hswap k ω).symm)
  · filter_upwards [hg] with ω hp
    exact (localTimeArrayRegulator_apply L i ω (hp.2.2 i).1.2.1 (hp.2.2 i).1.2.2.1 t).symm

theorem IsReflectedHalfArray.besq_upper_compact_push_expectation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (D : DiffusionFamily)
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    {X W L U : Time → Ω → HalfArray n} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U D.a b)
    (hBesq : D.a = fun z => 2*z)
    (hb : ∀ k, ContinuousOn (b k) (Ioi 0))
    (M : Time → Measure (Row n)) (hM : ∀ t, IsProbabilityMeasure (M t))
    (hLaw : ∀ t, P.map (X t) = gibbsLaw hn D.a D.b D.eigenfunction rate (M t))
    (i j : Particle n) (hij : i ≠ j)
    (hNeighbor : upperNeighbor i = some (j.1.val,j.2.val)) (m : ℕ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ T : Time,
      (∫⁻ ω, ENNReal.ofReal (∫ t in Icc 0 T, arrayContactCutoff m (X t ω)
        ∂(localTimeArrayRegulator U i ω).measure) ∂P) ≤ A*ENNReal.ofReal (T:ℝ) := by
  have hg := hRef.2.2.2.2.2.2.2.1
  have hXm (t : Time) : Measurable (X t) :=
    (hRef.2.2.2.2.2.2.1 t).1.mono
      (sup_le (naturalPast_le W hRef.2.1 t) hRef.2.2.1.comap_le) le_rfl
  have ha : ContinuousOn D.a (Ioi 0) := by rw [hBesq]; fun_prop
  have ha0 : ∀ z > 0, 0 ≤ D.a z := by intro z hz; rw [hBesq]; positivity
  have hj := upperNeighbor_below_top hn i j hNeighbor
  apply gibbsArray_besq_compact_push_expectation hn D hI hcoef hzero hentrance
    rate hrate hr0 hrD X hXm (hg.mono fun _ h => h.2.1) (hg.mono fun _ h => h.1)
    M hM hLaw j i hij.symm hj (localTimeArrayRegulator U i) _ m
  intro t
  have hlimit := hRef.upper_gap_half_curvature_tendsto_of_gibbs_marginals hn D hI hcoef
    hzero hentrance rate hrate hr0 hrD ha hb ha0 M hM hLaw i j hij hNeighbor t
  have he : (fun t ω => 2*D.a (X t ω j.1 j.2)+2*D.a (X t ω i.1 i.2)) =
      (fun t ω => 4*X t ω j.1 j.2+4*X t ω i.1 i.2) := by
    funext t ω
    simp only [hBesq]
    ring
  rw [he] at hlimit
  apply hlimit.congr
  · intro k
    exact ae_of_all _ (fun _ => rfl)
  · filter_upwards [hg] with ω hp
    exact (localTimeArrayRegulator_apply U i ω (hp.2.2 i).2.2.1 (hp.2.2 i).2.2.2.1 t).symm

end MatrixBMDrift
