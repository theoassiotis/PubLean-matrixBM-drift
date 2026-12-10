module
public import MatrixBMDrift.Section4LocalTimeArrayContactNull

/-! The concrete receiving lower/upper regulator contact step, using the
checked own-gap curvature limit and compact cutoff exhaustion. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.LinearTraceOccupation
namespace MatrixBMDrift

lemma IsReflectedHalfArray.localTimeArrayRegulator_regular
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b) (j : Particle n) :
    ((∀ t, AEStronglyMeasurable (fun ω => localTimeArrayRegulator L j ω t) P) ∧
      ∀ᵐ ω ∂P, Continuous (localTimeArrayRegulator L j ω)) ∧
    ((∀ t, AEStronglyMeasurable (fun ω => localTimeArrayRegulator U j ω t) P) ∧
      ∀ᵐ ω ∂P, Continuous (localTimeArrayRegulator U j ω)) := by
  have hg := hRef.2.2.2.2.2.2.2.1
  have hm (t : Time) := hRef.2.2.2.2.2.2.1 t
  have hle (t : Time) := sup_le (naturalPast_le W hRef.2.1 t) hRef.2.2.1.comap_le
  have hL (t : Time) : AEStronglyMeasurable (fun ω => L t ω j.1 j.2) P :=
    (((measurable_pi_apply j.2).comp ((measurable_pi_apply j.1).comp
      ((hm t).2.1.mono (hle t) le_rfl))).stronglyMeasurable).aestronglyMeasurable
  have hU (t : Time) : AEStronglyMeasurable (fun ω => U t ω j.1 j.2) P :=
    (((measurable_pi_apply j.2).comp ((measurable_pi_apply j.1).comp
      ((hm t).2.2.mono (hle t) le_rfl))).stronglyMeasurable).aestronglyMeasurable
  constructor
  · constructor
    · intro t
      apply (hL t).congr
      filter_upwards [hg] with ω hω
      exact (localTimeArrayRegulator_apply L j ω (hω.2.2 j).1.2.1 (hω.2.2 j).1.2.2.1 t).symm
    · filter_upwards [hg] with ω hω
      have he : (localTimeArrayRegulator L j ω : Time → ℝ) = (fun t => L t ω j.1 j.2) :=
        funext (localTimeArrayRegulator_apply L j ω (hω.2.2 j).1.2.1 (hω.2.2 j).1.2.2.1)
      rw [he]
      exact (hω.2.2 j).1.2.1
  · constructor
    · intro t
      apply (hU t).congr
      filter_upwards [hg] with ω hω
      exact (localTimeArrayRegulator_apply U j ω (hω.2.2 j).2.2.1 (hω.2.2 j).2.2.2.1 t).symm
    · filter_upwards [hg] with ω hω
      have he : (localTimeArrayRegulator U j ω : Time → ℝ) = (fun t => U t ω j.1 j.2) :=
        funext (localTimeArrayRegulator_apply U j ω (hω.2.2 j).2.2.1 (hω.2.2 j).2.2.2.1)
      rw [he]
      exact (hω.2.2 j).2.2.1

lemma curvatureIntegral_swap_array_difference
    {Ω : Type*} {n : ℕ} (X : Time → Ω → HalfArray n) (a : ℝ → ℝ)
    (i j : Particle n) (T : Time) (ε : ℝ) (ω : Ω) :
    curvatureIntegral (fun t ω => X t ω i.1 i.2-X t ω j.1 j.2)
      (fun t ω => 2*a (X t ω i.1 i.2)+2*a (X t ω j.1 j.2)) (fun _ => T) ε ω =
    curvatureIntegral (fun t ω => X t ω j.1 j.2-X t ω i.1 i.2)
      (fun t ω => 2*a (X t ω j.1 j.2)+2*a (X t ω i.1 i.2)) (fun _ => T) ε ω := by
  unfold curvatureIntegral
  apply integral_congr_ae
  exact ae_of_all _ (fun r => by
    dsimp only
    rw [show softAbsoluteCurvature ε (X r.toNNReal ω i.1 i.2-X r.toNNReal ω j.1 j.2) =
      softAbsoluteCurvature ε (X r.toNNReal ω j.1 j.2-X r.toNNReal ω i.1 i.2) by
        unfold softAbsoluteCurvature
        rw [show (X r.toNNReal ω i.1 i.2-X r.toNNReal ω j.1 j.2)^2 =
          (X r.toNNReal ω j.1 j.2-X r.toNNReal ω i.1 i.2)^2 by ring]]
    ring)

/-- The neighboring-regulator induction step for an actual lower push.
The target `k` may be a top particle: only the own particle `j` and its
lower wall `i` need Lebesgue factors. -/
theorem IsReflectedHalfArray.lower_regulator_ae_third_contact_null
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (D : DiffusionFamily)
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    {X W L U : Time → Ω → HalfArray n} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U D.a b)
    (ha : ContinuousOn D.a (Ioi 0)) (hb : ∀ k, ContinuousOn (b k) (Ioi 0))
    (ha0 : ∀ z > 0, 0 ≤ D.a z)
    (M : Time → Measure (Row n)) (hM : ∀ t, IsProbabilityMeasure (M t))
    (hLaw : ∀ t, P.map (X t) = gibbsLaw hn D.a D.b D.eigenfunction rate (M t))
    (i j : Particle n) (hij : i ≠ j)
    (hi : i.1.val < (topLevel hn).val) (hj : j.1.val < (topLevel hn).val)
    (hNeighbor : lowerNeighbor j = some (i.1.val,i.2.val))
    (hAvoid : ∀ t > 0, ∀ᵐ ω ∂P, X t ω j.1 j.2 ≠ X t ω i.1 i.2)
    (hNoNeighbor : ∀ T : Time, ∀ᵐ ω ∂P,
      ((localTimeArrayRegulator L i ω).measure.restrict (Icc 0 T))
        {t | X t ω j.1 j.2=X t ω i.1 i.2}=0 ∧
      ((localTimeArrayRegulator U i ω).measure.restrict (Icc 0 T))
        {t | X t ω j.1 j.2=X t ω i.1 i.2}=0)
    (k : {k : Particle n // ¬(k=i ∨ k=j)}) (T : Time) :
    ∀ᵐ ω ∂P, ((localTimeArrayRegulator L j ω).measure.restrict (Icc 0 T))
      {t | X t ω j.1 j.2=X t ω k.val.1 k.val.2}=0 := by
  have hg := hRef.2.2.2.2.2.2.2.1
  have hXm (t : Time) : Measurable (X t) :=
    (hRef.2.2.2.2.2.2.1 t).1.mono
      (sup_le (naturalPast_le W hRef.2.1 t) hRef.2.2.1.comap_le) le_rfl
  obtain ⟨⟨hKm,hKc⟩,_⟩ := hRef.localTimeArrayRegulator_regular j
  apply gibbsArray_ae_third_contact_null_of_curvature hn D hI hcoef hzero hentrance
    rate hrate hr0 hrD ha ha0 X hXm (hg.mono fun _ h => h.2.1) (hg.mono fun _ h => h.1)
    M hM hLaw i j hij hi hj k (localTimeArrayRegulator L j) hKm hKc _ T
  intro t
  have hlimit := hRef.lower_gap_half_curvature_tendsto ha hb ha0 j i hij.symm hNeighbor
    hAvoid t (hNoNeighbor t)
  apply hlimit.congr
  · intro s
    exact ae_of_all _ (fun ω => congrArg ((1/2:ℝ) * ·)
      (curvatureIntegral_swap_array_difference X D.a j i t (1/(s+1:ℝ)) ω))
  · filter_upwards [hg] with ω hp
    exact (localTimeArrayRegulator_apply L j ω (hp.2.2 j).1.2.1 (hp.2.2 j).1.2.2.1 t).symm

/-- The neighboring-regulator induction step for an actual upper push.
The target `k` may be a top particle: only the own particle `j` and its
upper wall `i` need Lebesgue factors. -/
theorem IsReflectedHalfArray.upper_regulator_ae_third_contact_null
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (D : DiffusionFamily)
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    {X W L U : Time → Ω → HalfArray n} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U D.a b)
    (ha : ContinuousOn D.a (Ioi 0)) (hb : ∀ k, ContinuousOn (b k) (Ioi 0))
    (ha0 : ∀ z > 0, 0 ≤ D.a z)
    (M : Time → Measure (Row n)) (hM : ∀ t, IsProbabilityMeasure (M t))
    (hLaw : ∀ t, P.map (X t) = gibbsLaw hn D.a D.b D.eigenfunction rate (M t))
    (i j : Particle n) (hij : i ≠ j)
    (hi : i.1.val < (topLevel hn).val) (hj : j.1.val < (topLevel hn).val)
    (hNeighbor : upperNeighbor j = some (i.1.val,i.2.val))
    (hAvoid : ∀ t > 0, ∀ᵐ ω ∂P, X t ω j.1 j.2 ≠ X t ω i.1 i.2)
    (hNoNeighbor : ∀ T : Time, ∀ᵐ ω ∂P,
      ((localTimeArrayRegulator L i ω).measure.restrict (Icc 0 T))
        {t | X t ω j.1 j.2=X t ω i.1 i.2}=0 ∧
      ((localTimeArrayRegulator U i ω).measure.restrict (Icc 0 T))
        {t | X t ω j.1 j.2=X t ω i.1 i.2}=0)
    (k : {k : Particle n // ¬(k=i ∨ k=j)}) (T : Time) :
    ∀ᵐ ω ∂P, ((localTimeArrayRegulator U j ω).measure.restrict (Icc 0 T))
      {t | X t ω j.1 j.2=X t ω k.val.1 k.val.2}=0 := by
  have hg := hRef.2.2.2.2.2.2.2.1
  have hXm (t : Time) : Measurable (X t) :=
    (hRef.2.2.2.2.2.2.1 t).1.mono
      (sup_le (naturalPast_le W hRef.2.1 t) hRef.2.2.1.comap_le) le_rfl
  obtain ⟨_,⟨hKm,hKc⟩⟩ := hRef.localTimeArrayRegulator_regular j
  apply gibbsArray_ae_third_contact_null_of_curvature hn D hI hcoef hzero hentrance
    rate hrate hr0 hrD ha ha0 X hXm (hg.mono fun _ h => h.2.1) (hg.mono fun _ h => h.1)
    M hM hLaw i j hij hi hj k (localTimeArrayRegulator U j) hKm hKc _ T
  intro t
  have hlimit := hRef.upper_gap_half_curvature_tendsto ha hb ha0 j i hij.symm hNeighbor
    hAvoid t (hNoNeighbor t)
  apply hlimit.congr
  · intro s
    exact ae_of_all _ (fun _ => rfl)
  · filter_upwards [hg] with ω hp
    exact (localTimeArrayRegulator_apply U j ω (hp.2.2 j).2.2.1 (hp.2.2 j).2.2.2.1 t).symm

end MatrixBMDrift
