module
public import MatrixBMDrift.Section4LocalTimeArrayContactLeft

/-! Canonical stochastic integrals of the literal supplied noises on the
original Brownian/initial-array filtration, with simultaneous-time equations. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open MatrixBougerol.CanonicalItoLeftSum
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.LinearTraceOccupation
namespace MatrixBMDrift

/-- A Borel extension of the literal physical noise; on every genuine path it
agrees at all times with `sqrt (2*a(X))`. -/
def arrayTanakaNoise {Ω : Type*} {n : ℕ} (a : ℝ → ℝ)
    (X : Time → Ω → HalfArray n) (p : Particle n) (t : Time) (ω : Ω) : ℝ :=
  Real.sqrt (2*localTimePositiveExtension a (X t ω p.1 p.2))

abbrev arrayTanakaFiltration
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b) :=
  halfArrayDriverFiltration W (X 0) hRef.2.1 hRef.2.2.1

lemma IsReflectedHalfArray.arrayTanakaNoise_adapted
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b) (ha : ContinuousOn a (Ioi 0)) (p : Particle n) :
    StronglyAdapted (arrayTanakaFiltration hRef) (arrayTanakaNoise a X p) := by
  intro t
  have hm := (hRef.2.2.2.2.2.2.1 t).1
  have hf : Measurable (fun z => Real.sqrt (2*localTimePositiveExtension a z)) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.mul (measurable_localTimePositiveExtension ha))
  exact (hf.comp ((measurable_pi_apply p.2).comp ((measurable_pi_apply p.1).comp hm))).stronglyMeasurable

lemma IsReflectedHalfArray.arrayTanakaNoise_continuous
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b) (ha : ContinuousOn a (Ioi 0)) (p : Particle n) :
    ∀ᵐ ω ∂P, Continuous (fun t => arrayTanakaNoise a X p t ω) := by
  filter_upwards [hRef.2.2.2.2.2.2.2.1] with ω hp
  have hx : Continuous (fun t => X t ω p.1 p.2) :=
    (continuous_apply p.2).comp ((continuous_apply p.1).comp hp.2.1)
  have hc := ha.comp_continuous hx (fun t => (hp.1 t).1 p.1 |>.1 p.2)
  have hσ : Continuous (fun t => Real.sqrt (2*a (X t ω p.1 p.2))) :=
    (continuous_const.mul hc).sqrt
  apply hσ.congr
  intro t
  simp only [arrayTanakaNoise,localTimePositiveExtension_of_pos a ((hp.1 t).1 p.1 |>.1 p.2)]

lemma IsReflectedHalfArray.arrayTanakaNoise_eq_physical
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b) :
    ∀ᵐ ω ∂P, ∀ p : Particle n, ∀ t,
      arrayTanakaNoise a X p t ω=Real.sqrt (2*a (X t ω p.1 p.2)) := by
  filter_upwards [hRef.2.2.2.2.2.2.2.1] with ω hp p t
  simp only [arrayTanakaNoise,localTimePositiveExtension_of_pos a ((hp.1 t).1 p.1 |>.1 p.2)]

lemma IsReflectedHalfArray.arrayTanakaDriver_adapted
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b) (p : Particle n) :
    StronglyAdapted (arrayTanakaFiltration hRef) (fun t ω => W t ω p.1 p.2) :=
  halfArrayDriverFiltration_driver_adapted W (X 0) hRef.2.1 hRef.2.2.1 p

lemma IsReflectedHalfArray.arrayTanakaDriver_independent
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b) (p : Particle n) :
    ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W t ω p.1 p.2-W s ω p.1 p.2) inferInstance)
      (arrayTanakaFiltration hRef s) P :=
  fun _s _t hst => halfArrayDriverFiltration_increment_indep W (X 0) hRef.2.1 hRef.2.2.1
    hRef.2.2.2.1 hRef.2.2.2.2.1 hRef.2.2.2.2.2.1 p hst

/-- The actual canonical local integral of the supplied physical noise,
relative to the unchanged original Brownian coordinate and filtration. -/
def arrayTanakaIto
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b) (ha : ContinuousOn a (Ioi 0)) (p : Particle n) :
    Time → Ω → ℝ :=
  continuousLocalIto (hRef.2.2.2.1 p) (arrayTanakaFiltration hRef)
    (hRef.arrayTanakaDriver_adapted p) (hRef.arrayTanakaDriver_independent p)
    (arrayTanakaNoise a X p) (hRef.arrayTanakaNoise_adapted ha p) (hRef.arrayTanakaNoise_continuous ha p)

lemma arrayTanakaIto_continuous
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b) (ha : ContinuousOn a (Ioi 0)) (p : Particle n) :
    ∀ᵐ ω ∂P, Continuous (fun t => arrayTanakaIto hRef ha p t ω) :=
  (continuousLocalIto_spec (hRef.2.2.2.1 p) (arrayTanakaFiltration hRef)
    (hRef.arrayTanakaDriver_adapted p) (hRef.arrayTanakaDriver_independent p)
    (arrayTanakaNoise a X p) (hRef.arrayTanakaNoise_adapted ha p) (hRef.arrayTanakaNoise_continuous ha p)).2.1

/-- The literal supplied scalar SDE agrees with its original-basis canonical
local integral. Equality is first proved at each deterministic horizon. -/
theorem IsReflectedHalfArray.arrayTanakaIto_equation_at
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b) (ha : ContinuousOn a (Ioi 0))
    (p : Particle n) (T : Time) :
    ∀ᵐ ω ∂P, X T ω p.1 p.2-X 0 ω p.1 p.2 = arrayTanakaIto hRef ha p T ω +
      (∫ r in Ioc (0:ℝ) (T:ℝ), b p.1 (X r.toNNReal ω p.1 p.2)) +
      L T ω p.1 p.2-U T ω p.1 p.2 := by
  have hs := hRef.2.2.2.2.2.2.2.2 p T
  have hsource : TendstoInMeasure P
      (itoSum (arrayTanakaNoise a X p) (fun t ω => W t ω p.1 p.2) T) atTop
      (fun ω => X T ω p.1 p.2-X 0 ω p.1 p.2-
        (∫ r in Ioc (0:ℝ) (T:ℝ), b p.1 (X r.toNNReal ω p.1 p.2))-
        L T ω p.1 p.2+U T ω p.1 p.2) := by
    apply hs.congr
    · intro m
      filter_upwards [hRef.arrayTanakaNoise_eq_physical] with ω hp
      unfold itoSum
      congr 1
      funext l
      rw [hp]
    · exact ae_of_all _ (fun ω => by dsimp only; rw [intervalIntegral.integral_of_le T.coe_nonneg])
  have hcanonical := continuousLocalIto_leftSum_tendstoInMeasure (hRef.2.2.2.1 p)
    (arrayTanakaFiltration hRef) (hRef.arrayTanakaDriver_adapted p)
    (hRef.arrayTanakaDriver_independent p) (arrayTanakaNoise a X p)
    (hRef.arrayTanakaNoise_adapted ha p) (hRef.arrayTanakaNoise_continuous ha p) T
  rw [← itoSum_eq_randomLeftSum] at hcanonical
  filter_upwards [tendstoInMeasure_ae_unique hsource hcanonical] with ω he
  change _ = arrayTanakaIto hRef ha p T ω at he
  linarith only [he]

/-- Continuity and the countable-dense-time argument put the original scalar
canonical SDE on one event for every time. -/
theorem IsReflectedHalfArray.arrayTanakaIto_equation
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b) (ha : ContinuousOn a (Ioi 0))
    (hb : ∀ k, ContinuousOn (b k) (Ioi 0)) (p : Particle n) :
    ∀ᵐ ω ∂P, ∀ T : Time, X T ω p.1 p.2-X 0 ω p.1 p.2 = arrayTanakaIto hRef ha p T ω +
      (∫ r in Ioc (0:ℝ) (T:ℝ), b p.1 (X r.toNNReal ω p.1 p.2)) +
      L T ω p.1 p.2-U T ω p.1 p.2 := by
  have hleft : ∀ᵐ ω ∂P, Continuous (fun t => X t ω p.1 p.2-X 0 ω p.1 p.2) := by
    filter_upwards [hRef.2.2.2.2.2.2.2.1] with ω hp
    exact ((continuous_apply p.2).comp ((continuous_apply p.1).comp hp.2.1)).sub continuous_const
  have hright : ∀ᵐ ω ∂P, Continuous (fun t => arrayTanakaIto hRef ha p t ω +
      (∫ r in Ioc (0:ℝ) (t:ℝ), b p.1 (X r.toNNReal ω p.1 p.2)) +
      L t ω p.1 p.2-U t ω p.1 p.2) := by
    filter_upwards [hRef.2.2.2.2.2.2.2.1,arrayTanakaIto_continuous hRef ha p] with ω hp hI
    have hx : Continuous (fun t => X t ω p.1 p.2) :=
      (continuous_apply p.2).comp ((continuous_apply p.1).comp hp.2.1)
    have hd := (hb p.1).comp_continuous hx (fun t => (hp.1 t).1 p.1 |>.1 p.2)
    exact ((hI.add (continuous_time_integral_of_path (fun t ω => b p.1 (X t ω p.1 p.2)) ω hd)).add
      (hp.2.2 p).1.2.1).sub (hp.2.2 p).2.2.1
  exact continuous_process_indistinguishable _ _ hleft hright (hRef.arrayTanakaIto_equation_at ha p)

end MatrixBMDrift
