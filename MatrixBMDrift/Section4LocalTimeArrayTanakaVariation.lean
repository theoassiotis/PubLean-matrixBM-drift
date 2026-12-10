module
public import MatrixBMDrift.Section4LocalTimeArrayTanakaContact

/-! Literal side-indicator finite variation and its contact complement. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Reflection
namespace MatrixBMDrift

def sideIndicator (positive : Bool) (z : ℝ) : ℝ :=
  if positive then (if 0 < z then 1 else 0) else (if z < 0 then 1 else 0)

def contactIndicator (z : ℝ) : ℝ := if z=0 then 1 else 0

lemma measurable_sideIndicator (positive : Bool) : Measurable (sideIndicator positive) := by
  cases positive
  · change Measurable (fun z : ℝ => if z < 0 then (1:ℝ) else 0)
    exact measurable_const.ite measurableSet_Iio measurable_const
  · change Measurable (fun z : ℝ => if 0 < z then (1:ℝ) else 0)
    exact measurable_const.ite measurableSet_Ioi measurable_const
lemma measurable_contactIndicator : Measurable contactIndicator :=
  measurable_const.ite (measurableSet_singleton 0) measurable_const
lemma sideIndicator_bounds (positive : Bool) (z : ℝ) :
    0 ≤ sideIndicator positive z ∧ sideIndicator positive z ≤ 1 := by
  cases positive <;> unfold sideIndicator <;> split_ifs <;> norm_num
lemma contactIndicator_bounds (z : ℝ) : 0 ≤ contactIndicator z ∧ contactIndicator z ≤ 1 := by
  unfold contactIndicator
  split_ifs <;> norm_num
lemma sideIndicator_add_contact (positive : Bool) (z : ℝ)
    (hSign : if positive then 0 ≤ z else z ≤ 0) :
    sideIndicator positive z+contactIndicator z=1 := by
  cases positive
  · have hz : z ≤ 0 := hSign
    by_cases he : z=0
    · simp [sideIndicator,contactIndicator,he]
    · simp [sideIndicator,contactIndicator,he,lt_of_le_of_ne hz he]
  · have hz : 0 ≤ z := hSign
    by_cases he : z=0
    · simp [sideIndicator,contactIndicator,he]
    · simp [sideIndicator,contactIndicator,he,lt_of_le_of_ne hz (Ne.symm he)]

/-- Bounded literal side/contact indicators are integrable against every
finite restricted Stieltjes measure, even though their paths are discontinuous. -/
lemma integrable_indicator_of_finite {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) (hfm : Measurable f)
    (hbound : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : Integrable f μ := by
  apply (integrable_const (1:ℝ)).mono' hfm.aestronglyMeasurable
  exact ae_of_all _ (fun x => by simpa only [Real.norm_of_nonneg (hbound x).1] using (hbound x).2)

/-- Exact complement formula for the literal side indicator against any
continuous supplied push. The point zero causes no boundary atom. -/
theorem stieltjes_side_add_contact
    (positive : Bool) (Z : Time → ℝ) (hZ : Continuous Z)
    (hSign : ∀ t, if positive then 0 ≤ Z t else Z t ≤ 0)
    (K : StieltjesFunction Time) (hK : Continuous K) (hK0 : K 0=0) (T : Time) :
    (∫ t in Icc 0 T, sideIndicator positive (Z t) ∂K.measure) +
    (∫ t in Icc 0 T, contactIndicator (Z t) ∂K.measure)=K T := by
  let μ := K.measure.restrict (Icc 0 T)
  let : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  have hs : Integrable (fun t => sideIndicator positive (Z t)) μ :=
    integrable_indicator_of_finite μ _ ((measurable_sideIndicator positive).comp hZ.measurable)
      (fun t => sideIndicator_bounds positive (Z t))
  have hc : Integrable (fun t => contactIndicator (Z t)) μ :=
    integrable_indicator_of_finite μ _ (measurable_contactIndicator.comp hZ.measurable)
      (fun t => contactIndicator_bounds (Z t))
  rw [← integral_add hs hc]
  have he : (fun t => sideIndicator positive (Z t)+contactIndicator (Z t)) = fun _ => (1:ℝ) :=
    funext (fun t => sideIndicator_add_contact positive (Z t) (hSign t))
  rw [he,setIntegral_const,stieltjes_real_Icc_of_zero K hK hK0 T,smul_eq_mul,mul_one]

/-- On the physical time measure, zero contact occupation makes the literal
side-indicator drift integral equal the full drift integral. -/
theorem integral_side_eq_of_sign_avoid
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (positive : Bool) (Z A : α → ℝ)
    (hSign : ∀ᵐ x ∂μ, if positive then 0 ≤ Z x else Z x ≤ 0)
    (hAvoid : ∀ᵐ x ∂μ, Z x≠0) :
    (∫ x, sideIndicator positive (Z x)*A x ∂μ) = ∫ x, A x ∂μ := by
  apply integral_congr_ae
  filter_upwards [hSign,hAvoid] with x hs hn
  have hc : contactIndicator (Z x)=0 := by simp only [contactIndicator,ite_eq_right hn]
  have hi := sideIndicator_add_contact positive (Z x) hs
  rw [hc,add_zero] at hi
  rw [hi,one_mul]

/-- Literal side-indicator integral against the supplied coordinate push. -/
def arraySidePushIntegral {Ω : Type*} {n : ℕ} (positive : Bool)
    (X R : Time → Ω → HalfArray n) (i j p : Particle n) (T : Time) (ω : Ω) : ℝ :=
  ∫ t in Icc 0 T, sideIndicator positive (X t ω i.1 i.2-X t ω j.1 j.2)
    ∂(localTimeArrayRegulator R p ω).measure

/-- Exact push decomposition into its side and contact parts on every genuine path. -/
lemma IsReflectedHalfArray.arraySidePush_add_contact
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b) (positive : Bool) (i j p : Particle n)
    (hSign : ∀ᵐ ω ∂P, ∀ t,
      if positive then 0 ≤ X t ω i.1 i.2-X t ω j.1 j.2 else X t ω i.1 i.2-X t ω j.1 j.2 ≤ 0) :
    ∀ᵐ ω ∂P, ∀ T : Time,
      arraySidePushIntegral positive X L i j p T ω+arrayContactPushIntegral X L i j p T ω=L T ω p.1 p.2 ∧
      arraySidePushIntegral positive X U i j p T ω+arrayContactPushIntegral X U i j p T ω=U T ω p.1 p.2 := by
  filter_upwards [hRef.2.2.2.2.2.2.2.1,hSign] with ω hp hs T
  have hZ : Continuous (fun t => X t ω i.1 i.2-X t ω j.1 j.2) :=
    ((continuous_apply i.2).comp ((continuous_apply i.1).comp hp.2.1)).sub
      ((continuous_apply j.2).comp ((continuous_apply j.1).comp hp.2.1))
  have hKL : Continuous (localTimeArrayRegulator L p ω) := by
    have he : (localTimeArrayRegulator L p ω : Time → ℝ)=(fun t => L t ω p.1 p.2) :=
      funext (localTimeArrayRegulator_apply L p ω (hp.2.2 p).1.2.1 (hp.2.2 p).1.2.2.1)
    rw [he]; exact (hp.2.2 p).1.2.1
  have hKU : Continuous (localTimeArrayRegulator U p ω) := by
    have he : (localTimeArrayRegulator U p ω : Time → ℝ)=(fun t => U t ω p.1 p.2) :=
      funext (localTimeArrayRegulator_apply U p ω (hp.2.2 p).2.2.1 (hp.2.2 p).2.2.2.1)
    rw [he]; exact (hp.2.2 p).2.2.1
  have hzL : localTimeArrayRegulator L p ω 0=0 :=
    (localTimeArrayRegulator_apply L p ω (hp.2.2 p).1.2.1 (hp.2.2 p).1.2.2.1 0).trans (hp.2.2 p).1.1
  have hzU : localTimeArrayRegulator U p ω 0=0 :=
    (localTimeArrayRegulator_apply U p ω (hp.2.2 p).2.2.1 (hp.2.2 p).2.2.2.1 0).trans (hp.2.2 p).2.1
  constructor
  · simpa only [arraySidePushIntegral,arrayContactPushIntegral,contactIndicator,sub_eq_zero,
      localTimeArrayRegulator_apply L p ω (hp.2.2 p).1.2.1 (hp.2.2 p).1.2.2.1] using
      stieltjes_side_add_contact positive _ hZ hs (localTimeArrayRegulator L p ω) hKL hzL T
  · simpa only [arraySidePushIntegral,arrayContactPushIntegral,contactIndicator,sub_eq_zero,
      localTimeArrayRegulator_apply U p ω (hp.2.2 p).2.2.1 (hp.2.2 p).2.2.2.1] using
      stieltjes_side_add_contact positive _ hZ hs (localTimeArrayRegulator U p ω) hKU hzU T

end MatrixBMDrift
