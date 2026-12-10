module
public import MatrixBMDrift.Section4LocalTimeArrayContactStep

/-! Fixed-time avoidance follows from the literal Lebesgue scalar Gibbs
reference, before any regulator-null induction is invoked. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

lemma gibbsReference_ae_scalar_ne {n : ℕ} (hn : 0 < n) (label : Row n)
    (i j : Particle n) (hij : i ≠ j)
    (hi : i.1.val < (topLevel hn).val) :
    ∀ᵐ x ∂gibbsReference hn label, x i.1 i.2 ≠ x j.1 j.2 := by
  let flat := (MeasurableEquiv.piCurry (fun (k : Level n) (_ : Fin (rowWidth k)) => ℝ)).symm
  have hflat : MeasurePreserving flat (gibbsReference hn label)
      (Measure.pi (gibbsScalarReference hn label)) :=
    ⟨flat.measurable, gibbsReference_map_scalar_coordinates hn label⟩
  have hp := (measurePreserving_twoCoordinateSplit (gibbsScalarReference hn label) i j hij).comp hflat
  rw [gibbsScalarReference_lower hn label i hi] at hp
  have hxy : ∀ᵐ p : ℝ × ℝ ∂(volume : Measure ℝ).prod (gibbsScalarReference hn label j), p.1 ≠ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => p.1 ≠ p.2)
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    apply (Measure.ae_ae_comm (p := fun x y : ℝ => x ≠ y)
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    exact ae_of_all _ (fun y => by simp [ae_iff])
  have hall : ∀ᵐ p ∂(((volume : Measure ℝ).prod (gibbsScalarReference hn label j)).prod
      (Measure.pi (fun k : {k : Particle n // ¬(k=i ∨ k=j)} => gibbsScalarReference hn label k.val))),
      p.1.1 ≠ p.1.2 := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun p : (ℝ × ℝ) × ({k : Particle n // ¬(k=i ∨ k=j)} → ℝ) => p.1.1 ≠ p.1.2)
      (measurableSet_eq_fun measurable_fst.fst measurable_fst.snd).compl).mpr
    exact hxy.mono (fun p hp => ae_of_all _ (fun _ => hp))
  have he := ae_of_ae_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hall)
  simpa only [flat,Function.comp_apply,twoCoordinateSplit_array_fst,twoCoordinateSplit_array_snd] using he

/-- The full Gibbs mixture cannot charge a scalar contact whenever its first
coordinate lies below the top row, regardless of its top-label distribution. -/
theorem gibbsLaw_scalar_contact_null
    {n : ℕ} (hn : 0 < n) (D : DiffusionFamily)
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (M : Measure (Row n)) (i j : Particle n) (hij : i ≠ j)
    (hi : i.1.val < (topLevel hn).val) :
    gibbsLaw hn D.a D.b D.eigenfunction rate M {x | x i.1 i.2=x j.1 j.2}=0 := by
  have hs : MeasurableSet {x : HalfArray n | x i.1 i.2=x j.1 j.2} :=
    measurableSet_eq_fun ((measurable_pi_apply i.2).comp (measurable_pi_apply i.1))
      ((measurable_pi_apply j.2).comp (measurable_pi_apply j.1))
  rw [gibbsLaw, Measure.bind_apply hs
    (measurable_deterministicGibbs hn D hI hcoef hzero hentrance rate hrate hr0 hrD).aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  exact ae_of_all _ (fun label => by
    have hz : gibbsReference hn label {x | x i.1 i.2=x j.1 j.2}=0 := by
      simpa only [ae_iff,not_ne_iff] using gibbsReference_ae_scalar_ne hn label i j hij hi
    unfold densityOn
    apply withDensity_absolutelyContinuous
    rw [Measure.restrict_apply hs]
    exact measure_mono_null inter_subset_left hz)

/-- Literal supplied-array fixed-time contact avoidance. -/
theorem gibbsArray_fixedTime_scalar_ne
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (hn : 0 < n) (D : DiffusionFamily)
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (X : Time → Ω → HalfArray n) (hXm : ∀ t, Measurable (X t))
    (M : Time → Measure (Row n))
    (hLaw : ∀ t, P.map (X t) = gibbsLaw hn D.a D.b D.eigenfunction rate (M t))
    (i j : Particle n) (hij : i ≠ j)
    (hi : i.1.val < (topLevel hn).val) (t : Time) :
    ∀ᵐ ω ∂P, X t ω i.1 i.2 ≠ X t ω j.1 j.2 := by
  have hs : MeasurableSet {x : HalfArray n | x i.1 i.2=x j.1 j.2} :=
    measurableSet_eq_fun ((measurable_pi_apply i.2).comp (measurable_pi_apply i.1))
      ((measurable_pi_apply j.2).comp (measurable_pi_apply j.1))
  have hz := gibbsLaw_scalar_contact_null hn D hI hcoef hzero hentrance rate hrate hr0 hrD
    (M t) i j hij hi
  rw [← hLaw t,Measure.map_apply (hXm t) hs] at hz
  simpa only [ae_iff,not_ne_iff,Set.preimage_ofPred_eq] using hz

end MatrixBMDrift
