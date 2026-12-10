module

public import MatrixBMDrift.AppendixBTimeSlices

/-!
# Actual finite-time density with labelled determinants

For a deterministic strict interior start, the natural-history Markov law
is identified with a density on the ordered product reference measure. The
joint measurability premise concerns the chosen literal transition-density
version; it is not a determinantal correlation premise.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Topology ProbabilityTheory ENNReal
open Filter MeasureTheory ProbabilityTheory

namespace MatrixBMDrift.AppendixB

/-- The ordered product reference measure on the labelled observation rows. -/
def timeSliceReference {n : ℕ} (C : Set (Row n)) : (m : ℕ) → Measure (SliceState n m)
  | 0 => Measure.dirac PUnit.unit
  | m + 1 => (timeSliceReference C m).prod (volume.restrict C)

instance sFinite_timeSliceReference {n : ℕ} (C : Set (Row n)) :
    (m : ℕ) → SFinite (timeSliceReference C m)
  | 0 => inferInstanceAs (SFinite (Measure.dirac (PUnit.unit : SliceState n 0)))
  | m + 1 => by
    let _ := sFinite_timeSliceReference C m
    exact inferInstanceAs (SFinite ((timeSliceReference C m).prod (volume.restrict C)))

/-- The labelled chamber condition is measurable in every finite product. -/
theorem measurableSet_rowsIn {n : ℕ} {C : Set (Row n)} (hC : MeasurableSet C)
    (x : Row n) (m : ℕ) : MeasurableSet {z : SliceState n m | RowsIn C x m z} := by
  induction m with
  | zero => simp only [RowsIn]; by_cases hx : x ∈ C <;> simp [hx]
  | succ m ih => exact (ih.preimage measurable_fst).inter (hC.preimage measurable_snd)

/-- The ordered reference measure carries only rows in the selected strict chamber. -/
theorem timeSliceReference_ae_rowsIn {n : ℕ} {C : Set (Row n)} (hC : MeasurableSet C)
    (x : Row n) (hx : x ∈ C) (m : ℕ) :
    ∀ᵐ z ∂timeSliceReference C m, RowsIn C x m z := by
  induction m with
  | zero => exact Filter.Eventually.of_forall fun _ => hx
  | succ m ih =>
    have hp : MeasurableSet {z : SliceState n m × Row n | RowsIn C x m z.1 ∧ z.2 ∈ C} :=
      ((measurableSet_rowsIn hC x m).preimage measurable_fst).inter (hC.preimage measurable_snd)
    apply (Measure.ae_prod_iff_ae_ae hp).mpr
    filter_upwards [ih] with z hz
    exact (ae_restrict_mem hC).mono fun y hy => ⟨hz, hy⟩

/-- Joint measurability of the finite product of the literal source transition densities. -/
theorem measurable_conditionedTransitionProduct {n : ℕ}
    (ψ : ℝ → ℝ → ℝ) (p : Time → ℝ → ℝ → ℝ) (rate x : Row n) (dt : ℕ → Time)
    (hq : ∀ m, Measurable (Function.uncurry (generalConditionedDensity ψ p rate (dt m)))) :
    ∀ m, Measurable (conditionedTransitionProduct ψ p rate x dt m) := by
  intro m
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    exact (ih.comp measurable_fst).mul ((hq m).comp
      (((measurable_lastRow x m).comp measurable_fst).prodMk measurable_snd))

/-- The exact finite-time density under the checked natural-history Markov law.
No independence of the successive rows is assumed. -/
theorem timeSliceLaw_hasDensity {n : ℕ} (P : Measure (EnsemblePath n))
    (Q : MarkovSemigroup (Row n)) (hP : HasMarkovLaw P observe Q)
    (ψ : ℝ → ℝ → ℝ) (p : Time → ℝ → ℝ → ℝ) (rate x : Row n)
    (dt : ℕ → Time) (C : Set (Row n)) (hC : MeasurableSet C) (hx : x ∈ C)
    (hinit : ∀ᵐ w ∂P, observe 0 w = x)
    (hq : ∀ m, Measurable (Function.uncurry (generalConditionedDensity ψ p rate (dt m))))
    (hDensity : ∀ m, ∀ y ∈ C,
      HasDensityOn (Q.kernel (dt m) y) volume C
        (generalConditionedDensity ψ p rate (dt m) y)) :
    ∀ m, HasDensityOn (P.map (timeSliceObservation dt m)) (timeSliceReference C m) Set.univ
      (conditionedTransitionProduct ψ p rate x dt m) := by
  let _ := hP.1
  intro m
  induction m with
  | zero =>
    refine ⟨measurable_const.aemeasurable, Filter.Eventually.of_forall (fun _ => zero_le_one), ?_⟩
    rw [timeSliceLaw_zero P dt]
    simp only [densityOn, Measure.restrict_univ, conditionedTransitionProduct,
      ENNReal.ofReal_one, timeSliceReference]
    change Measure.dirac (PUnit.unit : SliceState n 0) =
      (Measure.dirac (PUnit.unit : SliceState n 0)).withDensity (1 : SliceState n 0 → ℝ≥0∞)
    rw [withDensity_one]
  | succ m ih =>
    let μ := timeSliceReference C m
    let ν : Measure (Row n) := volume.restrict C
    let d := conditionedTransitionProduct ψ p rate x dt m
    let q : SliceState n m → Row n → ℝ := fun z y =>
      generalConditionedDensity ψ p rate (dt m) (lastRow x m z) y
    have hdm : Measurable d := measurable_conditionedTransitionProduct ψ p rate x dt hq m
    have hqm : Measurable (Function.uncurry q) :=
      (hq m).comp (((measurable_lastRow x m).comp measurable_fst).prodMk measurable_snd)
    have hrows : ∀ᵐ z ∂μ, lastRow x m z ∈ C :=
      (timeSliceReference_ae_rowsIn hC x hx m).mono (fun z hz => lastRow_mem_of_rowsIn hz)
    have hq0 : ∀ᵐ z ∂μ.prod ν, 0 ≤ q z.1 z.2 := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hqm)).mpr
      filter_upwards [hrows] with z hz
      exact (hDensity m _ hz).2.1
    have hd0 : ∀ᵐ z ∂μ, 0 ≤ d z := by
      simpa only [Measure.restrict_univ] using ih.2.1
    have hprod0 : ∀ᵐ z ∂μ.prod ν, 0 ≤ d z.1 * q z.1 z.2 := by
      have hleft : ∀ᵐ z ∂μ.prod ν, 0 ≤ d z.1 := by
        apply (Measure.ae_prod_iff_ae_ae ((measurableSet_le measurable_const hdm).preimage measurable_fst)).mpr
        exact hd0.mono fun z hz => Filter.Eventually.of_forall fun _ => hz
      exact (hleft.and hq0).mono fun _ h => mul_nonneg h.1 h.2
    refine ⟨(hdm.comp measurable_fst |>.mul hqm).aemeasurable, ?_, ?_⟩
    · change ∀ᵐ z : SliceState n m × Row n ∂(μ.prod ν).restrict Set.univ,
        0 ≤ d z.1 * q z.1 z.2
      simpa only [Measure.restrict_univ] using hprod0
    · let K : Kernel (SliceState n m) (Row n) :=
        (Kernel.const (SliceState n m) ν).withDensity (fun z y => ENNReal.ofReal (q z y))
      let _ : IsSFiniteKernel K := Kernel.IsSFiniteKernel.withDensity _ (fun _ _ => ENNReal.ofReal_ne_top)
      let J := (Q.kernel (dt m)).comap (lastRow x m) (measurable_lastRow x m)
      let _ := Q.isMarkov (dt m)
      let _ : IsMarkovKernel J := by dsimp [J]; infer_instance
      have hprior : P.map (timeSliceObservation dt m) = μ.withDensity (fun z => ENNReal.ofReal (d z)) := by
        simpa only [densityOn, Measure.restrict_univ, μ, d] using ih.2.2
      have hkernel : J =ᵐ[P.map (timeSliceObservation dt m)] K := by
        rw [hprior]
        have hrows' := hrows.filter_mono (withDensity_absolutelyContinuous μ (fun z => ENNReal.ofReal (d z))).ae_le
        filter_upwards [hrows'] with z hz
        rw [show K z = ν.withDensity (fun y => ENNReal.ofReal (q z y)) by
          exact Kernel.withDensity_apply _ hqm.ennreal_ofReal z]
        exact (hDensity m _ hz).2.2
      rw [timeSliceLaw_succ P Q hP x hinit dt m, Measure.compProd_congr hkernel, hprior]
      rw [Measure.withDensity_compProd_withDensity hdm.ennreal_ofReal hqm.ennreal_ofReal]
      rw [Measure.compProd_const]
      unfold densityOn
      rw [Measure.restrict_univ]
      apply withDensity_congr_ae
      filter_upwards [hq0] with z hz
      change ENNReal.ofReal (d z.1) * ENNReal.ofReal (q z.1 z.2) =
        ENNReal.ofReal (d z.1 * q z.1 z.2)
      rw [ENNReal.ofReal_mul' hz]

/-- Actual ordered FDD density in the Appendix-B labelled determinant-product form,
for a deterministic strict interior initial configuration. -/
theorem timeSliceLaw_hasDensity_labelled_determinants {n : ℕ}
    (P : Measure (EnsemblePath n)) (Q : MarkovSemigroup (Row n))
    (hP : HasMarkovLaw P observe Q) (D : DiffusionFamily) (rate x : Row n)
    (dt : ℕ → Time) (hdt : ∀ m, 0 < dt m)
    (hx : x ∈ orderedIn D.interval n)
    (hinit : ∀ᵐ w ∂P, observe 0 w = x)
    (hH : ∀ y ∈ orderedIn D.interval n, determinantH D.eigenfunction rate y ≠ 0)
    (hq : ∀ m, Measurable (Function.uncurry
      (generalConditionedDensity D.eigenfunction D.p rate (dt m))))
    (hDensity : ∀ y ∈ orderedIn D.interval n, ∀ t : Time, 0 < t →
      HasDensityOn (Q.kernel t y) volume (orderedIn D.interval n)
        (generalConditionedDensity D.eigenfunction D.p rate t y)) (m : ℕ) :
    HasDensityOn (P.map (timeSliceObservation dt m))
      (timeSliceReference (orderedIn D.interval n) m) Set.univ
      (fun z => Real.exp (-(∑ i : Fin n, rate i) * (observationTime dt m : ℝ)) *
        (determinantH D.eigenfunction rate (lastRow x m z) / determinantH D.eigenfunction rate x) *
        scalarDeterminantProduct D.p x dt m z) := by
  have hC : MeasurableSet (orderedIn D.interval n) := (isOpen_orderedIn D.isOpen_interval).measurableSet
  apply (timeSliceLaw_hasDensity P Q hP D.eigenfunction D.p rate x dt _ hC hx hinit hq
    (fun m y hy => hDensity y hy (dt m) (hdt m)) m).congr_ae
  rw [Measure.restrict_univ]
  filter_upwards [timeSliceReference_ae_rowsIn hC x hx m] with z hz
  exact conditionedTransitionProduct_eq_labelled_determinants D.eigenfunction D.p rate x dt _ hH hx m z hz

/-- The Appendix-B product formula for the actual eternally conditioned independent law,
started at one prescribed strict interior configuration. The Markov semigroup and density
hypotheses are exactly the outputs of the checked Section-3 construction. -/
theorem conditioned_timeSliceLaw_hasDensity_labelled_product {n : ℕ}
    (D : DiffusionFamily) (rate x : Row n) (hD : D.IsAdmissible)
    (hr : ∀ i, 0 ≤ rate i) (hx : x ∈ orderedIn D.interval n)
    (Q : MarkovSemigroup (Row n))
    (hMarkov : HasMarkovLaw
      (ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x)
        (noCollision D.interval)) observe Q)
    (hDensity : ∀ y ∈ orderedIn D.interval n, ∀ t : Time, 0 < t →
      HasDensityOn (Q.kernel t y) volume (orderedIn D.interval n)
        (generalConditionedDensity D.eigenfunction D.p rate t y))
    (hH : ∀ y ∈ orderedIn D.interval n, determinantH D.eigenfunction rate y ≠ 0)
    (dt : ℕ → Time) (hdt : ∀ a, 0 < dt a)
    (hq : ∀ a, Measurable (Function.uncurry
      (generalConditionedDensity D.eigenfunction D.p rate (dt a)))) (m : ℕ) :
    HasDensityOn
      ((ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x)
        (noCollision D.interval)).map (timeSliceObservation dt m))
      (timeSliceReference (orderedIn D.interval n) m) Set.univ
      (fun z => Real.exp (-(∑ i : Fin n, rate i) * (observationTime dt m : ℝ)) *
        (determinantH D.eigenfunction rate (lastRow x m z) /
          determinantH D.eigenfunction rate x) *
        ∏ a : Fin m, (Matrix.of fun i j =>
          D.p (dt a.val) (previousRow x m z a i) (rowAt m z a j)).det) := by
  have hinit : ∀ᵐ w ∂ProbabilityTheory.cond
      (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval), observe 0 w = x :=
    (independentLaw_ae_start hD hr hx.1).filter_mono cond_absolutelyContinuous.ae_le
  simpa only [scalarDeterminantProduct_eq_prod] using
    timeSliceLaw_hasDensity_labelled_determinants _ Q hMarkov D rate x dt hdt hx
      hinit hH hq hDensity m

/-- Every proved finite-time density is normalized by the actual probability law.
In particular the labelled determinant product needs no assumed partition-function identity. -/
theorem timeSliceDensity_lintegral_eq_one {n : ℕ}
    (P : Measure (EnsemblePath n)) [IsProbabilityMeasure P]
    (C : Set (Row n)) (dt : ℕ → Time) (m : ℕ) (f : SliceState n m → ℝ)
    (hf : HasDensityOn (P.map (timeSliceObservation dt m)) (timeSliceReference C m) Set.univ f) :
    (∫⁻ z, ENNReal.ofReal (f z) ∂timeSliceReference C m) = 1 := by
  have h := congrArg (fun ν : Measure (SliceState n m) => ν Set.univ) hf.2.2
  rw [Measure.map_apply (measurable_timeSliceObservation dt m) MeasurableSet.univ,
    Set.preimage_univ, measure_univ] at h
  unfold densityOn at h
  rw [Measure.restrict_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h
  exact h.symm

end MatrixBMDrift.AppendixB
