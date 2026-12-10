module

public import MatrixBMDrift.ConditionedLimit
public import MatrixBMDrift.ConditionedPermutation
import MatrixBMDrift.ConditionedSpectral
import InterlacingDiffusions.Kernel.KilledKarlinMcGregorDensity
import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace MatrixBMDrift

private theorem pi_with_densityOn {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ] (I : Set ℝ)
    (ν : Fin n → Measure ℝ) (f : Fin n → ℝ → ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h : ∀ i, HasDensityOn (ν i) μ I (f i)) :
    Measure.pi ν =
      (Measure.pi (fun _ : Fin n => μ.restrict I)).withDensity
        (fun y => ENNReal.ofReal (∏ i, f i (y i))) := by
  let μI := μ.restrict I
  let g : Fin n → ℝ → ℝ≥0∞ := fun i y => ENNReal.ofReal (f i y)
  have hg (i : Fin n) : AEMeasurable (g i) μI := (h i).1.ennreal_ofReal
  let d (i : Fin n) := (hg i).mk (g i)
  have hm (i : Fin n) : μI.withDensity (d i) = ν i :=
    (withDensity_congr_ae (hg i).ae_eq_mk.symm).trans (h i).2.2.symm
  let (i : Fin n) : IsProbabilityMeasure (μI.withDensity (d i)) := hm i ▸ inferInstance
  calc
    Measure.pi ν = Measure.pi (fun i => μI.withDensity (d i)) := by
      congr 1
      exact funext fun i => (hm i).symm
    _ = (Measure.pi (fun _ : Fin n => μI)).withDensity (fun y => ∏ i, d i (y i)) :=
      InterlacingDiffusions.pi_withDensity_scalar μI d (fun i => (hg i).measurable_mk)
    _ = _ := by
      apply withDensity_congr_ae
      have hprod : ∀ᵐ y ∂(Measure.pi (fun _ : Fin n => μI)), ∀ i, 0 ≤ f i (y i) :=
        eventually_all.2 fun i =>
          (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => μI) (i := i)).eventually (h i).2.1
      filter_upwards [Measure.ae_eq_pi (fun i => (hg i).ae_eq_mk), hprod] with y hy hpos
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hpos i)]
      exact congrArg (fun x : Fin n → ℝ≥0∞ => ∏ i, x i) hy.symm

private theorem restrict_pi_chamber {n : ℕ} {I : Set ℝ} (hI : IsOpen I) :
    (Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict I)).restrict (orderedIn I n) =
      (volume : Measure (Row n)).restrict (orderedIn I n) := by
  rw [← Measure.restrict_pi_pi, ← volume_pi,
    Measure.restrict_restrict (isOpen_orderedIn hI).measurableSet]
  congr 1
  apply inter_eq_left.mpr
  exact fun x hx => Set.mem_univ_pi.mpr hx.1

private theorem apply_toReal_eq_integral_of_density
    {X : Type*} [MeasurableSpace X] {ν μ : Measure X} {f : X → ℝ}
    (hm : AEMeasurable f μ) (hn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hν : ν = μ.withDensity (fun x => ENNReal.ofReal (f x))) {A : Set X}
    (hA : MeasurableSet A) :
    (ν A).toReal = ∫ x in A, f x ∂μ := by
  rw [hν, withDensity_apply _ hA]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hn)
    (hm.mono_measure Measure.restrict_le_self).aestronglyMeasurable).symm

private theorem integrableOn_tilted_product_eq_mass {n : ℕ}
    {D : DiffusionFamily} {rate x : Row n} (hr : ∀ i, D.IsAdmissibleAt (rate i))
    (hx : ∀ i, x i ∈ D.interval) {t : Time} (ht : 0 < t) :
    let f := fun y : Row n => ∏ i, tiltedScalarDensity D (rate i) t (x i) (y i)
    let C := orderedIn D.interval n
    IntegrableOn f C ∧ (∫ y in C, f y) =
      (((independentLaw (fun i => D.paths (rate i)) x).map (observe t)) C).toReal := by
  let μ := Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict D.interval)
  let ν (i : Fin n) := (D.paths (rate i) (x i)).map (fun w => w.val t)
  let q (i : Fin n) := tiltedScalarDensity D (rate i) t (x i)
  let f := fun y : Row n => ∏ i, q i (y i)
  let (i : Fin n) : IsProbabilityMeasure (ν i) := by
    let _ := (hr i).isProbabilityMeasure (hx i)
    exact (Measure.isProbabilityMeasure_map_iff
      (((hr i).2.2.2 _ (hx i)).2.1.2.1 t).aemeasurable).mpr inferInstance
  have hν i : HasDensityOn (ν i) volume D.interval (q i) :=
    (hr i).hasDensityOn_marginal (hx i) ht
  have hf : Integrable f μ :=
    Integrable.fintype_prod (fun i => (hν i).integrable_of_probability)
  have hp : ∀ᵐ y ∂μ, 0 ≤ f y := by
    have hprod : ∀ᵐ y ∂μ, ∀ i, 0 ≤ q i (y i) :=
      eventually_all.2 fun i => (Measure.tendsto_eval_ae_ae
        (μ := fun _ : Fin n => (volume : Measure ℝ).restrict D.interval)
        (i := i)).eventually (hν i).2.1
    exact hprod.mono fun _ hy => Finset.prod_nonneg fun i _ => hy i
  have hmap : (independentLaw (fun i => D.paths (rate i)) x).map (observe t) =
      μ.withDensity (fun y => ENNReal.ofReal (f y)) :=
    (map_observe_independentLaw hr hx t).trans (pi_with_densityOn volume _ ν q hν)
  have hC := (isOpen_orderedIn (n := n) D.isOpen_interval).measurableSet
  have hμC : μ.restrict (orderedIn D.interval n) =
      (volume : Measure (Row n)).restrict (orderedIn D.interval n) :=
    restrict_pi_chamber D.isOpen_interval
  change IntegrableOn f (orderedIn D.interval n) ∧ _
  constructor
  · rw [IntegrableOn, ← hμC]
    exact hf.restrict
  · rw [← hμC]
    exact (apply_toReal_eq_integral_of_density hf.aemeasurable hp hmap hC).symm

/-- Integrating the killed determinant yields the signed sum of ordered
terminal masses from all permuted starts, as in the proof of Proposition 3.1. -/
theorem chamberSurvival_toReal_eq_permutation_sum {n : ℕ}
    {D : DiffusionFamily} {rate x : Row n} (hr : ∀ i, D.IsAdmissibleAt (rate i))
    (hx : x ∈ orderedIn D.interval n) {t : Time} (ht : 0 < t)
    (hkilled : HasDensityOn
      (((independentLaw (fun i => D.paths (rate i)) x).restrict
        (chamberSurvival D.interval t)).map (observe t)) volume (orderedIn D.interval n)
      (tiltedKilledDensity D rate t x)) :
    ((independentLaw (fun i => D.paths (rate i)) x) (chamberSurvival D.interval t)).toReal =
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
        startPermutationWeight D rate x σ *
        (((independentLaw (fun i => D.paths (rate i)) (x ∘ σ)).map (observe t))
          (orderedIn D.interval n)).toReal := by
  have hmass := apply_toReal_eq_integral_of_density hkilled.1 hkilled.2.1 hkilled.2.2
    (A := univ) MeasurableSet.univ
  rw [Measure.map_apply (measurable_observe t) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Measure.restrict_univ] at hmass
  rw [hmass]
  simp_rw [tiltedKilledDensity_eq_sum D rate t x _
    (fun i j => ((hr i).2.2.1 _ (hx.1 j)).ne')]
  have hp (σ : Equiv.Perm (Fin n)) :=
    integrableOn_tilted_product_eq_mass (x := x ∘ σ) hr (fun i => hx.1 (σ i)) ht
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro σ _
    rw [integral_const_mul]
    exact congrArg (fun a => (Equiv.Perm.sign σ : ℝ) *
      startPermutationWeight D rate x σ * a) (hp σ).2
  · intro σ _
    exact (hp σ).1.const_mul _

/-- The real-valued identity in Proposition 3.1 after the finite-horizon
Karlin–McGregor and coordinatewise Doob change-of-measure input. -/
theorem noCollision_toReal_eq_eigenfunction_determinant_of_tiltedKilled {n : ℕ}
    {D : DiffusionFamily} {rate x : Row n} (hD : D.IsAdmissible)
    (hAO : D.AsymptoticallyOrdered) (hstrict : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hx : x ∈ orderedIn D.interval n)
    (hkilled : ∀ t : Time, 0 < t → HasDensityOn
      (((independentLaw (fun i => D.paths (rate i)) x).restrict
        (chamberSurvival D.interval t)).map (observe t)) volume (orderedIn D.interval n)
      (tiltedKilledDensity D rate t x)) :
    ((independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)).toReal =
      determinantH D.eigenfunction rate x / ∏ i, D.eigenfunction (rate i) (x i) := by
  let P := independentLaw (fun i => D.paths (rate i)) x
  let _ : IsProbabilityMeasure P := independentLaw_isProbabilityMeasure hD hr hx.1
  have hlimit := tendsto_independentLaw_chamberSurvival hD hr hx.1
  have hfinite : P (noCollision D.interval) ≠ ∞ := measure_ne_top _ _
  have hsurvive := (ENNReal.continuousAt_toReal hfinite).tendsto.comp hlimit
  have hperm (σ : Equiv.Perm (Fin n)) :=
    (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp
      (tendsto_independentLaw_ordered_permuted hD hAO hstrict hr hx σ)
  have hsum := tendsto_finsetSum (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    (fun σ _ => (tendsto_const_nhds (x := (Equiv.Perm.sign σ : ℝ) *
      startPermutationWeight D rate x σ)).mul (hperm σ))
  have hevent : (fun t : Time => (P (chamberSurvival D.interval t)).toReal) =ᶠ[atTop]
      (fun t => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
        startPermutationWeight D rate x σ *
        (((independentLaw (fun i => D.paths (rate i)) (x ∘ σ)).map (observe t))
          (orderedIn D.interval n)).toReal) := by
    filter_upwards [eventually_gt_atTop (0 : Time)] with t ht
    exact chamberSurvival_toReal_eq_permutation_sum (fun i => hD.2 _ (hr i)) hx ht (hkilled t ht)
  have heq := tendsto_nhds_unique hsurvive (hsum.congr' hevent.symm)
  simpa only [ENNReal.toReal_one, mul_one, sum_startPermutationWeight] using heq

/-- Proposition 3.1 as an identity for the actual event measure. -/
theorem noCollision_eq_eigenfunction_determinant_of_tiltedKilled {n : ℕ}
    {D : DiffusionFamily} {rate x : Row n} (hD : D.IsAdmissible)
    (hAO : D.AsymptoticallyOrdered) (hstrict : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hx : x ∈ orderedIn D.interval n)
    (hkilled : ∀ t : Time, 0 < t → HasDensityOn
      (((independentLaw (fun i => D.paths (rate i)) x).restrict
        (chamberSurvival D.interval t)).map (observe t)) volume (orderedIn D.interval n)
      (tiltedKilledDensity D rate t x)) :
    (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval) =
      ENNReal.ofReal
        (determinantH D.eigenfunction rate x / ∏ i, D.eigenfunction (rate i) (x i)) := by
  let _ := independentLaw_isProbabilityMeasure hD hr hx.1
  rw [← noCollision_toReal_eq_eigenfunction_determinant_of_tiltedKilled
    hD hAO hstrict hr hx hkilled, ENNReal.ofReal_toReal (measure_ne_top _ _)]

end MatrixBMDrift
