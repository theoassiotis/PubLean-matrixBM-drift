module

public import MatrixBMDrift.AppendixBDeterminantalGenerating
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Actual fixed-time product-observable expectations as continuous determinants.
The multitime consumer exposes only recursive scalar integrability; its one-time
specialization derives that integrability from the checked scalar spectral law. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace MatrixBMDrift.AppendixB

/-- Measurability of the finite labelled row-product observable. -/
theorem measurable_rowObservableProduct {n : ℕ} (g : ℕ → ℝ → ℝ)
    (hg : ∀ a, Measurable (g a)) (m : ℕ) : Measurable (rowObservableProduct (n := n) g m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    exact (ih.comp measurable_fst).mul (Finset.measurable_prod _ fun j _ =>
      (hg m).comp ((measurable_pi_apply j).comp measurable_snd))

/-- A bounded scalar test gives a bounded observable for every finite size and schedule. -/
theorem norm_rowObservableProduct_le {n : ℕ} (g : ℕ → ℝ → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hg : ∀ a v, ‖g a v‖ ≤ C) (m : ℕ) (z : SliceState n m) :
    ‖rowObservableProduct g m z‖ ≤ C ^ (n*m) := by
  induction m with
  | zero => simp [rowObservableProduct]
  | succ m ih =>
    change ‖rowObservableProduct g m z.1 * ∏ j : Fin n, g m (z.2 j)‖ ≤ _
    rw [norm_mul, norm_prod]
    have hprod : (∏ j : Fin n, ‖g m (z.2 j)‖) ≤ C^n := by
      simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun j _ => norm_nonneg (g m (z.2 j))) (fun j _ => hg m (z.2 j))
    have h := mul_le_mul (ih z.1) hprod (Finset.prod_nonneg fun j _ => norm_nonneg _)
      (pow_nonneg hC _)
    simpa only [Nat.mul_succ, pow_add] using h

/-- The finite-history expectation is exactly the product observable on the actual path law. -/
theorem integral_rowObservableProduct_map {n : ℕ} (P : Measure (EnsemblePath n))
    (dt : ℕ → Time) (g : ℕ → ℝ → ℝ) (hg : ∀ a, Measurable (g a)) (m : ℕ) :
    (∫ z, rowObservableProduct g m z ∂P.map (timeSliceObservation dt m)) =
      ∫ w, ∏ a : Fin m, ∏ j : Fin n,
        g a.val (observe (observationTime dt (a.val+1)) w j) ∂P := by
  rw [integral_map (measurable_timeSliceObservation dt m).aemeasurable
    (measurable_rowObservableProduct g hg m).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with w
  rw [rowObservableProduct_eq_prod]
  simp only [rowAt_timeSliceObservation]

/-- Real-density change of measure, including the literal signed density version. -/
theorem integral_eq_density_mul {E : Type*} [MeasurableSpace E]
    {ν μ : Measure E} {f : E → ℝ} (hf : HasDensityOn ν μ Set.univ f) (G : E → ℝ) :
    (∫ z, G z ∂ν) = ∫ z, f z * G z ∂μ := by
  rw [hf.2.2]
  unfold densityOn
  rw [Measure.restrict_univ, integral_withDensity_eq_integral_toReal_smul₀
    (by simpa only [Measure.restrict_univ] using hf.1.ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ z ∂μ, 0 ≤ f z by simpa only [Measure.restrict_univ] using hf.2.1] with z hz
  simp only [ENNReal.toReal_ofReal hz, smul_eq_mul]

/-- The actual finite-time density gives the exact backward-convolution determinant
for bounded row-product observables. No correlation identity is assumed. -/
theorem timeSliceLaw_integral_rowObservableProduct {n : ℕ}
    (P : Measure (EnsemblePath n)) (Q : MarkovSemigroup (Row n))
    (hP : HasMarkovLaw P observe Q) (D : DiffusionFamily) (rate x : Row n)
    (dt : ℕ → Time) (hdt : ∀ a, 0 < dt a) (hx : x ∈ orderedIn D.interval n)
    (hinit : ∀ᵐ w ∂P, observe 0 w = x)
    (hH : ∀ y ∈ orderedIn D.interval n, determinantH D.eigenfunction rate y ≠ 0)
    (hq : ∀ a, Measurable (Function.uncurry
      (generalConditionedDensity D.eigenfunction D.p rate (dt a))))
    (hDensity : ∀ y ∈ orderedIn D.interval n, ∀ t : Time, 0 < t →
      HasDensityOn (Q.kernel t y) volume (orderedIn D.interval n)
        (generalConditionedDensity D.eigenfunction D.p rate t y))
    (g : ℕ → ℝ → ℝ) (hg : ∀ a, Measurable (g a)) (C : ℝ) (hC : 0 ≤ C)
    (hgb : ∀ a v, ‖g a v‖ ≤ C) (m : ℕ)
    (hscalar : BackwardScalarIntegrable D.interval D.p dt g m
      (fun i => D.eigenfunction (rate i))) :
    (∫ z, rowObservableProduct g m z ∂P.map (timeSliceObservation dt m)) =
      (Real.exp (-(∑ i : Fin n, rate i) * (observationTime dt m : ℝ)) /
        determinantH D.eigenfunction rate x) *
      terminalDeterminant (backwardColumns D.interval D.p dt g m
        (fun i => D.eigenfunction (rate i))) x := by
  let := hP.1
  let μ := timeSliceReference (orderedIn D.interval n) m
  let A : ℝ := Real.exp (-(∑ i : Fin n, rate i) * (observationTime dt m : ℝ)) /
    determinantH D.eigenfunction rate x
  let f : SliceState n m → ℝ := fun z => A * scalarDeterminantProduct D.p x dt m z *
    terminalDeterminant (fun i => D.eigenfunction (rate i)) (lastRow x m z)
  have hA : A ≠ 0 := div_ne_zero (Real.exp_ne_zero _) (hH x hx)
  have hfd : HasDensityOn (P.map (timeSliceObservation dt m)) μ Set.univ f := by
    apply (timeSliceLaw_hasDensity_labelled_determinants P Q hP D rate x dt hdt hx hinit
      hH hq hDensity m).congr_ae
    filter_upwards [] with z
    dsimp [f, A, terminalDeterminant, determinantH]
    ring
  have hfi : Integrable f μ := by
    simpa only [Measure.restrict_univ] using hfd.integrable_of_probability
  have hprod : Integrable (fun z => f z * rowObservableProduct g m z) μ :=
    hfi.mul_bdd (measurable_rowObservableProduct g hg m).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => norm_rowObservableProduct_le g hC hgb m z)
  have heq (z : SliceState n m) : determinantChainIntegrand D.p x dt g
      (fun i => D.eigenfunction (rate i)) m z = A⁻¹ * (f z * rowObservableProduct g m z) := by
    dsimp [determinantChainIntegrand, f]
    field_simp
  have hchain : Integrable (determinantChainIntegrand D.p x dt g
      (fun i => D.eigenfunction (rate i)) m) μ := by
    exact (hprod.const_mul A⁻¹).congr (Filter.Eventually.of_forall fun z => (heq z).symm)
  have hchainvalue := integral_determinantChainIntegrand D.interval D.isOpen_interval.measurableSet
    D.p x hx dt g m (fun i => D.eigenfunction (rate i)) hchain hscalar
  rw [integral_eq_density_mul hfd]
  change (∫ z, f z * rowObservableProduct g m z ∂μ) = A * _
  rw [← hchainvalue, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  dsimp [f, determinantChainIntegrand]
  ring

/-- At one strictly positive time all scalar integrability is automatic for bounded
measurable observables, by the actual admissible scalar spectral integral. -/
theorem backwardScalarIntegrable_one_of_admissible {n : ℕ}
    (D : DiffusionFamily) (rate : Row n) (hD : ∀ i, D.IsAdmissibleAt (rate i))
    (dt : ℕ → Time) (hdt : 0 < dt 0) (g : ℕ → ℝ → ℝ)
    (hg : Measurable (g 0)) (C : ℝ) (hgb : ∀ v, ‖g 0 v‖ ≤ C) :
    BackwardScalarIntegrable D.interval D.p dt g 1 (fun i => D.eigenfunction (rate i)) := by
  refine ⟨?_, trivial⟩
  intro u hu j
  have h := ((hD j).scalar_spectral_integral hu hdt).1.mul_bdd
    hg.aestronglyMeasurable (Filter.Eventually.of_forall hgb)
  convert h using 1
  funext v
  ring

end MatrixBMDrift.AppendixB
