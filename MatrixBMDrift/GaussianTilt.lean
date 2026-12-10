module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Process.FiniteDimensionalLaws















@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators Topology

namespace MatrixBMDrift
noncomputable section

theorem gaussianPDFReal_common_drift (v : ℝ≥0) (hv : v ≠ 0) (c y : ℝ) :
    gaussianPDFReal (c * v) v y =
      Real.exp (c * y - c ^ 2 * v / 2) * gaussianPDFReal 0 v y := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have he : -(y - c * (v : ℝ)) ^ 2 / (2 * v) =
      (c * y - c ^ 2 * v / 2) + (-(y - 0) ^ 2 / (2 * v)) := by
    field_simp
    ring
  simp only [gaussianPDFReal_def, he, Real.exp_add]
  ring

/-- The normalized real Gaussian tilt is an exact change of measure. -/
theorem gaussianReal_common_drift_withDensity (v : ℝ≥0) (c : ℝ) :
    (gaussianReal 0 v).withDensity (fun y : ℝ =>
      ENNReal.ofReal (Real.exp (c * y - c ^ 2 * v / 2))) = gaussianReal (c * v) v := by
  by_cases hv : v = 0
  · simp [hv, dirac_withDensity]
  rw [gaussianReal_of_var_ne_zero 0 hv, gaussianReal_of_var_ne_zero (c * v) hv,
    ← withDensity_mul volume (measurable_gaussianPDF 0 v) (by fun_prop)]
  congr 1
  ext y
  simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal_common_drift v hv,
    ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact mul_comm _ _

/-- Product change of measure for a finite family of nonnegative integrable
real densities. This includes arbitrary, non-factorized cylinder observables. -/
theorem finite_pi_withDensity_ofReal {ι : Type*} [Fintype ι]
    {E : Type*} [MeasurableSpace E] (μ ν : ι → Measure E)
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (f : ι → E → ℝ) (hf : ∀ i, Integrable (f i) (μ i))
    (hpos : ∀ i x, 0 ≤ f i x)
    (hν : ∀ i, (μ i).withDensity (fun x => ENNReal.ofReal (f i x)) = ν i) :
    (Measure.pi μ).withDensity (fun x => ENNReal.ofReal (∏ i, f i (x i))) = Measure.pi ν := by
  classical
  symm
  apply Measure.pi_eq
  intro S hS
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS), Measure.restrict_pi_pi]
  have hprod : Integrable (fun x : ι → E => ∏ i, f i (x i))
      (Measure.pi (fun i => (μ i).restrict (S i))) :=
    Integrable.fintype_prod (fun i => (hf i).restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal hprod
    (Eventually.of_forall fun x => Finset.prod_nonneg fun i hi => hpos i (x i)),
    integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i hi => integral_nonneg (hpos i))]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← hν i, withDensity_apply _ (hS i)]
  exact ofReal_integral_eq_lintegral_ofReal (hf i).restrict
    (Eventually.of_forall (hpos i))

/-- Simultaneous real drift of finitely many independent Gaussian increments,
with possibly different time lengths and including zero increments. -/
theorem finite_gaussian_common_drift_withDensity {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) (c : ℝ) :
    (Measure.pi (fun i => gaussianReal 0 (v i))).withDensity
      (fun y => ENNReal.ofReal (∏ i, Real.exp (c * y i - c ^ 2 * v i / 2))) =
        Measure.pi (fun i => gaussianReal (c * v i) (v i)) := by
  apply finite_pi_withDensity_ofReal
    (fun i => gaussianReal 0 (v i)) (fun i => gaussianReal (c * v i) (v i))
    (fun i y => Real.exp (c * y - c ^ 2 * v i / 2))
  · intro i
    have h := integrable_exp_mul_gaussianReal (μ := 0) (v := v i) c
    simpa only [Real.exp_sub] using h.div_const (Real.exp (c ^ 2 * v i / 2))
  · intro i y
    exact (Real.exp_pos _).le
  · intro i
    exact gaussianReal_common_drift_withDensity (v i) c

/-- Finite-dimensional Cameron--Martin identity for every measurable complex
cylinder observable. The cylinder may depend jointly on all increments. -/
theorem integral_finite_gaussian_common_drift {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) (c : ℝ) (g : (ι → ℝ) → ℂ)
    (hg : AEStronglyMeasurable g (Measure.pi (fun i => gaussianReal (c * v i) (v i)))) :
    (∫ y : ι → ℝ, (∏ i, (Real.exp (c * y i - c ^ 2 * v i / 2) : ℂ)) * g y
      ∂Measure.pi (fun i => gaussianReal 0 (v i))) =
      ∫ y : ι → ℝ, g (fun i => c * v i + y i)
        ∂Measure.pi (fun i => gaussianReal 0 (v i)) := by
  have hmap : MeasurePreserving (fun y : ι → ℝ => fun i => c * v i + y i)
      (Measure.pi (fun i => gaussianReal 0 (v i)))
      (Measure.pi (fun i => gaussianReal (c * v i) (v i))) :=
    measurePreserving_pi _ _ (fun i =>
      ⟨by fun_prop, by simpa only [zero_add] using gaussianReal_map_const_add (μ := 0) (v := v i) (c * v i)⟩)
  calc
    _ = ∫ y : ι → ℝ, g y ∂Measure.pi (fun i => gaussianReal (c * v i) (v i)) := by
      rw [← finite_gaussian_common_drift_withDensity v c,
        integral_withDensity_eq_integral_toReal_smul (by fun_prop)
          (Eventually.of_forall fun y => by simp)]
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        dsimp only
        rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i hi => (Real.exp_pos _).le), Complex.real_smul]
        push_cast
        rfl
    _ = _ := by
      rw [← hmap.map_eq, integral_map hmap.measurable.aemeasurable
        (by simpa only [hmap.map_eq] using hg)]


theorem finite_gaussian_drift_product {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) (c : ℝ) (y : ι → ℝ) :
    (∏ i, Real.exp (c * y i - c ^ 2 * v i / 2)) =
      Real.exp (c * (∑ i, y i) - c ^ 2 * (∑ i, (v i : ℝ)) / 2) := by
  rw [← Real.exp_sum]
  congr 1
  simp only [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]

/-- Terminal-sum form of the finite Gaussian Cameron--Martin identity. -/
theorem integral_finite_gaussian_common_drift_exp {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) (c : ℝ) (g : (ι → ℝ) → ℂ)
    (hg : AEStronglyMeasurable g (Measure.pi (fun i => gaussianReal (c * v i) (v i)))) :
    (∫ y : ι → ℝ,
      (Real.exp (c * (∑ i, y i) - c ^ 2 * (∑ i, (v i : ℝ)) / 2) : ℂ) * g y
      ∂Measure.pi (fun i => gaussianReal 0 (v i))) =
      ∫ y : ι → ℝ, g (fun i => c * v i + y i)
        ∂Measure.pi (fun i => gaussianReal 0 (v i)) := by
  have he (y : ι → ℝ) :
      (∏ i, (Real.exp (c * y i - c ^ 2 * v i / 2) : ℂ)) =
      (Real.exp (c * (∑ i, y i) - c ^ 2 * (∑ i, (v i : ℝ)) / 2) : ℂ) := by
    rw [← Complex.ofReal_prod, finite_gaussian_drift_product]
  simpa only [he] using integral_finite_gaussian_common_drift v c g hg

/-- Integrability of a Gaussian-cylinder tilt is equivalent to integrability
under its shifted Gaussian law. -/
theorem integrable_finite_gaussian_common_drift {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) (c : ℝ) (g : (ι → ℝ) → ℂ) :
    Integrable g (Measure.pi (fun i => gaussianReal (c * v i) (v i))) ↔
      Integrable (fun y : ι → ℝ =>
        (Real.exp (c * (∑ i, y i) - c ^ 2 * (∑ i, (v i : ℝ)) / 2) : ℂ) * g y)
        (Measure.pi (fun i => gaussianReal 0 (v i))) := by
  rw [← finite_gaussian_common_drift_withDensity v c]
  have h := integrable_withDensity_iff_integrable_smul'
    (μ := Measure.pi (fun i => gaussianReal 0 (v i)))
    (f := fun y : ι → ℝ => ENNReal.ofReal (∏ i, Real.exp (c * y i - c ^ 2 * v i / 2)))
    (g := g) (by fun_prop) (Eventually.of_forall fun y => by simp)
  simpa only [finite_gaussian_drift_product, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    Complex.real_smul] using h

/-- Brownian cylinder values reconstructed from independent increments. -/
def finiteBrownianCylinder {m n : ℕ} (x : Fin n → ℝ)
    (y : Fin m × Fin n → ℝ) : Fin m → Fin n → ℝ :=
  fun k i => x i + ∑ j ∈ Finset.Iic k, y (j, i)

theorem finiteBrownianCylinder_common_drift {m n : ℕ}
    (x : Fin n → ℝ) (v : Fin m → ℝ≥0) (c : ℝ) (y : Fin m × Fin n → ℝ) :
    finiteBrownianCylinder x (fun a => c * v a.1 + y a) =
      fun k i => finiteBrownianCylinder x y k i + c * (∑ j ∈ Finset.Iic k, (v j : ℝ)) := by
  funext k i
  simp only [finiteBrownianCylinder, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Finite-cylinder Cameron--Martin tilt at all observation times. Its density
uses only the total terminal increment, whereas the shift at time `k` is the
partial elapsed variance through `k`. No independence of the observable's
coordinates is assumed. -/
theorem integral_finiteBrownianCylinder_common_drift {m n : ℕ}
    (x : Fin n → ℝ) (v : Fin m → ℝ≥0) (c : ℝ)
    (G : (Fin m → Fin n → ℝ) → ℂ) (hG : Measurable G) :
    (∫ y : Fin m × Fin n → ℝ,
      (Real.exp (c * (∑ a, y a) - c ^ 2 * (n : ℝ) * (∑ k, (v k : ℝ)) / 2) : ℂ) *
        G (finiteBrownianCylinder x y)
      ∂Measure.pi (fun a => gaussianReal 0 (v a.1))) =
      ∫ y : Fin m × Fin n → ℝ,
        G (fun k i => finiteBrownianCylinder x y k i + c * (∑ j ∈ Finset.Iic k, (v j : ℝ)))
        ∂Measure.pi (fun a => gaussianReal 0 (v a.1)) := by
  have he : (∑ a : Fin m × Fin n, (v a.1 : ℝ)) = (n : ℝ) * ∑ k, (v k : ℝ) := by
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
  have hg : AEStronglyMeasurable (fun y => G (finiteBrownianCylinder x y))
      (Measure.pi (fun a : Fin m × Fin n => gaussianReal (c * v a.1) (v a.1))) := by
    apply Measurable.aestronglyMeasurable
    apply hG.comp
    unfold finiteBrownianCylinder
    fun_prop
  have h := integral_finite_gaussian_common_drift_exp (fun a : Fin m × Fin n => v a.1) c
    (fun y => G (finiteBrownianCylinder x y)) hg
  simpa only [he, finiteBrownianCylinder_common_drift, mul_assoc] using h



/-- Simultaneous real drift of finitely many independent Gaussian increments,
with possibly different time lengths and including zero increments. -/
theorem finite_gaussian_coordinate_drift_withDensity {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) (c : ι → ℝ) :
    (Measure.pi (fun i => gaussianReal 0 (v i))).withDensity
      (fun y => ENNReal.ofReal (∏ i, Real.exp (c i * y i - c i ^ 2 * v i / 2))) =
        Measure.pi (fun i => gaussianReal (c i * v i) (v i)) := by
  apply finite_pi_withDensity_ofReal
    (fun i => gaussianReal 0 (v i)) (fun i => gaussianReal (c i * v i) (v i))
    (fun i y => Real.exp (c i * y - c i ^ 2 * v i / 2))
  · intro i
    have h := integrable_exp_mul_gaussianReal (μ := 0) (v := v i) (c i)
    simpa only [Real.exp_sub] using h.div_const (Real.exp (c i ^ 2 * v i / 2))
  · intro i y
    exact (Real.exp_pos _).le
  · intro i
    exact gaussianReal_common_drift_withDensity (v i) (c i)

/-- Finite-dimensional Cameron--Martin identity for every measurable complex
cylinder observable. The cylinder may depend jointly on all increments. -/
theorem integral_finite_gaussian_coordinate_drift {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) (c : ι → ℝ) (g : (ι → ℝ) → ℂ)
    (hg : AEStronglyMeasurable g (Measure.pi (fun i => gaussianReal (c i * v i) (v i)))) :
    (∫ y : ι → ℝ, (∏ i, (Real.exp (c i * y i - c i ^ 2 * v i / 2) : ℂ)) * g y
      ∂Measure.pi (fun i => gaussianReal 0 (v i))) =
      ∫ y : ι → ℝ, g (fun i => c i * v i + y i)
        ∂Measure.pi (fun i => gaussianReal 0 (v i)) := by
  have hmap : MeasurePreserving (fun y : ι → ℝ => fun i => c i * v i + y i)
      (Measure.pi (fun i => gaussianReal 0 (v i)))
      (Measure.pi (fun i => gaussianReal (c i * v i) (v i))) :=
    measurePreserving_pi _ _ (fun i =>
      ⟨by fun_prop, by simpa only [zero_add] using gaussianReal_map_const_add (μ := 0) (v := v i) (c i * v i)⟩)
  calc
    _ = ∫ y : ι → ℝ, g y ∂Measure.pi (fun i => gaussianReal (c i * v i) (v i)) := by
      rw [← finite_gaussian_coordinate_drift_withDensity v c,
        integral_withDensity_eq_integral_toReal_smul (by fun_prop)
          (Eventually.of_forall fun y => by simp)]
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        dsimp only
        rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i hi => (Real.exp_pos _).le), Complex.real_smul]
        push_cast
        rfl
    _ = _ := by
      rw [← hmap.map_eq, integral_map hmap.measurable.aemeasurable
        (by simpa only [hmap.map_eq] using hg)]


theorem finite_gaussian_coordinate_drift_product {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) (c : ι → ℝ) (y : ι → ℝ) :
    (∏ i, Real.exp (c i * y i - c i ^ 2 * v i / 2)) =
      Real.exp (∑ i, (c i * y i - c i ^ 2 * v i / 2)) := by
  rw [← Real.exp_sum]

/-- Terminal-sum form of the finite Gaussian Cameron--Martin identity. -/
theorem integral_finite_gaussian_coordinate_drift_exp {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) (c : ι → ℝ) (g : (ι → ℝ) → ℂ)
    (hg : AEStronglyMeasurable g (Measure.pi (fun i => gaussianReal (c i * v i) (v i)))) :
    (∫ y : ι → ℝ,
      (Real.exp (∑ i, (c i * y i - c i ^ 2 * v i / 2)) : ℂ) * g y
      ∂Measure.pi (fun i => gaussianReal 0 (v i))) =
      ∫ y : ι → ℝ, g (fun i => c i * v i + y i)
        ∂Measure.pi (fun i => gaussianReal 0 (v i)) := by
  have he (y : ι → ℝ) :
      (∏ i, (Real.exp (c i * y i - c i ^ 2 * v i / 2) : ℂ)) =
      (Real.exp (∑ i, (c i * y i - c i ^ 2 * v i / 2)) : ℂ) := by
    rw [← Complex.ofReal_prod, finite_gaussian_coordinate_drift_product]
  simpa only [he] using integral_finite_gaussian_coordinate_drift v c g hg

/-- Integrability of a Gaussian-cylinder tilt is equivalent to integrability
under its shifted Gaussian law. -/
theorem integrable_finite_gaussian_coordinate_drift {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) (c : ι → ℝ) (g : (ι → ℝ) → ℂ) :
    Integrable g (Measure.pi (fun i => gaussianReal (c i * v i) (v i))) ↔
      Integrable (fun y : ι → ℝ =>
        (Real.exp (∑ i, (c i * y i - c i ^ 2 * v i / 2)) : ℂ) * g y)
        (Measure.pi (fun i => gaussianReal 0 (v i))) := by
  rw [← finite_gaussian_coordinate_drift_withDensity v c]
  have h := integrable_withDensity_iff_integrable_smul'
    (μ := Measure.pi (fun i => gaussianReal 0 (v i)))
    (f := fun y : ι → ℝ => ENNReal.ofReal (∏ i, Real.exp (c i * y i - c i ^ 2 * v i / 2)))
    (g := g) (by fun_prop) (Eventually.of_forall fun y => by simp)
  simpa only [finite_gaussian_coordinate_drift_product, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    Complex.real_smul] using h


/-- Reconstructing coordinatewise constant drift from sequential increments. -/
theorem finiteBrownianCylinder_coordinate_drift {m n : ℕ}
    (x : Fin n → ℝ) (v : Fin m → ℝ≥0) (c : Fin n → ℝ)
    (y : Fin m × Fin n → ℝ) :
    finiteBrownianCylinder x (fun a => c a.2 * v a.1 + y a) =
      fun k i => finiteBrownianCylinder x y k i +
        c i * (∑ j ∈ Finset.Iic k, (v j : ℝ)) := by
  funext k i
  simp only [finiteBrownianCylinder, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The path-cylinder likelihood for arbitrary constant coordinate drifts.
The exponential depends only on the terminal increments and total elapsed
time; the observable may jointly depend on every intermediate observation. -/
theorem integral_finiteBrownianCylinder_coordinate_drift {m n : ℕ}
    (x : Fin n → ℝ) (v : Fin m → ℝ≥0) (c : Fin n → ℝ)
    (G : (Fin m → Fin n → ℝ) → ℂ) (hG : Measurable G) :
    (∫ y : Fin m × Fin n → ℝ,
      (Real.exp ((∑ i, c i * ∑ k, y (k, i)) -
        (∑ i, c i ^ 2) * (∑ k, (v k : ℝ)) / 2) : ℂ) *
        G (finiteBrownianCylinder x y)
      ∂Measure.pi (fun a => gaussianReal 0 (v a.1))) =
      ∫ y : Fin m × Fin n → ℝ,
        G (fun k i => finiteBrownianCylinder x y k i +
          c i * (∑ j ∈ Finset.Iic k, (v j : ℝ)))
        ∂Measure.pi (fun a => gaussianReal 0 (v a.1)) := by
  have he (y : Fin m × Fin n → ℝ) :
      (∑ a : Fin m × Fin n,
        (c a.2 * y a - c a.2 ^ 2 * v a.1 / 2)) =
      (∑ i, c i * ∑ k, y (k, i)) -
        (∑ i, c i ^ 2) * (∑ k, (v k : ℝ)) / 2 := by
    simp only [Finset.sum_sub_distrib, Fintype.sum_prod_type]
    simp_rw [← Finset.sum_div]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun k i => c i ^ 2 * (v k : ℝ))]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have hg : AEStronglyMeasurable (fun y => G (finiteBrownianCylinder x y))
      (Measure.pi (fun a : Fin m × Fin n =>
        gaussianReal (c a.2 * v a.1) (v a.1))) := by
    apply Measurable.aestronglyMeasurable
    apply hG.comp
    unfold finiteBrownianCylinder
    fun_prop
  have h := integral_finite_gaussian_coordinate_drift_exp
    (fun a : Fin m × Fin n => v a.1) (fun a => c a.2)
    (fun y => G (finiteBrownianCylinder x y)) hg
  simpa only [he, finiteBrownianCylinder_coordinate_drift] using h


/-- Independent real Brownian paths give independent Gaussian increments
jointly across every coordinate and every interval of an ordered grid. -/
theorem hasLaw_independentBrownian_increments
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} (B : ι → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hBm : ∀ i t, Measurable (B i t))
    (hBi : iIndepFun (fun i ω t => B i t ω) P)
    {m : ℕ} (t : Fin (m + 1) → ℝ≥0) (ht : Monotone t) :
    HasLaw (fun ω (a : Fin m × ι) =>
      B a.2 (t a.1.succ) ω - B a.2 (t a.1.castSucc) ω)
      (Measure.pi (fun a : Fin m × ι =>
        gaussianReal 0 (t a.1.succ - t a.1.castSucc))) P := by
  have h1 : iIndepFun (fun i ω (k : Fin m) =>
      B i (t k.succ) ω - B i (t k.castSucc) ω) P := by
    exact hBi.comp (fun _ path (k : Fin m) =>
      path (t k.succ) - path (t k.castSucc)) (by intro i; fun_prop)
  have h2 : iIndepFun (fun (a : ι × Fin m) ω =>
      B a.1 (t a.2.succ) ω - B a.1 (t a.2.castSucc) ω) P :=
    iIndepFun_uncurry' (fun i k => (hBm i _).sub (hBm i _)) h1
      (fun i => (hB i).hasIndepIncrements m t ht)
  have h3 := h2.precomp (g := fun a : Fin m × ι => (a.2, a.1))
    (by intro a b hab; exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab))
  apply h3.hasLaw_pi
  intro a
  have he : nndist ((t a.1.succ : ℝ≥0) : ℝ) (t a.1.castSucc : ℝ) =
      t a.1.succ - t a.1.castSucc := by
    apply NNReal.eq
    simp only [coe_nndist, Real.dist_eq]
    rw [abs_of_nonneg (sub_nonneg.mpr (show
      (t a.1.castSucc : ℝ) ≤ t a.1.succ from ht (Fin.castSucc_le_succ a.1)))]
    exact (NNReal.coe_sub (ht (Fin.castSucc_le_succ a.1))).symm
  have h := (hB a.2).hasLaw_sub (t a.1.succ) (t a.1.castSucc)
  convert h using 1
  exact congrArg (gaussianReal 0) he.symm

/-- Summing sequential increments reconstructs every observed path value. -/
theorem finiteBrownianCylinder_increments {m n : ℕ}
    (x : Fin n → ℝ) (q : Fin (m + 1) → Fin n → ℝ) :
    finiteBrownianCylinder x (fun a => q a.1.succ a.2 - q a.1.castSucc a.2) =
      fun k i => x i + q k.succ i - q 0 i := by
  funext k i
  unfold finiteBrownianCylinder
  rw [Fin.sum_Iic_sub k (fun j => q j i)]
  ring

/-- The terminal form of sequential telescoping, including an empty grid. -/
theorem sum_fin_increments {m : ℕ} (q : Fin (m + 1) → ℝ) :
    (∑ k : Fin m, (q k.succ - q k.castSucc)) = q (Fin.last m) - q 0 := by
  rw [Finset.sum_sub_distrib]
  have hs := Fin.sum_univ_succ q
  have hc := Fin.sum_univ_castSucc q
  linarith

/-- Elapsed Brownian variances telescope along any nondecreasing grid. -/
theorem sum_fin_time_increments {m : ℕ}
    (t : Fin (m + 1) → ℝ≥0) (ht : Monotone t) :
    (∑ k : Fin m, ((t k.succ - t k.castSucc : ℝ≥0) : ℝ)) =
      (t (Fin.last m) : ℝ) - t 0 := by
  simp_rw [NNReal.coe_sub (ht (Fin.castSucc_le_succ _))]
  exact sum_fin_increments (fun k => (t k : ℝ))

/-- The elapsed variance to each observation time is the corresponding partial sum. -/
theorem partial_sum_fin_time_increments {m : ℕ}
    (t : Fin (m + 1) → ℝ≥0) (ht : Monotone t) (k : Fin m) :
    (∑ j ∈ Finset.Iic k, ((t j.succ - t j.castSucc : ℝ≥0) : ℝ)) =
      (t k.succ : ℝ) - t 0 := by
  simp_rw [NNReal.coe_sub (ht (Fin.castSucc_le_succ _))]
  exact Fin.sum_Iic_sub k (fun j => (t j : ℝ))


/-- Cameron--Martin likelihood for an actual finite Brownian path cylinder.
A terminal observation is included in the nondecreasing grid. -/
theorem integral_independentBrownian_cylinder_drift
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} (B : Fin n → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hBm : ∀ i t, Measurable (B i t))
    (hBi : iIndepFun (fun i ω t => B i t ω) P)
    (t : Fin (m + 1) → ℝ≥0) (ht : Monotone t) (ht0 : t 0 = 0)
    (c : Fin n → ℝ) (G : (Fin m → Fin n → ℝ) → ℂ) (hG : Measurable G) :
    (∫ ω, (Real.exp ((∑ i, c i * B i (t (Fin.last m)) ω) -
        (∑ i, c i ^ 2) * (t (Fin.last m) : ℝ) / 2) : ℂ) *
      G (fun k i => B i (t k.succ) ω) ∂P) =
      ∫ ω, G (fun k i => B i (t k.succ) ω + c i * (t k.succ : ℝ)) ∂P := by
  let v : Fin m → ℝ≥0 := fun k => t k.succ - t k.castSucc
  let Δ : Ω → Fin m × Fin n → ℝ := fun ω a =>
    B a.2 (t a.1.succ) ω - B a.2 (t a.1.castSucc) ω
  have hΔ := hasLaw_independentBrownian_increments B hB hBm hBi t ht
  have hzero : ∀ᵐ ω ∂P, ∀ i, B i (t 0) ω = 0 := by
    rw [ae_all_iff]
    intro i
    simpa only [ht0] using (hB i).eval_zero_ae_eq_zero
  have hpath : ∀ᵐ ω ∂P, finiteBrownianCylinder (fun _ => 0) (Δ ω) =
      fun k i => B i (t k.succ) ω := by
    filter_upwards [hzero] with ω hω
    rw [show Δ ω = fun a => B a.2 (t a.1.succ) ω -
      B a.2 (t a.1.castSucc) ω from rfl,
      finiteBrownianCylinder_increments (q := fun j i => B i (t j) ω)]
    simp only [zero_add, hω, sub_zero]
  have hsum : ∀ᵐ ω ∂P, ∀ i, (∑ k, Δ ω (k, i)) =
      B i (t (Fin.last m)) ω := by
    filter_upwards [hzero] with ω hω i
    change (∑ k : Fin m, (B i (t k.succ) ω - B i (t k.castSucc) ω)) = _
    rw [sum_fin_increments (q := fun j => B i (t j) ω), hω, sub_zero]
  have hv : (∑ k, (v k : ℝ)) = (t (Fin.last m) : ℝ) := by
    simpa only [v, ht0, NNReal.coe_zero, sub_zero] using sum_fin_time_increments t ht
  have hvk (k : Fin m) : (∑ j ∈ Finset.Iic k, (v j : ℝ)) = (t k.succ : ℝ) := by
    simpa only [v, ht0, NNReal.coe_zero, sub_zero] using
      partial_sum_fin_time_increments t ht k
  let F : (Fin m × Fin n → ℝ) → ℂ := fun y =>
    (Real.exp ((∑ i, c i * ∑ k, y (k, i)) -
      (∑ i, c i ^ 2) * (∑ k, (v k : ℝ)) / 2) : ℂ) *
        G (finiteBrownianCylinder (fun _ => 0) y)
  let H : (Fin m × Fin n → ℝ) → ℂ := fun y =>
    G (fun k i => finiteBrownianCylinder (fun _ => 0) y k i +
      c i * (∑ j ∈ Finset.Iic k, (v j : ℝ)))
  have hFm : Measurable F := by
    unfold F finiteBrownianCylinder
    fun_prop
  have hHm : Measurable H := by
    unfold H finiteBrownianCylinder
    fun_prop
  calc
    _ = ∫ ω, F (Δ ω) ∂P := by
      apply integral_congr_ae
      filter_upwards [hpath, hsum] with ω hp hs
      simp only [F, hp, hs, hv]
    _ = ∫ y, F y ∂Measure.pi (fun a : Fin m × Fin n => gaussianReal 0 (v a.1)) :=
      hΔ.integral_comp hFm.aestronglyMeasurable
    _ = ∫ y, H y ∂Measure.pi (fun a : Fin m × Fin n => gaussianReal 0 (v a.1)) :=
      integral_finiteBrownianCylinder_coordinate_drift (fun _ => 0) v c G hG
    _ = ∫ ω, H (Δ ω) ∂P := (hΔ.integral_comp hHm.aestronglyMeasurable).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hpath] with ω hp
      simp only [H, hp, hvk]


/-- Pushing a density through a measurable map when the density factors
through that map. -/
theorem map_withDensity_comp
    {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (μ : Measure A) (f : A → E) (hf : Measurable f)
    (w : E → ℝ≥0∞) (hw : Measurable w) :
    (μ.withDensity (fun a => w (f a))).map f = (μ.map f).withDensity w := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg hf]
  calc
    _ = ∫⁻ a, w (f a) * g (f a) ∂μ :=
      lintegral_withDensity_eq_lintegral_mul μ (hw.comp hf) (hg.comp hf)
    _ = ∫⁻ a, w a * g a ∂μ.map f := (lintegral_map (hw.mul hg) hf).symm
    _ = _ := (lintegral_withDensity_eq_lintegral_mul (μ.map f) hw hg).symm

/-- Coordinatewise translations send the centered product Gaussian to the
product Gaussian with the prescribed means. -/
theorem measurePreserving_gaussian_coordinate_drift {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) (c : ι → ℝ) :
    MeasurePreserving (fun y : ι → ℝ => fun i => c i * v i + y i)
      (Measure.pi (fun i => gaussianReal 0 (v i)))
      (Measure.pi (fun i => gaussianReal (c i * v i) (v i))) :=
  measurePreserving_pi _ _ (fun i =>
    ⟨by fun_prop, by simpa only [zero_add] using
      gaussianReal_map_const_add (μ := 0) (v := v i) (c i * v i)⟩)


/-- Transport the finite Gaussian likelihood to any measurable random vector
with the centered product-Gaussian law, and then to any measurable observable. -/
theorem map_gaussian_coordinate_drift_of_hasLaw
    {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Fintype ι]
    {P : Measure Ω} (v : ι → ℝ≥0) (c : ι → ℝ)
    (X : Ω → ι → ℝ) (hXm : Measurable X)
    (hX : HasLaw X (Measure.pi (fun i => gaussianReal 0 (v i))) P)
    (G : (ι → ℝ) → E) (hG : Measurable G) :
    (P.withDensity (fun ω => ENNReal.ofReal
      (∏ i, Real.exp (c i * X ω i - c i ^ 2 * v i / 2)))).map (fun ω => G (X ω)) =
      P.map (fun ω => G (fun i => c i * v i + X ω i)) := by
  let w : (ι → ℝ) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (∏ i, Real.exp (c i * y i - c i ^ 2 * v i / 2))
  let S : (ι → ℝ) → ι → ℝ := fun y i => c i * v i + y i
  have hw : Measurable w := by unfold w; fun_prop
  have hS : Measurable S := by unfold S; fun_prop
  calc
    _ = ((P.withDensity (fun ω => w (X ω))).map X).map G := by
      rw [Measure.map_map hG hXm]
      rfl
    _ = ((P.map X).withDensity w).map G := by rw [map_withDensity_comp P X hXm w hw]
    _ = (Measure.pi (fun i => gaussianReal (c i * v i) (v i))).map G := by
      rw [hX.map_eq, finite_gaussian_coordinate_drift_withDensity v c]
    _ = ((Measure.pi (fun i => gaussianReal 0 (v i))).map S).map G := by
      rw [(measurePreserving_gaussian_coordinate_drift v c).map_eq]
    _ = ((P.map X).map S).map G := by rw [hX.map_eq]
    _ = _ := by
      rw [Measure.map_map hS hXm, Measure.map_map hG (hS.comp hXm)]
      rfl


/-- The product of all coordinate and time likelihood factors reduces to
the terminal increment and total time. -/
theorem gaussian_time_coordinate_drift_product {m n : ℕ}
    (v : Fin m → ℝ≥0) (c : Fin n → ℝ) (y : Fin m × Fin n → ℝ) :
    (∏ a : Fin m × Fin n,
      Real.exp (c a.2 * y a - c a.2 ^ 2 * v a.1 / 2)) =
      Real.exp ((∑ i, c i * ∑ k, y (k, i)) -
        (∑ i, c i ^ 2) * (∑ k, (v k : ℝ)) / 2) := by
  rw [finite_gaussian_coordinate_drift_product]
  congr 1
  simp only [Finset.sum_sub_distrib, Fintype.sum_prod_type]
  simp_rw [← Finset.sum_div]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun k i => c i ^ 2 * (v k : ℝ))]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

/-- Exact finite-dimensional path change of measure, expressed as equality of
laws and valid for every measurable joint observable of the path cylinder. -/
theorem map_independentBrownian_cylinder_drift
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    {m n : ℕ} (B : Fin n → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hBm : ∀ i t, Measurable (B i t))
    (hBi : iIndepFun (fun i ω t => B i t ω) P)
    (t : Fin (m + 1) → ℝ≥0) (ht : Monotone t) (ht0 : t 0 = 0)
    (c : Fin n → ℝ) (G : (Fin m → Fin n → ℝ) → E) (hG : Measurable G) :
    (P.withDensity (fun ω => ENNReal.ofReal
      (Real.exp ((∑ i, c i * B i (t (Fin.last m)) ω) -
        (∑ i, c i ^ 2) * (t (Fin.last m) : ℝ) / 2)))).map
      (fun ω => G (fun k i => B i (t k.succ) ω)) =
      P.map (fun ω => G (fun k i => B i (t k.succ) ω +
        c i * (t k.succ : ℝ))) := by
  let v : Fin m → ℝ≥0 := fun k => t k.succ - t k.castSucc
  let Δ : Ω → Fin m × Fin n → ℝ := fun ω a =>
    B a.2 (t a.1.succ) ω - B a.2 (t a.1.castSucc) ω
  have hΔ := hasLaw_independentBrownian_increments B hB hBm hBi t ht
  have hΔm : Measurable Δ := by unfold Δ; fun_prop
  have hzero : ∀ᵐ ω ∂P, ∀ i, B i (t 0) ω = 0 := by
    rw [ae_all_iff]
    intro i
    simpa only [ht0] using (hB i).eval_zero_ae_eq_zero
  have hpath : ∀ᵐ ω ∂P, finiteBrownianCylinder (fun _ => 0) (Δ ω) =
      fun k i => B i (t k.succ) ω := by
    filter_upwards [hzero] with ω hω
    change finiteBrownianCylinder (fun _ => 0)
      (fun a => B a.2 (t a.1.succ) ω - B a.2 (t a.1.castSucc) ω) = _
    rw [finiteBrownianCylinder_increments (q := fun j i => B i (t j) ω)]
    simp only [zero_add, hω, sub_zero]
  have hsum : ∀ᵐ ω ∂P, ∀ i, (∑ k, Δ ω (k, i)) =
      B i (t (Fin.last m)) ω := by
    filter_upwards [hzero] with ω hω i
    change (∑ k : Fin m, (B i (t k.succ) ω - B i (t k.castSucc) ω)) = _
    rw [sum_fin_increments (q := fun j => B i (t j) ω), hω, sub_zero]
  have hv : (∑ k, (v k : ℝ)) = (t (Fin.last m) : ℝ) := by
    simpa only [v, ht0, NNReal.coe_zero, sub_zero] using sum_fin_time_increments t ht
  have hvk (k : Fin m) : (∑ j ∈ Finset.Iic k, (v j : ℝ)) = (t k.succ : ℝ) := by
    simpa only [v, ht0, NNReal.coe_zero, sub_zero] using
      partial_sum_fin_time_increments t ht k
  have hC : Measurable (fun y => G (finiteBrownianCylinder (fun _ : Fin n => 0) y)) := by
    apply hG.comp
    unfold finiteBrownianCylinder
    fun_prop
  have h := map_gaussian_coordinate_drift_of_hasLaw
    (fun a : Fin m × Fin n => v a.1) (fun a => c a.2) Δ hΔm hΔ
    (fun y => G (finiteBrownianCylinder (fun _ : Fin n => 0) y)) hC
  have hw : (fun ω => ENNReal.ofReal
      (∏ a : Fin m × Fin n,
        Real.exp (c a.2 * Δ ω a - c a.2 ^ 2 * v a.1 / 2))) =ᵐ[P]
      (fun ω => ENNReal.ofReal (Real.exp
        ((∑ i, c i * B i (t (Fin.last m)) ω) -
          (∑ i, c i ^ 2) * (t (Fin.last m) : ℝ) / 2))) := by
    filter_upwards [hsum] with ω hω
    rw [gaussian_time_coordinate_drift_product, hv]
    simp only [hω]
  rw [withDensity_congr_ae hw] at h
  calc
    _ = _ := (Measure.map_congr ((withDensity_absolutelyContinuous P _).ae_eq
      (hpath.mono fun ω hp => congrArg G hp))).symm
    _ = _ := h
    _ = _ := by
      apply Measure.map_congr
      filter_upwards [hpath] with ω hp
      rw [finiteBrownianCylinder_coordinate_drift, hp]
      simp only [hvk]


/-- Appending a terminal bound preserves the order of a finite observation grid. -/
theorem monotone_fin_snoc {m : ℕ} {f : Fin m → ℝ≥0} {T : ℝ≥0}
    (hf : Monotone f) (hT : ∀ k, f k ≤ T) : Monotone (Fin.snoc f T) := by
  intro a b hab
  induction a using Fin.lastCases with
  | last =>
    have hb : b = Fin.last m := le_antisymm (Fin.le_last _) hab
    subst b
    exact le_rfl
  | cast a =>
    induction b using Fin.lastCases with
    | last => simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hT a
    | cast b =>
      simpa only [Fin.snoc_castSucc] using hf (Fin.castSucc_le_castSucc_iff.mp hab)

/-- Constant drift on the whole path up to a finite horizon. Finite-cylinder
likelihoods determine the path law by uniqueness of the projective limit. -/
theorem map_independentBrownian_path_drift
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (B : Fin n → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hBm : ∀ i t, Measurable (B i t))
    (hBi : iIndepFun (fun i ω t => B i t ω) P)
    (T : ℝ≥0) (c : Fin n → ℝ) :
    (P.withDensity (fun ω => ENNReal.ofReal
      (Real.exp ((∑ i, c i * B i T ω) -
        (∑ i, c i ^ 2) * (T : ℝ) / 2)))).map
      (fun ω (s : Set.Iic T) i => B i s ω) =
      P.map (fun ω (s : Set.Iic T) i => B i s ω + c i * (s : ℝ≥0)) := by
  classical
  have : IsProbabilityMeasure P := hBi.isProbabilityMeasure
  let X : Ω → Set.Iic T → Fin n → ℝ := fun ω s i => B i s ω
  let Y : Ω → Set.Iic T → Fin n → ℝ := fun ω s i => B i s ω + c i * (s : ℝ≥0)
  let w : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal
    (Real.exp ((∑ i, c i * B i T ω) - (∑ i, c i ^ 2) * (T : ℝ) / 2))
  have hXm : Measurable X := by unfold X; fun_prop
  have hYm : Measurable Y := by unfold Y; fun_prop
  let ν : (I : Finset (Set.Iic T)) → Measure (I → Fin n → ℝ) :=
    fun I => P.map (fun ω => I.restrict (Y ω))
  have : ∀ I, IsFiniteMeasure (ν I) := fun I => inferInstanceAs
    (IsFiniteMeasure (P.map (fun ω => I.restrict (Y ω))))
  have hν : IsProjectiveLimit (P.map Y) ν :=
    isProjectiveLimit_map hYm.aemeasurable
  apply IsProjectiveLimit.unique (P := ν) ?_ hν
  intro I
  rw [Measure.map_map (Finset.measurable_restrict I) hXm]
  let J : Finset ℝ≥0 := I.image (fun s : Set.Iic T => (s : ℝ≥0))
  have hJ : ∀ s ∈ J, s ≤ T := by
    intro s hs
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
    exact r.2
  let grid : Fin (J.card + 1) → ℝ≥0 := Fin.cons 0 (J.orderEmbOfFin rfl)
  have hgrid : Monotone grid := by
    intro a b hab
    induction a using Fin.cases with
    | zero => simpa only [grid, Fin.cons_zero] using (show (0 : ℝ≥0) ≤ grid b from zero_le)
    | succ a =>
      induction b using Fin.cases with
      | zero => exact False.elim (by simp at hab)
      | succ b =>
        simpa only [grid, Fin.cons_succ] using
          (J.orderEmbOfFin rfl).monotone (Fin.succ_le_succ_iff.mp hab)
  have hgridT : ∀ k, grid k ≤ T := by
    intro k
    induction k using Fin.cases with
    | zero => simp only [grid, Fin.cons_zero, zero_le]
    | succ k =>
      simpa only [grid, Fin.cons_succ] using hJ _ (J.orderEmbOfFin_mem rfl k)
  let t : Fin (J.card + 1 + 1) → ℝ≥0 := Fin.snoc grid T
  have ht : Monotone t := monotone_fin_snoc hgrid hgridT
  have ht0 : t 0 = 0 := by
    simp only [t, Fin.snoc_apply_zero, grid, Fin.cons_zero]
  have htT : t (Fin.last (J.card + 1)) = T := by simp only [t, Fin.snoc_last]
  let pick : I → Fin J.card := fun s =>
    (J.orderIsoOfFin rfl).symm ⟨(s.val : ℝ≥0), Finset.mem_image.mpr ⟨s.val, s.property, rfl⟩⟩
  have hpick (s : I) : t (pick s).castSucc.succ = s.val := by
    change (Fin.snoc grid T : Fin (J.card + 1 + 1) → ℝ≥0) (pick s).castSucc.succ = _
    rw [Fin.succ_castSucc, Fin.snoc_castSucc]
    simp only [grid, Fin.cons_succ]
    change ((J.orderIsoOfFin rfl) ((J.orderIsoOfFin rfl).symm _ ) : ℝ≥0) = _
    simp
  let G : (Fin (J.card + 1) → Fin n → ℝ) → I → Fin n → ℝ :=
    fun q s i => q (pick s).castSucc i
  have hG : Measurable G := by unfold G; fun_prop
  have h := map_independentBrownian_cylinder_drift B hB hBm hBi t ht ht0 c G hG
  simpa only [htT, G, hpick, ν, X, Y, w, Function.comp_def, Finset.restrict_def] using h

/-- The entire finite-horizon Brownian path law tilted by the terminal
Gaussian likelihood is precisely the law of the constant-drift path. -/
theorem independentBrownian_path_drift_withDensity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (B : Fin n → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hBm : ∀ i t, Measurable (B i t))
    (hBi : iIndepFun (fun i ω t => B i t ω) P)
    (T : ℝ≥0) (c : Fin n → ℝ) :
    (P.map (fun ω (s : Set.Iic T) i => B i s ω)).withDensity
      (fun path => ENNReal.ofReal
        (Real.exp ((∑ i, c i * path ⟨T, le_rfl⟩ i) -
          (∑ i, c i ^ 2) * (T : ℝ) / 2))) =
      P.map (fun ω (s : Set.Iic T) i => B i s ω + c i * (s : ℝ≥0)) := by
  rw [← map_withDensity_comp P (fun ω (s : Set.Iic T) i => B i s ω)
    (by fun_prop) _ (by fun_prop)]
  exact map_independentBrownian_path_drift B hB hBm hBi T c


/-- The finite-horizon path likelihood with any finite coordinate indexing.
In particular, the coordinates may be the real and imaginary matrix entries. -/
theorem map_independentBrownian_path_drift_fintype
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    (B : ι → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hBm : ∀ i t, Measurable (B i t))
    (hBi : iIndepFun (fun i ω t => B i t ω) P)
    (T : ℝ≥0) (c : ι → ℝ) :
    (P.withDensity (fun ω => ENNReal.ofReal
      (Real.exp ((∑ i, c i * B i T ω) -
        (∑ i, c i ^ 2) * (T : ℝ) / 2)))).map
      (fun ω (s : Set.Iic T) i => B i s ω) =
      P.map (fun ω (s : Set.Iic T) i => B i s ω + c i * (s : ℝ≥0)) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have h := map_independentBrownian_path_drift (fun j => B (e j))
    (fun j => hB (e j)) (fun j => hBm (e j))
    (hBi.precomp e.injective) T (fun j => c (e j))
  have hs (ω : Ω) : (∑ j, c (e j) * B (e j) T ω) =
      ∑ i, c i * B i T ω := e.sum_comp (fun i => c i * B i T ω)
  have he : (∑ j, c (e j) ^ 2) = ∑ i, c i ^ 2 := e.sum_comp (fun i => c i ^ 2)
  simp only [hs, he] at h
  let R : (Set.Iic T → Fin (Fintype.card ι) → ℝ) → Set.Iic T → ι → ℝ :=
    fun path s i => path s (e.symm i)
  have hR : Measurable R := by unfold R; fun_prop
  have h' := congrArg (fun μ => μ.map R) h
  rw [Measure.map_map hR (by fun_prop), Measure.map_map hR (by fun_prop)] at h'
  simpa only [Function.comp_def, R, e.apply_symm_apply] using h'

/-- The path-law version of the finite-index constant-drift likelihood. -/
theorem independentBrownian_path_drift_withDensity_fintype
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    (B : ι → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hBm : ∀ i t, Measurable (B i t))
    (hBi : iIndepFun (fun i ω t => B i t ω) P)
    (T : ℝ≥0) (c : ι → ℝ) :
    (P.map (fun ω (s : Set.Iic T) i => B i s ω)).withDensity
      (fun path => ENNReal.ofReal
        (Real.exp ((∑ i, c i * path ⟨T, le_rfl⟩ i) -
          (∑ i, c i ^ 2) * (T : ℝ) / 2))) =
      P.map (fun ω (s : Set.Iic T) i => B i s ω + c i * (s : ℝ≥0)) := by
  rw [← map_withDensity_comp P (fun ω (s : Set.Iic T) i => B i s ω)
    (by fun_prop) _ (by fun_prop)]
  exact map_independentBrownian_path_drift_fintype B hB hBm hBi T c


end
end MatrixBMDrift
