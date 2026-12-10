module

public import MatrixBMDrift.GramOrbitEigenfunction
public import InterlacingDiffusions.Kernel.HTransform

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MatrixBMDrift

noncomputable def gramOrbitH {k n : ℕ} (hkn : n ≤ k) (M : CMatrix k n)
    (X : PSDMatrix n) : ℝ≥0∞ :=
  ENNReal.ofReal (gramOrbitWeight hkn M X)

noncomputable def gramOrbitEigenvalue {k n : ℕ} (M : CMatrix k n) (t : Time) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (driftEnergy M * (t : ℝ) / 2))

theorem measurable_gramOrbitH {k n : ℕ} (hkn : n ≤ k) (M : CMatrix k n) :
    Measurable (gramOrbitH hkn M) :=
  (measurable_gramOrbitWeight hkn M).ennreal_ofReal

theorem gramOrbitH_pos_finite {k n : ℕ} (hkn : n ≤ k) (M : CMatrix k n) (X : PSDMatrix n) :
    0 < gramOrbitH hkn M X ∧ gramOrbitH hkn M X < ∞ :=
  ⟨ENNReal.ofReal_pos.mpr (gramOrbitWeight_pos hkn M X), ENNReal.ofReal_lt_top⟩

theorem gramOrbitEigenvalue_pos_finite {k n : ℕ} (M : CMatrix k n) (t : Time) :
    0 < gramOrbitEigenvalue M t ∧ gramOrbitEigenvalue M t < ∞ :=
  ⟨ENNReal.ofReal_pos.mpr (Real.exp_pos _), ENNReal.ofReal_lt_top⟩

@[simp] theorem gramOrbitEigenvalue_zero {k n : ℕ} (M : CMatrix k n) :
    gramOrbitEigenvalue M 0 = 1 := by simp [gramOrbitEigenvalue]

theorem gramOrbitEigenvalue_add {k n : ℕ} (M : CMatrix k n) (s t : Time) :
    gramOrbitEigenvalue M (s+t) = gramOrbitEigenvalue M t * gramOrbitEigenvalue M s := by
  simp only [gramOrbitEigenvalue, NNReal.coe_add, mul_add, add_div, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact mul_comm _ _

theorem gramOrbitEigenvalue_inv {k n : ℕ} (M : CMatrix k n) (t : Time) :
    (gramOrbitEigenvalue M t)⁻¹ = ENNReal.ofReal (Real.exp (-driftEnergy M * (t : ℝ) / 2)) := by
  unfold gramOrbitEigenvalue
  rw [neg_mul, neg_div, Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]

private theorem gramOrbit_transformSemigroup {k n : ℕ} (hkn : n ≤ k) (M : CMatrix k n) :
    let Q := fun t => InterlacingDiffusions.hTransform (centralGramKernel hkn t)
      (gramOrbitEigenvalue M t) (gramOrbitH hkn M)
    Q 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (Q t)) ∧
      ∀ s t, Q (s+t) = (Q t).comp (Q s) :=
  InterlacingDiffusions.hTransform_semigroup (centralGramKernel hkn) (gramOrbitEigenvalue M)
    (measurable_gramOrbitH hkn M) (gramOrbitH_pos_finite hkn M)
    (gramOrbitEigenvalue_pos_finite M) (gramOrbitEigenvalue_zero M)
    (gramOrbitEigenvalue_add M) (centralGramSemigroup hkn).zero (centralGramSemigroup hkn).add
    (fun t X => by
      change (∫⁻ Y, ENNReal.ofReal (gramOrbitWeight hkn M Y) ∂centralGramKernel hkn t X) = _
      rw [lintegral_centralGramKernel_gramOrbitWeight,
        ENNReal.ofReal_mul (Real.exp_nonneg _)]
      rfl)

/-- The conservative h-transform of the central Gram semigroup, using the
actual normalized Haar orbital weight on every PSD state. -/
noncomputable def driftGramOrbitSemigroup {k n : ℕ} (hkn : n ≤ k) (M : CMatrix k n) :
    MarkovSemigroup (PSDMatrix n) where
  kernel t := InterlacingDiffusions.hTransform (centralGramKernel hkn t)
    (gramOrbitEigenvalue M t) (gramOrbitH hkn M)
  isMarkov := by exact (gramOrbit_transformSemigroup hkn M).2.1
  zero := by exact (gramOrbit_transformSemigroup hkn M).1
  add := by exact (gramOrbit_transformSemigroup hkn M).2.2

theorem driftGramOrbitSemigroup_kernel {k n : ℕ} (hkn : n ≤ k) (M : CMatrix k n)
    (t : Time) (X : PSDMatrix n) :
    (driftGramOrbitSemigroup hkn M).kernel t X = (centralGramKernel hkn t X).withDensity
      (fun Y => ENNReal.ofReal (Real.exp (-driftEnergy M * (t : ℝ) / 2) *
        (gramOrbitWeight hkn M Y / gramOrbitWeight hkn M X))) := by
  let h := gramOrbitH hkn M
  let c := gramOrbitEigenvalue M t
  change InterlacingDiffusions.hTransform (centralGramKernel hkn t) c h X = _
  rw [InterlacingDiffusions.hTransform, InterlacingDiffusions.weightedKernel,
    Kernel.withDensity_apply _ (InterlacingDiffusions.measurable_weight
      (measurable_gramOrbitH hkn M) (measurable_gramOrbitH hkn M) c⁻¹)]
  congr 1
  funext Y
  change (gramOrbitEigenvalue M t)⁻¹ * ENNReal.ofReal (gramOrbitWeight hkn M Y) /
      ENNReal.ofReal (gramOrbitWeight hkn M X) = _
  rw [gramOrbitEigenvalue_inv, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← ENNReal.ofReal_div_of_pos (gramOrbitWeight_pos hkn M X), mul_div_assoc]

end MatrixBMDrift
