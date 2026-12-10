module

public import InfiniteDyson.DenseWegnerModelCorrespondenceGUE
public import InfiniteDyson.DenseWegnerGUESamplerDensity
public import InfiniteDyson.DenseWegnerSourceWeylGaussian
public import InfiniteDyson.DenseWegnerUnitaryProbe

/-! The unscaled centered GUE law used in the fixed-coordinate
calculation. Its relationship to the actual normalized sampler is exact. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory CauchyMoments Matrix
open scoped ENNReal NNReal Matrix

namespace InfiniteDyson

/-- Independent unscaled GUE entries have variance one on the diagonal
and variance one half for each real off-diagonal component. -/
noncomputable def denseWegnerCenteredEntryLaw (n : ℕ) : Measure (HermitianMatrix n) :=
  denseGUEEntryLaw n 0 1

instance (n : ℕ) : IsProbabilityMeasure (denseWegnerCenteredEntryLaw n) :=
  denseGUEEntryLaw_probability n 0 1

theorem denseWegner_centered_entryLaw_eq_map (n : ℕ) :
    (denseGUELaw n).map (denseWegnerGUEIntrinsicPhysical (0 : Fin n → ℝ) 1) =
      denseWegnerCenteredEntryLaw n :=
  denseGUELaw_map_intrinsic_physical_eq_entryLaw n _ zero_lt_one _
    (measurable_denseWegnerGUEIntrinsicPhysical _ _)
    (denseWegnerGUEIntrinsicPhysical_ae_coe _ _)

theorem denseWegner_centered_intrinsicPhysical_ae_coe (n : ℕ) :
    ∀ᵐ V ∂denseGUELaw n,
      (denseWegnerGUEIntrinsicPhysical (0 : Fin n → ℝ) 1 V : Matrix (Fin n) (Fin n) ℂ) =
        (Real.sqrt (n : ℝ) : ℂ) • V := by
  filter_upwards [denseWegnerGUEIntrinsicPhysical_ae_coe (0 : Fin n → ℝ) 1] with V hV
  simpa [denseWegnerGUEPhysical] using hV

/-- Centered Hermitian Gaussian noise is invariant under each fixed
unitary conjugation, by its literal invariant entry density. -/
theorem denseWegner_centered_entryLaw_conjugate (n : ℕ) (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (denseWegnerCenteredEntryLaw n).map (hermitianConjugate U) = denseWegnerCenteredEntryLaw n := by
  let c := ENNReal.ofReal (denseSourceGaussianConstant n (0 : Fin n → ℝ) 1)
  have hDensity : denseWegnerCenteredEntryLaw n =
      (hermitianEntryMeasure n).withDensity (fun H => c * denseWegnerGaussianRadial 1 H) := by
    change denseGUEEntryLaw n (0 : Fin n → ℝ) 1 = _
    refine (denseGUEEntryLaw_eq_withDensity_source n (0 : Fin n → ℝ)
      (zero_lt_one : (0 : ℝ) < 1)).trans ?_
    apply congrArg (hermitianEntryMeasure n).withDensity
    funext H
    change c * denseWegnerGaussianRadial 1 H *
      denseSourceTilt (fun i => (0 : Fin n → ℝ) i / 1) H =
      c * denseWegnerGaussianRadial 1 H
    have h : denseSourceTilt (fun i => (0 : Fin n → ℝ) i / 1) H = 1 := by
      unfold denseSourceTilt
      simp
    rw [h, mul_one]
  rw [hDensity]
  exact denseWegner_map_radial_density_conjugate 1 c U

/-- For any deterministic Hermitian deformation, the matrix and each
lower-dimensional centered-GUE block are nonsingular almost surely. -/
theorem denseWegner_centered_entryLaw_ae_isUnit_det_add {n : ℕ} (A : HermitianMatrix n) :
    ∀ᵐ V ∂denseWegnerCenteredEntryLaw n, IsUnit (((A + V : HermitianMatrix n) :
      Matrix (Fin n) (Fin n) ℂ).det) := by
  cases n with
  | zero => exact Eventually.of_forall (fun _ => by simp [Matrix.det_isEmpty])
  | succ n =>
    let s := Real.sqrt ((n + 1 : ℕ) : ℝ)
    have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
    let F := denseWegnerGUEIntrinsicPhysical (0 : Fin (n + 1) → ℝ) 1
    let D : HermitianMatrix (n + 1) := s⁻¹ • A
    have hD := denseGUELaw_ae_isUnit_det_deformed (n + 1) D D.isHermitian 0
    have hF : Measurable F := measurable_denseWegnerGUEIntrinsicPhysical _ _
    have hSet : MeasurableSet {V : HermitianMatrix (n + 1) | IsUnit (((A + V :
        HermitianMatrix (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).det)} := by
      simp only [isUnit_iff_ne_zero]
      apply (measurableSet_eq_fun ?_ measurable_const).compl
      have hMeas : Measurable (fun V : HermitianMatrix (n + 1) =>
        (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) + V) := by
        apply Measurable.of_eval_matrix
        intro i j
        exact measurable_const.add
          ((measurable_subtype_coe : Measurable
            ((↑) : HermitianMatrix (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)).eval_matrix)
      exact (continuous_id.matrix_det.measurable).comp hMeas
    rw [← denseWegner_centered_entryLaw_eq_map]
    apply (ae_map_iff hF.aemeasurable hSet).mpr
    filter_upwards [hD, denseWegner_centered_intrinsicPhysical_ae_coe (n + 1)] with V hVD hV
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hScale : (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) + (F V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
        (s : ℂ) • ((D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) + V) := by
      rw [hV, smul_add]
      change _ = (s : ℂ) • (((s⁻¹ : ℝ) : ℂ) •
        (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) + _
      rw [smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hsC, one_smul]
    change IsUnit (((A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) + (F V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)).det)
    rw [hScale, Matrix.det_smul]
    simpa only [Complex.ofReal_zero, zero_smul, sub_zero] using
      (IsUnit.pow _ (isUnit_iff_ne_zero.mpr hsC)).mul hVD

end InfiniteDyson
