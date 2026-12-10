module

public import InfiniteDyson.DenseWegnerGUETrace

/-! Fixed-energy invertibility for the actual constructed normalized
complex GUE, obtained from its proved independent scalar decomposition.
The Dyson spectral law and the APSSS inverse tail remain separate. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal Matrix ComplexConjugate
namespace InfiniteDyson

theorem measurable_denseGUETraceMatrix (k : ℕ) : Measurable (denseGUETraceMatrix k) := by
  apply Measurable.of_eval_matrix
  intro i j
  simp_rw [denseGUETraceMatrix_eq_base_add_scalar]
  change Measurable (fun p : DenseGUETraceBaseSample k × ℝ =>
    denseGUETraceBaseMatrix k p.1 i j + ((p.2 / ((k+1 : ℕ) : ℝ) : ℝ) : ℂ) * (1 : Matrix (Fin (k+1)) (Fin (k+1)) ℂ) i j)
  exact (((measurable_denseGUETraceBaseMatrix k).comp measurable_fst).eval_matrix).add (by fun_prop)

/-- The scalar trace coefficient `r/n` is a nondegenerate real Gaussian,
so its distribution is atomless for every nonempty size. -/
theorem nullSingletonClass_gaussian_div_size (k : ℕ) :
    NullSingletonClass ((gaussianReal 0 1).map (fun r => r / ((k+1 : ℕ) : ℝ))) := by
  rw [gaussianReal_map_div_const]
  apply nullSingletonClass_gaussianReal
  apply div_ne_zero one_ne_zero
  intro hz
  have hzR := congrArg (fun x : ℝ≥0 => (x : ℝ)) hz
  change (((k+1 : ℕ) : ℝ) ^ 2) = 0 at hzR
  have hn : (0 : ℝ) < ((k+1 : ℕ) : ℝ) := by positivity
  nlinarith

/-- Adding the constructed normalized complex GUE to any fixed Hermitian
matrix gives an invertible matrix at each fixed real energy, almost surely. -/
theorem denseGUELaw_ae_isUnit_det_deformed (n : ℕ)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (E : ℝ) :
    ∀ᵐ V ∂denseGUELaw n, IsUnit (A + V - (E : ℂ) • 1).det := by
  cases n with
  | zero => exact Eventually.of_forall (fun _ => by simp [Matrix.det_isEmpty])
  | succ k =>
    let ν := (gaussianReal 0 1).map (fun r => r / ((k+1 : ℕ) : ℝ))
    let : NullSingletonClass ν := nullSingletonClass_gaussian_div_size k
    let B : DenseGUETraceBaseSample k → Matrix (Fin (k+1)) (Fin (k+1)) ℂ :=
      fun ω => A + denseGUETraceBaseMatrix k ω
    have hB : Measurable B := by
      apply Measurable.of_eval_matrix
      intro i j
      exact measurable_const.add ((measurable_denseGUETraceBaseMatrix k).eval_matrix)
    have hBH : ∀ᵐ ω ∂denseGUETraceBaseLaw k, (B ω).IsHermitian :=
      Eventually.of_forall (fun ω => hA.add (denseGUETraceBaseMatrix_hermitian k ω))
    have hInv := ae_isUnit_det_random_hermitian_scalar_shift (denseGUETraceBaseLaw k) ν B hB hBH E
    have hScale : MeasurePreserving (fun r : ℝ => r / ((k+1 : ℕ) : ℝ)) (gaussianReal 0 1) ν :=
      ⟨by fun_prop, rfl⟩
    have hPull := ((MeasurePreserving.id (denseGUETraceBaseLaw k)).prod hScale).quasiMeasurePreserving.ae hInv
    have hPull' : ∀ᵐ p ∂(denseGUETraceBaseLaw k).prod (gaussianReal 0 1),
        IsUnit (A + denseGUETraceMatrix k p - (E : ℂ) • 1).det := by
      filter_upwards [hPull] with p hp
      convert hp using 1
      congr 1
      simp only [Prod.map_fst, Prod.map_snd, id_eq, B, denseGUETraceMatrix_eq_base_add_scalar,
        Complex.ofReal_sub, sub_smul]
      abel
    have hEvent : MeasurableSet {V : Matrix (Fin (k+1)) (Fin (k+1)) ℂ |
        IsUnit (A + V - (E : ℂ) • 1).det} := by
      simp only [isUnit_iff_ne_zero]
      apply (measurableSet_eq_fun ?_ measurable_const).compl
      exact (by fun_prop : Continuous (fun V : Matrix (Fin (k+1)) (Fin (k+1)) ℂ =>
        (A + V - (E : ℂ) • 1).det)).measurable
    rw [← denseGUETraceMatrix_map_eq k]
    exact (ae_map_iff (measurable_denseGUETraceMatrix k).aemeasurable hEvent).mpr hPull'

end InfiniteDyson
