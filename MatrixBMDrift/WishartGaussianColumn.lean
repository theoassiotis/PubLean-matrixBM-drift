module

public import MatrixBMDrift.WishartResidualScaling
public import MatrixBMDrift.CentralSpectralTranslationColumnGaussian

/-! The independent real and imaginary Brownian coordinates give the
usual isotropic complex Gaussian law of the new Wishart column. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal NNReal

namespace MatrixBMDrift

private theorem matrixGaussian_map_entries_one (k n : ℕ) :
    (matrixGaussian k n 1).map (fun A (p : Fin k × Fin n) => A p.1 p.2) =
      Measure.pi (fun _ : Fin k × Fin n => stdGaussian ℂ) := by
  let I := Fin k × Fin n
  let realPair := Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)
  let f (x : Fin 2 → ℝ) : ℂ := ∑ j, x j • Complex.orthonormalBasisOneI j
  have hf : Measurable f := by fun_prop
  have hscalar : realPair.map f = stdGaussian ℂ :=
    (stdGaussian_eq_map_pi_orthonormalBasis Complex.orthonormalBasisOneI).symm
  let e : (Σ _ : I, Fin 2) ≃ (I × Bool) :=
    { toFun := fun x => (x.1, finTwoEquiv x.2)
      invFun := fun x => ⟨x.1, finTwoEquiv.symm x.2⟩
      left_inv := fun x => by cases x; simp
      right_inv := fun x => by cases x; simp }
  let split (x : I → Fin 2 → ℝ) (p : I × Bool) := x p.1 (finTwoEquiv.symm p.2)
  have hm (p : I × Bool) : Measurable (fun x : I → Fin 2 → ℝ => split x p) :=
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hsplit : (Measure.pi (fun _ : I => realPair)).map split =
      Measure.pi (fun _ : I × Bool => gaussianReal 0 1) := by
    let uncurry (x : I → Fin 2 → ℝ) (j : Σ _ : I, Fin 2) := x j.1 j.2
    let reindex := MeasurableEquiv.piCongrLeft (fun _ : I × Bool => ℝ) e
    have hComp : (reindex : ((Σ _ : I, Fin 2) → ℝ) → I × Bool → ℝ) ∘ uncurry = split := by
      funext x p
      have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : I × Bool => ℝ)
        e (uncurry x) (e.symm p)
      rw [Equiv.apply_symm_apply] at h
      calc
        (reindex ∘ uncurry) x p = uncurry x (e.symm p) := h
        _ = split x p := by dsimp [uncurry, e, split]
    have hu : Measurable uncurry :=
      Measurable.of_eval fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
    rw [← hComp, ← Measure.map_map reindex.measurable hu,
      show (Measure.pi fun _ : I => realPair).map uncurry =
        Measure.pi (fun _ : Σ _ : I, Fin 2 => gaussianReal 0 1) from
        OV.MatrixModel.map_pi_sigmaUncurry (fun _ : I => fun _ : Fin 2 => gaussianReal 0 1)]
    exact (measurePreserving_piCongrLeft (fun _ : I × Bool => gaussianReal 0 1) e).map_eq
  have hRead : Measurable (fun A : CMatrix k n => fun p : I => A p.1 p.2) :=
    Measurable.of_eval fun _ => measurable_pi_apply _ |>.comp (measurable_pi_apply _)
  have hMeas : Measurable (complexCoordinates (k := k) (n := n)) := measurable_complexCoordinates
  rw [matrixGaussian, ← hsplit, Measure.map_map hMeas (Measurable.of_eval hm),
    Measure.map_map hRead (hMeas.comp (Measurable.of_eval hm))]
  have he : (fun A : CMatrix k n => fun p : I => A p.1 p.2) ∘ (complexCoordinates ∘ split) =
      fun x i => f (x i) := by
    funext x i
    simp [complexCoordinates, split, f, Complex.coe_orthonormalBasisOneI, Fin.sum_univ_two,
      finTwoEquiv]
    apply Complex.ext <;> simp
  rw [he, Measure.pi_map_pi (f := fun _ => f) (fun _ : I => hf.aemeasurable), hscalar]

private theorem matrixGaussian_map_sqrt_smul (k n : ℕ) (t : Time) :
    (matrixGaussian k n 1).map (fun A => Real.sqrt (t : ℝ) • A) = matrixGaussian k n t := by
  let ι := (Fin k × Fin n) × Bool
  let c := Real.sqrt (t : ℝ)
  have hc : (⟨c^2, sq_nonneg c⟩ : ℝ≥0) = t := NNReal.eq (Real.sq_sqrt t.coe_nonneg)
  have hs : (gaussianReal 0 1).map (c * ·) = gaussianReal 0 t := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    exact congrArg (gaussianReal 0) hc
  let g (z : ι → ℝ) (i : ι) := c * z i
  have hg : Measurable g := by fun_prop
  have hscale : (Measure.pi (fun _ : ι => gaussianReal 0 1)).map g =
      Measure.pi (fun _ : ι => gaussianReal 0 t) := by
    let _ (i : ι) : IsProbabilityMeasure ((gaussianReal 0 1).map (c * ·)) := hs ▸ inferInstance
    rw [Measure.pi_map_pi (f := fun _ => (c * ·)) (fun _ : ι => by fun_prop), hs]
  rw [matrixGaussian, matrixGaussian, ← hscale, Measure.map_map (by fun_prop) measurable_complexCoordinates,
    Measure.map_map measurable_complexCoordinates hg]
  congr 1
  funext z i j
  apply Complex.ext <;>
    simp [Function.comp_apply, complexCoordinates, Matrix.smul_apply, g, c]

/-- The new column of the receiving matrix Gaussian, in the Euclidean
coordinates used for the exact residual Gamma law. -/
theorem matrixGaussian_column_eq_scaled_stdGaussian (k : ℕ) (t : Time) :
    (matrixGaussian k 1 t).map (fun A => toLp 2 (fun i => A i 0)) =
      (stdGaussian (EuclideanSpace ℂ (Fin k))).map (fun v => Real.sqrt (t : ℝ) • v) := by
  let e : Fin k ≃ Fin k × Fin 1 :=
    { toFun := fun i => (i, 0)
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := fun x => Prod.ext rfl (Subsingleton.elim _ _) }
  let read (A : CMatrix k 1) (p : Fin k × Fin 1) := A p.1 p.2
  let choose (A : (Fin k × Fin 1) → ℂ) (i : Fin k) := A (e i)
  have hr : Measurable read :=
    Measurable.of_eval fun _ => measurable_pi_apply _ |>.comp (measurable_pi_apply _)
  have hc : Measurable choose := Measurable.of_eval fun _ => measurable_pi_apply _
  have hcol : (matrixGaussian k 1 1).map (fun A => toLp 2 (fun i => A i 0)) =
      stdGaussian (EuclideanSpace ℂ (Fin k)) := by
    change (matrixGaussian k 1 1).map ((toLp 2) ∘ choose ∘ read) = _
    rw [← Measure.map_map (WithLp.measurable_toLp 2 _) (hc.comp hr),
      ← Measure.map_map hc hr, matrixGaussian_map_entries_one]
    change (((Measure.pi fun _ : Fin k × Fin 1 => stdGaussian ℂ).map (fun f i => f (e i))).map
      (toLp 2)) = _
    rw [show (Measure.pi fun _ : Fin k × Fin 1 => stdGaussian ℂ).map (fun f i => f (e i)) =
      Measure.pi (fun _ : Fin k => stdGaussian ℂ) from
        (measurePreserving_piCongrLeft (fun _ : Fin k => stdGaussian ℂ) e.symm).map_eq,
      OV.MatrixModel.stdGaussian_complex_pi]
  have hm : Measurable (fun A : CMatrix k 1 => toLp 2 (fun i => A i 0)) :=
    (WithLp.measurable_toLp 2 _).comp (hc.comp hr)
  rw [← matrixGaussian_map_sqrt_smul, ← hcol, Measure.map_map hm (by fun_prop),
    Measure.map_map (by fun_prop) hm]
  congr 1

/-- The concrete Gaussian column has the residual Gamma law after
identifying the dimension of its orthogonal subspace by a real isometry. -/
theorem matrixGaussian_column_projected_norm_sq_gamma (k : ℕ)
    (S : Submodule ℝ (EuclideanSpace ℂ (Fin k))) (m : ℕ)
    (e : S ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (m+1))) {t : Time} (ht : 0 < t) :
    (matrixGaussian k 1 t).map (fun A => ‖S.starProjection (toLp 2 (fun i => A i 0))‖^2) =
      gammaMeasure (m+1) ((2*(t : ℝ))⁻¹) := by
  have hcol : Measurable (fun A : CMatrix k 1 => toLp 2 (fun i => A i 0)) :=
    (WithLp.measurable_toLp 2 _).comp <| Measurable.of_eval fun i =>
      (measurable_pi_apply 0).comp (measurable_pi_apply i)
  let read (A : CMatrix k 1) := toLp 2 (fun i => A i 0)
  let normSq (v : EuclideanSpace ℂ (Fin k)) := ‖S.starProjection v‖^2
  change (matrixGaussian k 1 t).map (normSq ∘ read) = _
  have hm : Measurable normSq := by fun_prop
  rw [← Measure.map_map hm hcol, matrixGaussian_column_eq_scaled_stdGaussian]
  exact scaled_stdGaussian_projected_norm_sq_gamma S m e (by exact_mod_cast ht)

end MatrixBMDrift
