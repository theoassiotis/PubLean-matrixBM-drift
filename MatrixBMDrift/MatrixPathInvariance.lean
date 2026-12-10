module

public import MatrixBMDrift.UnitaryGaussian
public import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Probability.ProductMeasure

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal

namespace MatrixBMDrift

noncomputable section

/-- Finite products of complex matrix Gaussians are the complex-coordinate
images of the corresponding flattened real Gaussian product. -/
theorem matrixGaussian_pi_map_complexCoordinates {ι : Type*} [Fintype ι]
    (k n : ℕ) (v : ι → Time) :
    (Measure.pi (fun a : ι × ((Fin k × Fin n) × Bool) => gaussianReal 0 (v a.1))).map
      (fun z i => complexCoordinates (fun a => z (i, a))) =
      Measure.pi (fun i => matrixGaussian k n (v i)) := by
  let F : (ι → ((Fin k × Fin n) × Bool) → ℝ) → ι → CMatrix k n :=
    fun z i => complexCoordinates (z i)
  have hF : Measurable F := Measurable.of_eval fun i =>
    measurable_complexCoordinates.comp (measurable_pi_apply i)
  have hc := Measure.infinitePi_map_curry
    (fun i (_ : (Fin k × Fin n) × Bool) => gaussianReal 0 (v i))
  simp only [Measure.infinitePi_eq_pi] at hc
  let _ (i : ι) : IsProbabilityMeasure
      ((Measure.pi (fun _ : (Fin k × Fin n) × Bool => gaussianReal 0 (v i))).map
        (@complexCoordinates k n)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_complexCoordinates.aemeasurable).mpr inferInstance
  calc
    _ = ((Measure.pi (fun a : ι × ((Fin k × Fin n) × Bool) => gaussianReal 0 (v a.1))).map
        (MeasurableEquiv.curry ι ((Fin k × Fin n) × Bool) ℝ)).map F := by
      rw [Measure.map_map hF (MeasurableEquiv.curry _ _ _).measurable]
      rfl
    _ = _ := by
      rw [hc, Measure.pi_map_pi (fun _ => measurable_complexCoordinates.aemeasurable)]
      rfl

/-- Ordered matrix Brownian increments have their joint product matrix-Gaussian law. -/
theorem IsComplexMatrixBrownian.hasLaw_increments
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} {P : Measure Ω}
    {B : Time → Ω → CMatrix k n} (h : IsComplexMatrixBrownian P B)
    {m : ℕ} (t : Fin (m + 1) → Time) (ht : Monotone t) :
    HasLaw (fun ω (i : Fin m) => B (t i.succ) ω - B (t i.castSucc) ω)
      (Measure.pi (fun i : Fin m => matrixGaussian k n (t i.succ - t i.castSucc))) P := by
  have hr := hasLaw_independentBrownian_increments
    (fun a t ω => realCoordinate (B t ω) a)
    (fun a => (h.2.2.1 a).toIsPreBrownianReal)
    (fun a t => (measurable_realCoordinate a).comp (h.2.1 t)) h.2.2.2 t ht
  let F : (Fin m × ((Fin k × Fin n) × Bool) → ℝ) → Fin m → CMatrix k n :=
    fun z i => complexCoordinates (fun a => z (i, a))
  have hF : Measurable F := by unfold F; fun_prop
  have hG : HasLaw F
      (Measure.pi (fun i : Fin m => matrixGaussian k n (t i.succ - t i.castSucc)))
      (Measure.pi (fun a : Fin m × ((Fin k × Fin n) × Bool) =>
        gaussianReal 0 (t a.1.succ - t a.1.castSucc))) :=
    ⟨hF.aemeasurable, matrixGaussian_pi_map_complexCoordinates k n
      (fun i : Fin m => t i.succ - t i.castSucc)⟩
  convert hG.comp hr using 1
  funext ω i
  ext p q
  apply Complex.ext <;> rfl

/-- Coordinatewise left and right unitary multiplication preserves any finite
product of centered matrix Gaussians. -/
theorem matrixGaussian_pi_map_unitary {ι : Type*} [Fintype ι] {k n : ℕ}
    (v : ι → Time) (U : Matrix.unitaryGroup (Fin k) ℂ) (V : Matrix.unitaryGroup (Fin n) ℂ) :
    (Measure.pi (fun i => matrixGaussian k n (v i))).map
      (fun z i => U.val * z i * V.val) = Measure.pi (fun i => matrixGaussian k n (v i)) := by
  have hA : Measurable (fun A : CMatrix k n => U.val * A * V.val) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  let _ (i : ι) : IsProbabilityMeasure (matrixGaussian k n (v i)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_complexCoordinates.aemeasurable).mpr inferInstance
  let _ (i : ι) : IsProbabilityMeasure
      ((matrixGaussian k n (v i)).map (fun A => U.val * A * V.val)) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr inferInstance
  rw [Measure.pi_map_pi (fun _ => hA.aemeasurable)]
  simp_rw [matrixGaussian_map_unitary]

/-- Fixed unitary multiplication preserves the joint law of matrix increments. -/
theorem IsComplexMatrixBrownian.map_increments_unitary
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} {P : Measure Ω}
    {B : Time → Ω → CMatrix k n} (h : IsComplexMatrixBrownian P B)
    {m : ℕ} (t : Fin (m + 1) → Time) (ht : Monotone t)
    (U : Matrix.unitaryGroup (Fin k) ℂ) (V : Matrix.unitaryGroup (Fin n) ℂ) :
    P.map (fun ω (i : Fin m) => U.val * (B (t i.succ) ω - B (t i.castSucc) ω) * V.val) =
      P.map (fun ω (i : Fin m) => B (t i.succ) ω - B (t i.castSucc) ω) := by
  have hΔm : Measurable (fun ω (i : Fin m) => B (t i.succ) ω - B (t i.castSucc) ω) :=
    Measurable.of_eval fun i => Measurable.of_eval_matrix _ fun p q =>
      ((h.2.1 _).eval_matrix).sub ((h.2.1 _).eval_matrix)
  have hAm : Measurable (fun z : Fin m → CMatrix k n => fun i => U.val * z i * V.val) := by
    apply Measurable.of_eval
    intro i
    exact (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable :
      Measurable (fun z : CMatrix k n => U.val * z * V.val)).comp (measurable_pi_apply i)
  calc
    _ = (P.map (fun ω (i : Fin m) => B (t i.succ) ω - B (t i.castSucc) ω)).map
        (fun z i => U.val * z i * V.val) := (Measure.map_map hAm hΔm).symm
    _ = _ := by
      rw [(h.hasLaw_increments t ht).map_eq,
        matrixGaussian_pi_map_unitary (fun i : Fin m => t i.succ - t i.castSucc) U V]

/-- Summing successive matrix increments reconstructs the observation grid. -/
def finiteMatrixCylinder {m k n : ℕ} (z : Fin m → CMatrix k n) : Fin m → CMatrix k n :=
  fun i => ∑ j ∈ Finset.Iic i, z j

@[fun_prop] theorem measurable_finiteMatrixCylinder {m k n : ℕ} :
    Measurable (@finiteMatrixCylinder m k n) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval_matrix
  intro p q
  simp only [finiteMatrixCylinder, Matrix.sum_apply]
  fun_prop

/-- Telescoping is valid directly in the matrix additive group. -/
theorem finiteMatrixCylinder_increments {m k n : ℕ} (q : Fin (m + 1) → CMatrix k n) :
    finiteMatrixCylinder (fun i => q i.succ - q i.castSucc) = fun i => q i.succ - q 0 := by
  funext i
  exact Fin.sum_Iic_sub i q

/-- The unitary action commutes with reconstruction from increments. -/
theorem finiteMatrixCylinder_unitary {m k n : ℕ} (z : Fin m → CMatrix k n)
    (U : Matrix.unitaryGroup (Fin k) ℂ) (V : Matrix.unitaryGroup (Fin n) ℂ) :
    finiteMatrixCylinder (fun i => U.val * z i * V.val) =
      fun i => U.val * finiteMatrixCylinder z i * V.val := by
  funext i
  simp only [finiteMatrixCylinder, Matrix.mul_sum, Matrix.sum_mul]

/-- Unitary invariance of every ordered finite observation grid starting at zero. -/
theorem IsComplexMatrixBrownian.map_cylinder_unitary
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} {P : Measure Ω}
    {B : Time → Ω → CMatrix k n} (h : IsComplexMatrixBrownian P B)
    {m : ℕ} (t : Fin (m + 1) → Time) (ht : Monotone t) (ht0 : t 0 = 0)
    (U : Matrix.unitaryGroup (Fin k) ℂ) (V : Matrix.unitaryGroup (Fin n) ℂ) :
    P.map (fun ω (i : Fin m) => U.val * B (t i.succ) ω * V.val) =
      P.map (fun ω (i : Fin m) => B (t i.succ) ω) := by
  let Δ : Ω → Fin m → CMatrix k n := fun ω i => B (t i.succ) ω - B (t i.castSucc) ω
  let A : (Fin m → CMatrix k n) → Fin m → CMatrix k n := fun z i => U.val * z i * V.val
  have hΔm : Measurable Δ :=
    Measurable.of_eval fun i => Measurable.of_eval_matrix _ fun p q =>
      ((h.2.1 _).eval_matrix).sub ((h.2.1 _).eval_matrix)
  have hAm : Measurable A := by
    apply Measurable.of_eval
    intro i
    exact (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable :
      Measurable (fun z : CMatrix k n => U.val * z * V.val)).comp (measurable_pi_apply i)
  have hpath : (fun ω => finiteMatrixCylinder (Δ ω)) =ᵐ[P]
      (fun ω (i : Fin m) => B (t i.succ) ω) := by
    filter_upwards [h.eval_zero_ae_eq_zero] with ω hω
    dsimp only [Δ]
    rw [finiteMatrixCylinder_increments (q := fun j => B (t j) ω), ht0, hω]
    simp only [sub_zero]
  have hpathA : (fun ω => finiteMatrixCylinder (A (Δ ω))) =ᵐ[P]
      (fun ω (i : Fin m) => U.val * B (t i.succ) ω * V.val) := by
    filter_upwards [hpath] with ω hω
    rw [finiteMatrixCylinder_unitary]
    exact congrArg A hω
  have hc := congrArg (fun μ : Measure (Fin m → CMatrix k n) =>
    μ.map finiteMatrixCylinder) (h.map_increments_unitary t ht U V)
  change (P.map (A ∘ Δ)).map finiteMatrixCylinder = (P.map Δ).map finiteMatrixCylinder at hc
  rw [Measure.map_map measurable_finiteMatrixCylinder (hAm.comp hΔm),
    Measure.map_map measurable_finiteMatrixCylinder hΔm] at hc
  exact (Measure.map_congr hpathA).symm.trans (hc.trans (Measure.map_congr hpath))

/-- The complete centered matrix Brownian path law on a finite horizon is
invariant under fixed left and right unitary multiplication. -/
theorem IsComplexMatrixBrownian.map_path_unitary
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} {P : Measure Ω}
    {B : Time → Ω → CMatrix k n} (h : IsComplexMatrixBrownian P B)
    (T : Time) (U : Matrix.unitaryGroup (Fin k) ℂ) (V : Matrix.unitaryGroup (Fin n) ℂ) :
    P.map (fun ω (s : Set.Iic T) => U.val * B s ω * V.val) =
      P.map (fun ω (s : Set.Iic T) => B s ω) := by
  classical
  let _ : IsProbabilityMeasure P := h.1
  let X : Ω → Set.Iic T → CMatrix k n := fun ω s => U.val * B s ω * V.val
  let Y : Ω → Set.Iic T → CMatrix k n := fun ω s => B s ω
  have hA : Measurable (fun A : CMatrix k n => U.val * A * V.val) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have hXm : Measurable X := Measurable.of_eval fun s => hA.comp (h.2.1 s)
  have hYm : Measurable Y := Measurable.of_eval fun s => h.2.1 s
  let ν : (I : Finset (Set.Iic T)) → Measure (I → CMatrix k n) :=
    fun I => P.map (fun ω => I.restrict (Y ω))
  have : ∀ I, IsFiniteMeasure (ν I) := fun I => inferInstanceAs
    (IsFiniteMeasure (P.map (fun ω => I.restrict (Y ω))))
  have hν : IsProjectiveLimit (P.map Y) ν := isProjectiveLimit_map hYm.aemeasurable
  apply IsProjectiveLimit.unique (P := ν) ?_ hν
  intro I
  rw [Measure.map_map (Finset.measurable_restrict I) hXm]
  let J : Finset Time := I.image (fun s : Set.Iic T => (s : Time))
  let grid : Fin (J.card + 1) → Time := Fin.cons 0 (J.orderEmbOfFin rfl)
  have hgrid : Monotone grid := by
    intro a b hab
    induction a using Fin.cases with
    | zero => simpa only [grid, Fin.cons_zero] using (show (0 : Time) ≤ grid b from zero_le)
    | succ a =>
      induction b using Fin.cases with
      | zero => exact False.elim (by simp at hab)
      | succ b =>
        simpa only [grid, Fin.cons_succ] using
          (J.orderEmbOfFin rfl).monotone (Fin.succ_le_succ_iff.mp hab)
  let pick : I → Fin J.card := fun s =>
    (J.orderIsoOfFin rfl).symm ⟨(s.val : Time), Finset.mem_image.mpr ⟨s.val, s.property, rfl⟩⟩
  have hpick (s : I) : grid (pick s).succ = s.val := by
    simp only [grid, Fin.cons_succ]
    change ((J.orderIsoOfFin rfl) ((J.orderIsoOfFin rfl).symm _) : Time) = _
    simp
  let G : (Fin J.card → CMatrix k n) → I → CMatrix k n := fun q s => q (pick s)
  have hG : Measurable G := by unfold G; fun_prop
  have hcm : Measurable (fun ω (i : Fin J.card) => U.val * B (grid i.succ) ω * V.val) :=
    Measurable.of_eval fun i => hA.comp (h.2.1 _)
  have hym : Measurable (fun ω (i : Fin J.card) => B (grid i.succ) ω) :=
    Measurable.of_eval fun i => h.2.1 _
  have hc := congrArg (fun μ : Measure (Fin J.card → CMatrix k n) => μ.map G)
    (h.map_cylinder_unitary grid hgrid (by simp [grid]) U V)
  rw [Measure.map_map hG hcm, Measure.map_map hG hym] at hc
  simpa only [G, hpick, ν, X, Y, Function.comp_def, Finset.restrict_def] using hc

end
end MatrixBMDrift
