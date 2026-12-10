module

public import MatrixBMDrift.GramSection
public import MatrixBMDrift.GramUnitaryOrbit
public import MatrixBMDrift.UnitaryGaussian
import Mathlib.Probability.Kernel.Composition.Prod

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal ENNReal

namespace MatrixBMDrift

private theorem gaussian_coordinate_add {ι : Type*} [Fintype ι] (s t : Time) :
    (Measure.pi (fun _ : ι => gaussianReal 0 s)).conv
      (Measure.pi (fun _ : ι => gaussianReal 0 t)) =
        Measure.pi (fun _ : ι => gaussianReal 0 (s + t)) := by
  let μ (_ : ι) := gaussianReal 0 s
  let ν (_ : ι) := gaussianReal 0 t
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι
  let addPair := fun (p : ℝ × ℝ) => p.1 + p.2
  have hadd : Measurable addPair := measurable_fst.add measurable_snd
  have hAdd : Measurable (fun p : (ι → ℝ) × (ι → ℝ) => p.1 + p.2) :=
    measurable_fst.add measurable_snd
  have heq := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι μ ν).map_eq
  change ((Measure.pi μ).prod (Measure.pi ν)).map
      (fun p : (ι → ℝ) × (ι → ℝ) => p.1 + p.2) = _
  rw [← heq, Measure.map_map hAdd e.measurable]
  change (Measure.pi fun i => (μ i).prod (ν i)).map
      (fun q i => addPair (q i)) = _
  have hnormal (i : ι) : ((μ i).prod (ν i)).map addPair =
      gaussianReal 0 (s + t) := by
    change (gaussianReal 0 s).conv (gaussianReal 0 t) = _
    rw [gaussianReal_conv_gaussianReal, zero_add]
  let (i : ι) : IsProbabilityMeasure (((μ i).prod (ν i)).map addPair) := by
    rw [hnormal i]
    infer_instance
  rw [Measure.pi_map_pi (fun _ => hadd.aemeasurable)]
  congr 1
  exact funext hnormal

/-- Independent Gaussian matrix increments add with their elapsed times. -/
theorem matrixGaussian_conv {k n : ℕ} (s t : Time) :
    (matrixGaussian k n s).conv (matrixGaussian k n t) = matrixGaussian k n (s + t) := by
  let f := @complexCoordinates k n
  let μ := Measure.pi (fun _ : (Fin k × Fin n) × Bool => gaussianReal 0 s)
  let ν := Measure.pi (fun _ : (Fin k × Fin n) × Bool => gaussianReal 0 t)
  have hf : Measurable f := measurable_complexCoordinates
  have ha : Measurable (fun p : CMatrix k n × CMatrix k n => p.1 + p.2) := measurable_add
  have hb : Measurable (fun p : (((Fin k × Fin n) × Bool) → ℝ) ×
      (((Fin k × Fin n) × Bool) → ℝ) => p.1 + p.2) := measurable_add
  change ((μ.map f).prod (ν.map f)).map (fun p : CMatrix k n × CMatrix k n => p.1 + p.2) = _
  rw [Measure.map_prod_map μ ν hf hf, Measure.map_map ha (hf.prodMap hf)]
  simp only [Function.comp_def, Prod.map_fst, Prod.map_snd]
  change (μ.prod ν).map (f ∘ fun p => p.1 + p.2) = _
  rw [← Measure.map_map hf hb]
  exact congrArg (fun ρ => ρ.map f) (gaussian_coordinate_add s t)

@[fun_prop] theorem continuous_gram {k n : ℕ} : Continuous (@gram k n) :=
  (continuous_id.matrix_conjTranspose.matrix_mul continuous_id).subtype_mk _

@[fun_prop] theorem measurable_gram {k n : ℕ} : Measurable (@gram k n) :=
  continuous_gram.measurable

private theorem measurable_gram_translate {k n : ℕ} (A : CMatrix k n) :
    Measurable (fun Z => gram (A + Z)) :=
  measurable_gram.comp (measurable_const.add measurable_id)

theorem gram_mul_unitary {k n : ℕ} (U : Matrix.unitaryGroup (Fin k) ℂ)
    (A : CMatrix k n) : gram (U.val * A) = gram A := by
  apply Subtype.ext
  have h : (U.val)ᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  change (U.val * A)ᴴ * (U.val * A) = Aᴴ * A
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U.val)ᴴ, h, Matrix.one_mul]

/-- The Gaussian Gram transition is independent of the representative of the
starting Gram matrix, including a rank-deficient starting point. -/
theorem map_gram_gaussian_eq_of_gram_eq {k n : ℕ} (t : Time)
    {A B : CMatrix k n} (hAB : gram A = gram B) :
    (matrixGaussian k n t).map (fun Z => gram (A + Z)) =
      (matrixGaussian k n t).map (fun Z => gram (B + Z)) := by
  have hval : Aᴴ * A = Bᴴ * B := congrArg Subtype.val hAB
  obtain ⟨U, hU⟩ := exists_unitaryGroup_mul_eq_of_gram_eq hval
  have hmap : (matrixGaussian k n t).map (fun Z => U.val * Z) = matrixGaussian k n t := by
    simpa using matrixGaussian_map_unitary t U (1 : Matrix.unitaryGroup (Fin n) ℂ)
  have htrans : Measurable (fun Z => gram (B + Z)) :=
    measurable_gram_translate B
  have hlin : Measurable (fun Z : CMatrix k n => U.val * Z) :=
    (continuous_const.matrix_mul continuous_id).measurable
  calc
    _ = (matrixGaussian k n t).map (fun Z => gram (B + U.val * Z)) := by
      congr 1
      funext Z
      rw [← hU, ← Matrix.mul_add, gram_mul_unitary]
    _ = ((matrixGaussian k n t).map (fun Z => U.val * Z)).map (fun Z => gram (B + Z)) :=
      (Measure.map_map htrans hlin).symm
    _ = _ := by rw [hmap]

/-- The Markov kernel of addition of an independent centered Gaussian matrix. -/
noncomputable def matrixGaussianStep (k n : ℕ) (t : Time) :
    Kernel (CMatrix k n) (CMatrix k n) :=
  (Kernel.id.prod (Kernel.const _ (matrixGaussian k n t))).map
    (fun p : CMatrix k n × CMatrix k n => p.1 + p.2)

instance matrixGaussianStep_isMarkov (k n : ℕ) (t : Time) :
    IsMarkovKernel (matrixGaussianStep k n t) :=
  Kernel.IsMarkovKernel.map _ measurable_add

theorem matrixGaussianStep_apply {k n : ℕ} (t : Time) (A : CMatrix k n) :
    matrixGaussianStep k n t A = (matrixGaussian k n t).map (fun Z => A + Z) := by
  have ha : Measurable (fun p : CMatrix k n × CMatrix k n => p.1 + p.2) := measurable_add
  rw [matrixGaussianStep, Kernel.map_apply _ ha,
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map ha measurable_prodMk_left]
  rfl

/-- The central Gram kernel on all positive-semidefinite states. -/
noncomputable def centralGramKernel {k n : ℕ} (hkn : n ≤ k) (t : Time) :
    Kernel (PSDMatrix n) (PSDMatrix n) :=
  ((matrixGaussianStep k n t).map gram).comap (gramSection hkn) (measurable_gramSection hkn)

instance centralGramKernel_isMarkov {k n : ℕ} (hkn : n ≤ k) (t : Time) :
    IsMarkovKernel (centralGramKernel hkn t) := by
  unfold centralGramKernel
  let _ := Kernel.IsMarkovKernel.map (matrixGaussianStep k n t) measurable_gram
  infer_instance

theorem centralGramKernel_apply {k n : ℕ} (hkn : n ≤ k) (t : Time) (A : CMatrix k n) :
    centralGramKernel hkn t (gram A) =
      (matrixGaussian k n t).map (fun Z => gram (A + Z)) := by
  have ha : Measurable (fun Z : CMatrix k n => gramSection hkn (gram A) + Z) :=
    measurable_const.add measurable_id
  rw [centralGramKernel, Kernel.comap_apply, Kernel.map_apply _ measurable_gram,
    matrixGaussianStep_apply, Measure.map_map measurable_gram ha]
  exact map_gram_gaussian_eq_of_gram_eq t (gram_gramSection hkn (gram A))

/-- The central Wishart semigroup as a pushforward of matrix Gaussian
translation. Its construction applies to every PSD starting state. -/
noncomputable def centralGramSemigroup {k n : ℕ} (hkn : n ≤ k) :
    MarkovSemigroup (PSDMatrix n) where
  kernel := centralGramKernel hkn
  isMarkov := centralGramKernel_isMarkov hkn
  zero := by
    ext X S hS
    obtain ⟨A, rfl⟩ : ∃ A : CMatrix k n, gram A = X :=
      ⟨gramSection hkn X, gram_gramSection hkn X⟩
    rw [centralGramKernel_apply, matrixGaussian_zero, Measure.map_dirac' (measurable_gram_translate A),
      add_zero, Kernel.id_apply]
  add s t := by
    classical
    ext X S hS
    obtain ⟨A, rfl⟩ : ∃ A : CMatrix k n, gram A = X :=
      ⟨gramSection hkn X, gram_gramSection hkn X⟩
    have hg (B : CMatrix k n) : Measurable (fun Z => gram (B + Z)) :=
      measurable_gram_translate B
    let f : CMatrix k n → ℝ≥0∞ := ((fun Z => gram (A + Z)) ⁻¹' S).indicator 1
    have hf : Measurable f := measurable_one.indicator (hg A hS)
    rw [centralGramKernel_apply, Kernel.comp_apply' _ _ _ hS, centralGramKernel_apply,
      lintegral_map (Kernel.measurable_coe _ hS) (hg A), Measure.map_apply (hg A) hS]
    calc
      _ = ∫⁻ z, f z ∂(matrixGaussian k n (s + t)) :=
        (lintegral_indicator_one (hg A hS)).symm
      _ = ∫⁻ z, ∫⁻ w, f (z + w) ∂(matrixGaussian k n t) ∂(matrixGaussian k n s) := by
        rw [← matrixGaussian_conv s t, Measure.lintegral_conv hf]
      _ = _ := by
        apply lintegral_congr
        intro z
        rw [centralGramKernel_apply, Measure.map_apply (hg (A + z)) hS,
          ← lintegral_indicator_one (hg (A + z) hS)]
        congr 1
        funext w
        change (if gram (A + (z + w)) ∈ S then (1 : ℝ≥0∞) else 0) =
          if gram ((A + z) + w) ∈ S then 1 else 0
        rw [add_assoc]

end MatrixBMDrift
