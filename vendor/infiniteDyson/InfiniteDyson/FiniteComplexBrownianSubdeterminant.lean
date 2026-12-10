module

public import InfiniteDyson.FiniteComplexBrownianDrift
public import InfiniteDyson.FiniteGaussianBiorthogonality
public import InfiniteDyson.FiniteBrownianGridDrift
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.HasLaw

/-! Unused complex Brownian columns in Corollary 4.6 of Assiotis–Li,
arXiv:2609.26386v1, lines 985–997. All Gaussian expectations below include
zero variance; no positive-time density representation is assumed. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Polynomial Finset Matrix Set
open scoped NNReal ENNReal BigOperators Polynomial Topology

namespace InfiniteDyson
noncomputable section

/-- The common real and imaginary exponential tilts cancel under a circular
Gaussian pair, including the degenerate zero-time law. -/
theorem integral_centered_complex_gaussian_exp_polynomial
    (v : ℝ≥0) (c : ℝ) (P : ℂ[X]) (a : ℂ) :
    (∫ q : ℝ × ℝ, Complex.exp (-(c : ℂ) * ((q.1 : ℂ) + Complex.I * (q.2 : ℂ))) *
      P.eval (a + (q.1 : ℂ) + Complex.I * (q.2 : ℂ))
      ∂(gaussianReal 0 v).prod (gaussianReal 0 v)) = P.eval a := by
  have hi : Integrable (fun q : ℝ × ℝ =>
      Complex.exp (-(c : ℂ) * ((q.1 : ℂ) + Complex.I * (q.2 : ℂ))) *
        P.eval (a + (q.1 : ℂ) + Complex.I * (q.2 : ℂ)))
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
    have hh := integrable_complex_tilt_polynomial_complex_gaussian_pair (P.comp (C a + X)) 0 v c
    convert hh using 1
    funext q
    simp only [sub_zero, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    congr 1
    congr 1
    ring
  let g : ℝ → ℂ := fun b => ∫ w : ℝ, P.eval (a + (b : ℂ) + c * v + Complex.I * (w : ℂ)) ∂gaussianReal 0 v
  have hg : AEStronglyMeasurable g (gaussianReal ((-c) * v) v) := by
    dsimp only [g]
    simp_rw [integral_polynomial_imaginary_gaussian]
    fun_prop
  have htilt := integral_real_gaussian_tilt v (-c) g hg
  have hmean : (∫ b : ℝ, ∫ w : ℝ,
      P.eval (a + (b : ℂ) + Complex.I * (w : ℂ)) ∂gaussianReal 0 v ∂gaussianReal 0 v) = P.eval a := by
    have hh := integral_polynomial_complex_gaussian_pair (P.comp (C a + X)) 0 v
    rw [integral_prod _ (integrable_polynomial_complex_gaussian_pair (P.comp (C a + X)) 0 v)] at hh
    simpa only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Complex.ofReal_zero, add_zero, add_assoc] using hh
  have hshift (b : ℝ) : g ((-c) * v + b) =
      ∫ w : ℝ, P.eval (a + (b : ℂ) + Complex.I * (w : ℂ)) ∂gaussianReal 0 v := by
    dsimp only [g]
    apply integral_congr_ae
    exact Eventually.of_forall (fun w => by
      apply congrArg P.eval
      push_cast
      ring)
  have hexp (b : ℝ) : Complex.exp (-(c : ℂ) * (b : ℂ)) = (Real.exp ((-c) * b) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hcancel : Complex.exp (-((c : ℂ) ^ 2 * v / 2)) *
      (Real.exp ((-c) ^ 2 * (v : ℝ) / 2) : ℂ) = 1 := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    have he : -((c : ℂ) ^ 2 * v / 2) + (((-c) ^ 2 * (v : ℝ) / 2 : ℝ) : ℂ) = 0 := by
      push_cast
      ring
    rw [he, Complex.exp_zero]
  rw [integral_prod _ hi]
  have hinner (b : ℝ) :
      (∫ w : ℝ, Complex.exp (-(c : ℂ) * ((b : ℂ) + Complex.I * (w : ℂ))) *
        P.eval (a + (b : ℂ) + Complex.I * (w : ℂ)) ∂gaussianReal 0 v) =
      Complex.exp (-((c : ℂ) ^ 2 * v / 2)) * ((Real.exp ((-c) * b) : ℂ) * g b) := by
    have he (w : ℝ) : Complex.exp (-(c : ℂ) * ((b : ℂ) + Complex.I * (w : ℂ))) =
        Complex.exp (-(c : ℂ) * (b : ℂ)) * Complex.exp (-Complex.I * (c : ℂ) * (w : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    simp_rw [he, mul_assoc]
    rw [integral_const_mul]
    have himag := integral_imaginary_gaussian_tilt v c P (a + (b : ℂ))
    simp only [mul_assoc] at himag
    rw [himag, hexp]
    dsimp only [g]
    ring
  simp_rw [hinner]
  rw [integral_const_mul, htilt]
  simp_rw [hshift]
  rw [hmean, ← mul_assoc, hcancel, one_mul]

/-- The exact exponential-Lagrange interpolation function in source (4.12). -/
def finiteDriftInterpolation {n : ℕ} (x : Fin n → ℝ) (c : ℝ) (i : Fin n) (z : ℂ) : ℂ :=
  Complex.exp (-(c : ℂ) * (z - (x i : ℂ))) *
    (Lagrange.basis univ (fun k => (x k : ℂ)) i).eval z

/-- Absolute integrability of the source interpolation function at a circular
Gaussian increment. -/
theorem integrable_finiteDriftInterpolation {n : ℕ} (x : Fin n → ℝ)
    (v : ℝ≥0) (c : ℝ) (i j : Fin n) :
    Integrable (fun q : ℝ × ℝ => finiteDriftInterpolation x c i
      ((x j : ℂ) + (q.1 : ℂ) + Complex.I * (q.2 : ℂ)))
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
  let P := Lagrange.basis univ (fun k => (x k : ℂ)) i
  have hi := integrable_complex_tilt_polynomial_complex_gaussian_pair
    (P.comp (C (x j : ℂ) + X)) 0 v c
  convert hi.const_mul (Complex.exp (-(c : ℂ) * ((x j : ℂ) - (x i : ℂ)))) using 1
  funext q
  simp only [finiteDriftInterpolation, sub_zero, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
  have he : -(c : ℂ) * ((x j : ℂ) + (q.1 : ℂ) + Complex.I * (q.2 : ℂ) - (x i : ℂ)) =
      -(c : ℂ) * ((x j : ℂ) - (x i : ℂ)) +
      -(c : ℂ) * ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) := by ring
  rw [he, Complex.exp_add]
  simp only [P, mul_assoc, add_assoc]

/-- The exact unused-column identity in Corollary 4.6, including time zero. -/
theorem integral_finiteDriftInterpolation {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) (v : ℝ≥0) (c : ℝ) (i j : Fin n) :
    (∫ q : ℝ × ℝ, finiteDriftInterpolation x c i
      ((x j : ℂ) + (q.1 : ℂ) + Complex.I * (q.2 : ℂ))
      ∂(gaussianReal 0 v).prod (gaussianReal 0 v)) = if i = j then 1 else 0 := by
  let P := Lagrange.basis univ (fun k => (x k : ℂ)) i
  have he (q : ℝ × ℝ) : finiteDriftInterpolation x c i
      ((x j : ℂ) + (q.1 : ℂ) + Complex.I * (q.2 : ℂ)) =
      Complex.exp (-(c : ℂ) * ((x j : ℂ) - (x i : ℂ))) *
        (Complex.exp (-(c : ℂ) * ((q.1 : ℂ) + Complex.I * (q.2 : ℂ))) *
          P.eval ((x j : ℂ) + (q.1 : ℂ) + Complex.I * (q.2 : ℂ))) := by
    dsimp only [finiteDriftInterpolation, P]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_centered_complex_gaussian_exp_polynomial]
  by_cases hij : i = j
  · subst j
    have hv := Lagrange.eval_basis_self
      (fun k hk l hl h => hx (Complex.ofReal_injective h)) (mem_univ i)
    simp [P, hv]
  · rw [show P.eval (x j : ℂ) = 0 from
      Lagrange.eval_basis_of_ne (v := fun k => (x k : ℂ)) hij (mem_univ j)]
    simp [hij]

/-- Transfer to actual independent terminal Gaussians rather than formal
Gaussian coordinates. -/
theorem integral_finiteDriftInterpolation_of_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B W : Ω → ℝ} {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (v : ℝ≥0) (c : ℝ) (i j : Fin n)
    (hB : HasLaw B (gaussianReal 0 v) μ) (hW : HasLaw W (gaussianReal 0 v) μ)
    (hBW : IndepFun B W μ) :
    (∫ ω, finiteDriftInterpolation x c i
      ((x j : ℂ) + (B ω : ℂ) + Complex.I * (W ω : ℂ)) ∂μ) =
        if i = j then 1 else 0 := by
  have hp := (indepFun_iff_hasLaw_prodMk_prod hB hW).mp hBW
  have hi := integrable_finiteDriftInterpolation x v c i j
  exact (hp.integral_comp hi.aestronglyMeasurable).trans
    (integral_finiteDriftInterpolation hx v c i j)

/-- Replacing unused columns by their coordinate vectors leaves exactly the
selected principal determinant. Simultaneous row and column permutation
introduces no sign. -/
theorem det_identity_unused_columns {n : ℕ} (S : Finset (Fin n))
    (M : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.of (fun i j => if j ∈ S then M i j else if i = j then 1 else 0)).det =
      (M.submatrix (fun i : {j : Fin n // j ∈ S} => (i : Fin n)) (fun j : {j : Fin n // j ∈ S} => (j : Fin n))).det := by
  classical
  let e := Equiv.sumCompl (fun j : Fin n => j ∈ S)
  let A : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of (fun i j => if j ∈ S then M i j else if i = j then 1 else 0)
  have hblock : A.submatrix e e = Matrix.fromBlocks
      (M.submatrix (fun i : {j : Fin n // j ∈ S} => (i : Fin n)) (fun j : {j : Fin n // j ∈ S} => (j : Fin n)))
      0 (M.submatrix (fun i : {j // j ∉ S} => (i : Fin n)) (fun j : {j : Fin n // j ∈ S} => (j : Fin n))) 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [A, e, j.property]
    · have hij : (i : Fin n) ≠ (j : Fin n) := by
        intro h
        exact j.property (h ▸ i.property)
      simp [A, e, j.property, hij]
    · simp [A, e, j.property]
    · simp [A, e, j.property, Matrix.one_apply, Subtype.ext_iff]
  change A.det = _
  rw [← Matrix.det_submatrix_equiv_self e A, hblock,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

/-- Integrating independent unused columns gives the selected principal
subdeterminant. Selected columns may contain arbitrary fixed entries. -/
theorem integral_det_unused_columns {E : Type*} [MeasurableSpace E]
    {n : ℕ} (μ : Fin n → Measure E) [∀ j, IsProbabilityMeasure (μ j)]
    (S : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) ℂ)
    (f : Fin n → Fin n → E → ℂ)
    (hf : ∀ i j, j ∉ S → Integrable (f i j) (μ j))
    (hme : ∀ i j, j ∉ S → (∫ z, f i j z ∂μ j) = if i = j then 1 else 0) :
    (∫ z : Fin n → E,
      (Matrix.of (fun i j => if j ∈ S then M i j else f i j (z j))).det ∂Measure.pi μ) =
      (M.submatrix (fun i : {j : Fin n // j ∈ S} => (i : Fin n)) (fun j : {j : Fin n // j ∈ S} => (j : Fin n))).det := by
  classical
  rw [integral_complex_det_columns_pi μ (fun i j z => if j ∈ S then M i j else f i j z)]
  · convert det_identity_unused_columns S M using 1
    congr 1
    ext i j
    by_cases hj : j ∈ S
    · simp [hj]
    · simp [hj, hme i j hj]
  · intro i j
    by_cases hj : j ∈ S
    · simpa only [hj, ite_true] using (integrable_const (M i j) : Integrable (fun _ : E => M i j) (μ j))
    · simpa only [hj, ite_false] using hf i j hj

/-- The same reduction with exactly the unused coordinates as integration
variables; no dummy selected variables occur in this formulation. -/
theorem integral_det_unused_columns_subtype {E : Type*} [MeasurableSpace E]
    {n : ℕ} (μ : Fin n → Measure E) [∀ j, IsProbabilityMeasure (μ j)]
    (S : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) ℂ)
    (f : Fin n → Fin n → E → ℂ)
    (hf : ∀ i j, j ∉ S → Integrable (f i j) (μ j))
    (hme : ∀ i j, j ∉ S → (∫ z, f i j z ∂μ j) = if i = j then 1 else 0) :
    (∫ z : {j : Fin n // j ∉ S} → E,
      (Matrix.of (fun i j => if hj : j ∈ S then M i j else f i j (z ⟨j, hj⟩))).det
      ∂Measure.pi (fun j : {j : Fin n // j ∉ S} => μ j)) =
      (M.submatrix (fun i : {j : Fin n // j ∈ S} => (i : Fin n)) (fun j : {j : Fin n // j ∈ S} => (j : Fin n))).det := by
  classical
  have hprod (σ : Equiv.Perm (Fin n)) (z : {j : Fin n // j ∉ S} → E) :
      (∏ j : Fin n, if hj : j ∈ S then M (σ j) j else f (σ j) j (z ⟨j, hj⟩)) =
      (∏ j : {j : Fin n // j ∈ S}, M (σ j) j) * (∏ j : {j : Fin n // j ∉ S}, f (σ j) j (z j)) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun j : Fin n => j ∈ S)]
    apply congrArg₂ (fun a b : ℂ => a * b)
    · apply Finset.prod_congr
      · ext j; simp
      · intro j hj
        simp only [j.property, dite_true]
    · apply Fintype.prod_congr
      intro j
      simp only [j.property, dite_false]
  have hi (σ : Equiv.Perm (Fin n)) : Integrable
      (fun z : {j : Fin n // j ∉ S} → E =>
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ((∏ j : {j : Fin n // j ∈ S}, M (σ j) j) * (∏ j : {j : Fin n // j ∉ S}, f (σ j) j (z j))))
      (Measure.pi (fun j : {j : Fin n // j ∉ S} => μ j)) := by
    exact ((Integrable.fintype_prod (fun j : {j : Fin n // j ∉ S} =>
      hf (σ j) j j.property)).const_mul _).const_mul _
  rw [← det_identity_unused_columns S M]
  simp_rw [Matrix.det_apply', Matrix.of_apply, hprod]
  rw [integral_finsetSum _ (fun σ _ => hi σ)]
  simp_rw [integral_const_mul, integral_fintype_prod_eq_prod]
  have hmean (σ : Equiv.Perm (Fin n)) (j : {j : Fin n // j ∉ S}) :=
    hme (σ j) j j.property
  simp_rw [hmean]
  congr 1
  funext σ
  congr 1
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun j : Fin n => j ∈ S)
    (fun j => if j ∈ S then M (σ j) j else if σ j = j then (1 : ℂ) else 0)]
  apply congrArg₂ (fun a b : ℂ => a * b)
  · apply Finset.prod_congr
    · ext j; simp
    · intro j hj
      simp only [j.property, ite_true]
  · apply Fintype.prod_congr
    intro j
    simp only [j.property, ite_false]

/-- A weight depending only on the selected real paths can be carried through
unused-column integration. The outer space may encode full selected paths and
the selected imaginary terminal values. -/
theorem integral_weight_mul_det_unused_columns
    {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    {n : ℕ} (ρ : Measure A) (μ : Fin n → Measure E)
    [∀ j, IsProbabilityMeasure (μ j)] (S : Finset (Fin n))
    (M : A → Matrix (Fin n) (Fin n) ℂ) (w : A → ℂ)
    (f : Fin n → Fin n → E → ℂ)
    (hf : ∀ i j, j ∉ S → Integrable (f i j) (μ j))
    (hme : ∀ i j, j ∉ S → (∫ z, f i j z ∂μ j) = if i = j then 1 else 0) :
    (∫ a, ∫ z : {j : Fin n // j ∉ S} → E,
      w a * (Matrix.of (fun i j => if hj : j ∈ S then M a i j else f i j (z ⟨j, hj⟩))).det
      ∂Measure.pi (fun j : {j : Fin n // j ∉ S} => μ j) ∂ρ) =
    ∫ a, w a * ((M a).submatrix (fun i : {j : Fin n // j ∈ S} => (i : Fin n)) (fun j : {j : Fin n // j ∈ S} => (j : Fin n))).det ∂ρ := by
  apply integral_congr_ae
  exact Eventually.of_forall (fun a => by
    dsimp only
    rw [integral_const_mul, integral_det_unused_columns_subtype μ S (M a) f hf hme])

/-- Full product-law version: any integrable weight depending only on selected
coordinates survives unchanged when unused columns are integrated out. -/
theorem integral_selected_weight_det_columns_pi
    {E : Type*} [MeasurableSpace E] {n : ℕ}
    (μ : Fin n → Measure E) [∀ j, IsProbabilityMeasure (μ j)]
    (S : Finset (Fin n)) (f : Fin n → Fin n → E → ℂ)
    (hf : ∀ i j, Integrable (f i j) (μ j))
    (hme : ∀ i j, (∫ z, f i j z ∂μ j) = if i = j then 1 else 0)
    (w : ({j : Fin n // j ∈ S} → E) → ℂ)
    (hw : Integrable (fun z : Fin n → E =>
      w (fun j : {j : Fin n // j ∈ S} => z j) * (Matrix.of (fun i j => f i j (z j))).det) (Measure.pi μ)) :
    (∫ z : Fin n → E,
      w (fun j : {j : Fin n // j ∈ S} => z j) * (Matrix.of (fun i j => f i j (z j))).det ∂Measure.pi μ) =
    ∫ a : {j : Fin n // j ∈ S} → E, w a * (Matrix.of (fun i j : {j : Fin n // j ∈ S} => f i j (a j))).det
      ∂Measure.pi (fun j : {j : Fin n // j ∈ S} => μ j) := by
  classical
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => E) (fun j => j ∈ S)
  have hpres : MeasurePreserving e.symm
      ((Measure.pi (fun j : {j : Fin n // j ∈ S} => μ j)).prod
        (Measure.pi (fun j : {j : Fin n // j ∉ S} => μ j))) (Measure.pi μ) := by
    convert (measurePreserving_piEquivPiSubtypeProd μ (fun j => j ∈ S)).symm using 1
    congr 1
    exact congrArg (fun h : Fintype {j : Fin n // j ∈ S} =>
      @Measure.pi {j : Fin n // j ∈ S} (fun _ => E) h (fun _ => inferInstance) (fun j => μ j))
      (Subsingleton.elim _ _)
  have hwi := hpres.integrable_comp_of_integrable hw
  dsimp only [Function.comp_def] at hwi
  rw [← hpres.integral_comp' (fun z : Fin n → E =>
    w (fun j : {j : Fin n // j ∈ S} => z j) * (Matrix.of (fun i j => f i j (z j))).det)]
  rw [integral_prod _ hwi]
  apply integral_congr_ae
  exact Eventually.of_forall (fun a => by
    dsimp only
    let M : Matrix (Fin n) (Fin n) ℂ :=
      fun i j => if hj : j ∈ S then f i j (a ⟨j, hj⟩) else 0
    have he (z : {j : Fin n // j ∉ S} → E) :
        w (fun j : {j : Fin n // j ∈ S} => e.symm (a, z) j) *
          (Matrix.of (fun i j => f i j (e.symm (a, z) j))).det =
        w a * (Matrix.of (fun i j => if hj : j ∈ S then M i j else f i j (z ⟨j, hj⟩))).det := by
      have ha : (fun j : {j : Fin n // j ∈ S} => e.symm (a, z) j) = a := by
        funext j
        simp [e, j.property]
      rw [ha]
      congr 2
      ext i j
      by_cases hj : j ∈ S
      · simp [e, M, hj]
      · simp [e, hj]
    change (∫ z, w (fun j : {j : Fin n // j ∈ S} => e.symm (a, z) j) *
      (Matrix.of (fun i j => f i j (e.symm (a, z) j))).det
      ∂Measure.pi (fun j : {j : Fin n // j ∉ S} => μ j)) = _
    simp_rw [he]
    rw [integral_const_mul, integral_det_unused_columns_subtype μ S M f
      (fun i j _ => hf i j) (fun i j _ => hme i j)]
    congr 2
    ext i j
    change (if hj : (j : Fin n) ∈ S then f i j (a ⟨j, hj⟩) else 0) = f i j (a j)
    simp only [j.property, dite_true])

/-- The joint law of finitely many entire coordinate paths, obtained directly
from the independence field of the supplied Brownian family. -/
theorem BrownianFamily.measurePreserving_path_vector
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration Time mΩ} {B : Particles Ω} (hB : BrownianFamily P F B)
    {ι : Type*} [Fintype ι] (ℓ : ι → ℤ) (hℓ : Function.Injective ℓ) :
    MeasurePreserving (fun ω i t => B (ℓ i) t ω) P
      (Measure.pi (fun i => P.map (fun ω t => B (ℓ i) t ω))) := by
  have hm (i : ι) : Measurable (fun ω t => B (ℓ i) t ω) := by
    apply measurable_pi_iff.mpr
    intro t
    exact (hB.stronglyAdapted (ℓ i) t).measurable.mono (F.le _) le_rfl
  apply HasLaw.measurePreserving
  · exact iIndepFun.hasLaw_pi (fun i => hasLaw_map (hm i).aemeasurable)
      (hB.2.1.precomp hℓ)
  · exact measurable_pi_iff.mpr hm

/-- Evaluation of an actual Brownian path law has its standard terminal
Gaussian law, including at time zero. -/
theorem BrownianFamily.measurePreserving_eval_pathLaw
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration Time mΩ} {B : Particles Ω} (hB : BrownianFamily P F B)
    (i : ℤ) (T : Time) :
    MeasurePreserving (fun p : Time → ℝ => p T)
      (P.map (fun ω t => B i t ω)) (gaussianReal 0 T) := by
  have hm : Measurable (fun ω t => B i t ω) := by
    apply measurable_pi_iff.mpr
    intro t
    exact (hB.stronglyAdapted i t).measurable.mono (F.le _) le_rfl
  refine ⟨measurable_pi_apply T, ?_⟩
  rw [Measure.map_map (measurable_pi_apply T) hm]
  exact (hB.1 i).1.toIsPreBrownianReal.hasLaw_eval T |>.map_eq

/-- On a product of two supplied Brownian spaces, entire real paths paired
with imaginary terminal values form independent columns. -/
theorem BrownianFamily.measurePreserving_path_terminal_columns
    {Ω Ψ : Type*} [mΩ : MeasurableSpace Ω] [mΨ : MeasurableSpace Ψ]
    {P : Measure Ω} {Q : Measure Ψ}
    {F : Filtration Time mΩ} {H : Filtration Time mΨ} {B : Particles Ω} {W : Particles Ψ}
    (hB : BrownianFamily P F B) (hW : BrownianFamily Q H W)
    {ι : Type*} [Fintype ι] (ℓ κ : ι → ℤ)
    (hℓ : Function.Injective ℓ) (hκ : Function.Injective κ) (T : Time) :
    MeasurePreserving (fun p : Ω × Ψ => fun i => ((fun t => B (ℓ i) t p.1), W (κ i) T p.2))
      (P.prod Q)
      (Measure.pi (fun i => (P.map (fun ω t => B (ℓ i) t ω)).prod (gaussianReal 0 T))) := by
  have hprobP : IsProbabilityMeasure P :=
    ((hB.1 0).1.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have hprobQ : IsProbabilityMeasure Q :=
    ((hW.1 0).1.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have hi : MeasurePreserving (fun ψ i => W (κ i) T ψ) Q
      (Measure.pi (fun _ : ι => gaussianReal 0 T)) := by
    apply HasLaw.measurePreserving
    · exact iIndepFun.hasLaw_pi (fun i => (hW.1 (κ i)).1.toIsPreBrownianReal.hasLaw_eval T)
        ((hW.2.1.precomp hκ).comp (fun _ f => f T) (by intro i; fun_prop))
    · apply measurable_pi_iff.mpr
      intro i
      exact (hW.stronglyAdapted (κ i) T).measurable.mono (H.le _) le_rfl
  exact (measurePreserving_arrowProdEquivProdArrow (Time → ℝ) ℝ ι
    (fun i => P.map (fun ω t => B (ℓ i) t ω)) (fun _ => gaussianReal 0 T)).symm.comp
      ((hB.measurePreserving_path_vector ℓ hℓ).prod hi)

/-- Independent-column integrability for an arbitrary finite index type,
in particular a selected subtype of the original labels. -/
theorem integrable_complex_det_columns_pi_fintype
    {E ι : Type*} [MeasurableSpace E] [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure E) [∀ j, SigmaFinite (μ j)]
    (f : ι → ι → E → ℂ) (hf : ∀ i j, Integrable (f i j) (μ j)) :
    Integrable (fun z : ι → E => (Matrix.of (fun i j => f i j (z j))).det) (Measure.pi μ) := by
  simp_rw [Matrix.det_apply', Matrix.of_apply]
  apply integrable_finsetSum
  intro σ hσ
  exact (Integrable.fintype_prod (fun j => hf (σ j) j)).const_mul _

/-- Absolute integrability of a weighted interpolation determinant on actual
Brownian carriers. The row map permits the selected principal submatrix as
well as the full determinant. -/
theorem BrownianFamily.integrable_finiteDriftInterpolation_det
    {Ω Ψ : Type*} [mΩ : MeasurableSpace Ω] [mΨ : MeasurableSpace Ψ]
    {P : Measure Ω} {Q : Measure Ψ}
    {F : Filtration Time mΩ} {H : Filtration Time mΨ} {B : Particles Ω} {W : Particles Ψ}
    (hB : BrownianFamily P F B) (hW : BrownianFamily Q H W)
    {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℓ κ : ι → ℤ) (hℓ : Function.Injective ℓ) (hκ : Function.Injective κ)
    (x : Fin n → ℝ) (r : ι → Fin n) (T : Time) (c : ℝ)
    (G : (ι → Time → ℝ) → ℂ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ a, ‖G a‖ ≤ C) :
    Integrable (fun p : Ω × Ψ =>
      G (fun j t => x (r j) + B (ℓ j) t p.1) *
        (Matrix.of (fun i j : ι => finiteDriftInterpolation x c (r i)
          (((x (r j) + B (ℓ j) T p.1 : ℝ) : ℂ) + Complex.I * (W (κ j) T p.2 : ℂ)))).det) (P.prod Q) := by
  have hprobP : IsProbabilityMeasure P :=
    ((hB.1 0).1.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  let μ : ι → Measure ((Time → ℝ) × ℝ) := fun j =>
    (P.map (fun ω t => B (ℓ j) t ω)).prod (gaussianReal 0 T)
  let f : ι → ι → ((Time → ℝ) × ℝ) → ℂ := fun i j q =>
    finiteDriftInterpolation x c (r i) ((x (r j) : ℂ) + (q.1 T : ℂ) + Complex.I * (q.2 : ℂ))
  have (j : ι) : IsProbabilityMeasure (μ j) := by dsimp only [μ]; infer_instance
  have hf (i j : ι) : Integrable (f i j) (μ j) :=
    ((hB.measurePreserving_eval_pathLaw (ℓ j) T).prod
      (MeasurePreserving.id (gaussianReal 0 T))).integrable_comp_of_integrable
        (integrable_finiteDriftInterpolation x T c (r i) (r j))
  have hm : Measurable (fun z : ι → ((Time → ℝ) × ℝ) => G (fun j t => x (r j) + (z j).1 t)) := by
    apply hG.comp
    apply measurable_pi_iff.mpr
    intro j
    apply measurable_pi_iff.mpr
    intro t
    exact measurable_const.add ((measurable_pi_apply t).comp
      (measurable_fst.comp (measurable_pi_apply j)))
  have hi := (integrable_complex_det_columns_pi_fintype μ f hf).bdd_mul hm.aestronglyMeasurable
    (Eventually.of_forall fun z => hC (fun j t => x (r j) + (z j).1 t))
  have hh := (hB.measurePreserving_path_terminal_columns hW ℓ κ hℓ hκ T).integrable_comp_of_integrable hi
  simpa only [Function.comp_def, f, Complex.ofReal_add, add_assoc] using hh

/-- Corollary 4.6's unused-column reduction on actual supplied independent
real and imaginary Brownian spaces. The bounded measurable weight sees only
the selected real paths, while the retained determinant is their principal
submatrix. No strict positivity of the terminal time is needed. -/
theorem BrownianFamily.integral_finiteDriftInterpolation_subdeterminant
    {Ω Ψ : Type*} [mΩ : MeasurableSpace Ω] [mΨ : MeasurableSpace Ψ]
    {P : Measure Ω} {Q : Measure Ψ}
    {F : Filtration Time mΩ} {H : Filtration Time mΨ} {B : Particles Ω} {W : Particles Ψ}
    (hB : BrownianFamily P F B) (hW : BrownianFamily Q H W)
    {n : ℕ} (ℓ κ : Fin n → ℤ) (hℓ : Function.Injective ℓ) (hκ : Function.Injective κ)
    {x : Fin n → ℝ} (hx : Function.Injective x) (T : Time) (c : ℝ)
    (S : Finset (Fin n))
    (G : ({j : Fin n // j ∈ S} → Time → ℝ) → ℂ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ a, ‖G a‖ ≤ C) :
    (∫ p : Ω × Ψ,
      G (fun j t => x j + B (ℓ j) t p.1) *
        (Matrix.of (fun i j : Fin n => finiteDriftInterpolation x c i
          (((x j + B (ℓ j) T p.1 : ℝ) : ℂ) + Complex.I * (W (κ j) T p.2 : ℂ)))).det ∂P.prod Q) =
    ∫ p : Ω × Ψ,
      G (fun j t => x j + B (ℓ j) t p.1) *
        (Matrix.of (fun i j : {j : Fin n // j ∈ S} => finiteDriftInterpolation x c i
          (((x j + B (ℓ j) T p.1 : ℝ) : ℂ) + Complex.I * (W (κ j) T p.2 : ℂ)))).det ∂P.prod Q := by
  classical
  have hprobP : IsProbabilityMeasure P :=
    ((hB.1 0).1.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have hprobQ : IsProbabilityMeasure Q :=
    ((hW.1 0).1.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  let μ : Fin n → Measure ((Time → ℝ) × ℝ) := fun j =>
    (P.map (fun ω t => B (ℓ j) t ω)).prod (gaussianReal 0 T)
  let f : Fin n → Fin n → ((Time → ℝ) × ℝ) → ℂ := fun i j q =>
    finiteDriftInterpolation x c i ((x j : ℂ) + (q.1 T : ℂ) + Complex.I * (q.2 : ℂ))
  let w : ({j : Fin n // j ∈ S} → ((Time → ℝ) × ℝ)) → ℂ :=
    fun a => G (fun j t => x j + (a j).1 t)
  have (j : Fin n) : IsProbabilityMeasure (μ j) := by dsimp only [μ]; infer_instance
  have hf (i j : Fin n) : Integrable (f i j) (μ j) := by
    exact ((hB.measurePreserving_eval_pathLaw (ℓ j) T).prod
      (MeasurePreserving.id (gaussianReal 0 T))).integrable_comp_of_integrable
        (integrable_finiteDriftInterpolation x T c i j)
  have hme (i j : Fin n) : (∫ q, f i j q ∂μ j) = if i = j then 1 else 0 := by
    exact (((hB.measurePreserving_eval_pathLaw (ℓ j) T).prod
      (MeasurePreserving.id (gaussianReal 0 T))).hasLaw.integral_comp
        (integrable_finiteDriftInterpolation x T c i j).aestronglyMeasurable).trans
      (integral_finiteDriftInterpolation hx T c i j)
  have hwmeas : Measurable w := by
    apply hG.comp
    apply measurable_pi_iff.mpr
    intro j
    apply measurable_pi_iff.mpr
    intro t
    exact measurable_const.add ((measurable_pi_apply t).comp
      (measurable_fst.comp (measurable_pi_apply j)))
  have hwhole := (integrable_complex_det_columns_pi μ f hf).bdd_mul
    (hwmeas.comp (measurable_pi_iff.mpr (fun j => measurable_pi_apply (j : Fin n)))).aestronglyMeasurable
    (Eventually.of_forall fun z => hC (fun j t => x j + (z j).1 t))
  have hselected := (integrable_complex_det_columns_pi_fintype
      (fun j : {j : Fin n // j ∈ S} => μ j)
      (fun i j : {j : Fin n // j ∈ S} => f i j)
      (fun i j => hf i j)).bdd_mul hwmeas.aestronglyMeasurable
      (Eventually.of_forall fun a => hC (fun j t => x j + (a j).1 t))
  have hpres := hB.measurePreserving_path_terminal_columns hW ℓ κ hℓ hκ T
  have hpresS := hB.measurePreserving_path_terminal_columns hW
    (fun j : {j : Fin n // j ∈ S} => ℓ j) (fun j : {j : Fin n // j ∈ S} => κ j)
    (hℓ.comp Subtype.val_injective) (hκ.comp Subtype.val_injective) T
  have hleft := hpres.hasLaw.integral_comp hwhole.aestronglyMeasurable
  have hright := hpresS.hasLaw.integral_comp hselected.aestronglyMeasurable
  have hred := integral_selected_weight_det_columns_pi μ S f hf hme w hwhole
  simpa only [Function.comp_def, μ, f, w, Complex.ofReal_add, add_assoc] using
    hleft.trans (hred.trans hright.symm)

end
end InfiniteDyson
