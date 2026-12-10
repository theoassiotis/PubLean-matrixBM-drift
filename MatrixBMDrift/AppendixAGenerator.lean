module

public import MatrixBMDrift.ConditionedSpectral
public import InterlacingDiffusions.Analysis.DeterminantPointwiseEigenfunction
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Appendix A, equation (50): the local determinant Doob generator.
These are classical differential identities on the nonvanishing set. They
do not assert stochastic existence, strong uniqueness, or noncollision. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Matrix Filter Set
open scoped BigOperators Topology

namespace MatrixBMDrift

/-- Literal derivative in one row coordinate, with all other coordinates fixed. -/
def appendixPartial {n : ℕ} (f : Row n → ℝ) (i : Fin n) (x : Row n) : ℝ :=
  deriv (fun z => f (Function.update x i z)) (x i)

/-- Literal second derivative in one row coordinate. -/
def appendixSecondPartial {n : ℕ} (f : Row n → ℝ) (i : Fin n) (x : Row n) : ℝ :=
  iteratedDeriv 2 (fun z => f (Function.update x i z)) (x i)

/-- The sum of the ordinary scalar diffusion generators. -/
def appendixRowGenerator {n : ℕ} (a b : ℝ → ℝ) (f : Row n → ℝ) (x : Row n) : ℝ :=
  ∑ i, diffusionGenerator a b (fun z => f (Function.update x i z)) (x i)

theorem diffusionGenerator_eq_scalarDiffusionGenerator (a b f : ℝ → ℝ) (x : ℝ) :
    diffusionGenerator a b f x = InterlacingDiffusions.scalarDiffusionGenerator a b f x := by
  simp only [diffusionGenerator, InterlacingDiffusions.scalarDiffusionGenerator,
    iteratedDeriv_succ, iteratedDeriv_zero]

theorem determinantH_eq_evaluationDeterminant {n : ℕ}
    (ψ : ℝ → ℝ → ℝ) (rate x : Row n) :
    determinantH ψ rate x = InterlacingDiffusions.evaluationDeterminant (fun i => ψ (rate i)) x := by
  unfold determinantH InterlacingDiffusions.evaluationDeterminant
  rw [← Matrix.det_transpose]
  rfl

/-- Determinant multilinearity turns scalar eigenfunctions into the exact
sum-of-rates eigenfunction of the ordinary row generator. The reused pinned
proof differentiates actual determinant rows and their scalar eigen-equations. -/
theorem appendixRowGenerator_determinantH_eigenfunction {n : ℕ}
    {I : Set ℝ} (hI : IsOpen I) (a b : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (rate : Row n)
    (hψ : ∀ i, ContDiffOn ℝ 2 (ψ (rate i)) I)
    (hEigen : ∀ i z, z ∈ I → diffusionGenerator a b (ψ (rate i)) z = rate i * ψ (rate i) z)
    (x : Row n) (hx : ∀ i, x i ∈ I) :
    appendixRowGenerator a b (determinantH ψ rate) x =
      (∑ i, rate i) * determinantH ψ rate x := by
  have h := InterlacingDiffusions.evaluationDeterminant_pointwise_eigenfunction hI
    (fun i => ψ (rate i)) rate hψ (fun i z hz => by
      rw [← diffusionGenerator_eq_scalarDiffusionGenerator]
      exact hEigen i z hz) x hx
  simpa only [appendixRowGenerator, diffusionGenerator_eq_scalarDiffusionGenerator,
    determinantH_eq_evaluationDeterminant] using h

/-- The Section 3 admissibility data discharge every scalar equation,
including rate zero, in the literal determinant eigenfunction identity. -/
theorem DiffusionFamily.IsAdmissible.appendix_determinant_eigenfunction
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ} (rate x : Row n)
    (hr : ∀ i, 0 ≤ rate i) (hx : ∀ i, x i ∈ D.interval) :
    appendixRowGenerator D.a D.b (determinantH D.eigenfunction rate) x =
      (∑ i, rate i) * determinantH D.eigenfunction rate x := by
  apply appendixRowGenerator_determinantH_eigenfunction D.isOpen_interval
  · exact fun i => ((hD.2 _ (hr i)).eigenfunction_smooth_generator_on (hr i)
      D.isOpen_interval Subset.rfl).1
  · exact fun i => ((hD.2 _ (hr i)).eigenfunction_smooth_generator_on (hr i)
      D.isOpen_interval Subset.rfl).2
  · exact hx

/-- The ordinary scalar generator product rule with its exact doubled
quadratic-variation term, requiring only local C² regularity. -/
theorem diffusionGenerator_mul_local (a b f g : ℝ → ℝ) (x : ℝ)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    diffusionGenerator a b (fun z => f z*g z) x =
      f x * diffusionGenerator a b g x + g x * diffusionGenerator a b f x +
        2*a x*deriv f x*deriv g x := by
  have h2 := iteratedDeriv_mul hf hg
  norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one] at h2
  unfold diffusionGenerator
  rw [show (fun z => f z*g z) = f*g from rfl, h2,
    deriv_mul (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))]
  ring

/-- The exact ordinary row-generator product rule in coordinate derivatives. -/
theorem appendixRowGenerator_mul_local {n : ℕ} (a b : ℝ → ℝ) (H f : Row n → ℝ) (x : Row n)
    (hH : ∀ i, ContDiffAt ℝ 2 (fun z => H (Function.update x i z)) (x i))
    (hf : ∀ i, ContDiffAt ℝ 2 (fun z => f (Function.update x i z)) (x i)) :
    appendixRowGenerator a b (fun y => H y*f y) x =
      H x*appendixRowGenerator a b f x + f x*appendixRowGenerator a b H x +
        ∑ i, 2*a (x i)*appendixPartial H i x*appendixPartial f i x := by
  have hi (i : Fin n) := diffusionGenerator_mul_local a b
    (fun z => H (Function.update x i z)) (fun z => f (Function.update x i z))
    (x i) (hH i) (hf i)
  simp only [Function.update_eq_self] at hi
  unfold appendixRowGenerator
  simp_rw [hi, Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

/-- The local Doob conjugation formula. Subtracting the actual eigenvalue
removes the zeroth-order term and leaves exactly `b+2a ∂H/H`. -/
theorem appendixRowGenerator_doob_local {n : ℕ} (a b : ℝ → ℝ)
    (H f : Row n → ℝ) (eig : ℝ) (x : Row n) (hHx : H x ≠ 0)
    (hH : ∀ i, ContDiffAt ℝ 2 (fun z => H (Function.update x i z)) (x i))
    (hf : ∀ i, ContDiffAt ℝ 2 (fun z => f (Function.update x i z)) (x i))
    (hEigen : appendixRowGenerator a b H x = eig*H x) :
    (appendixRowGenerator a b (fun y => H y*f y) x - eig*H x*f x) / H x =
      ∑ i, (a (x i)*appendixSecondPartial f i x +
        (b (x i)+2*a (x i)*appendixPartial H i x/H x)*appendixPartial f i x) := by
  apply (div_eq_iff hHx).mpr
  rw [appendixRowGenerator_mul_local a b H f x hH hf, hEigen, Finset.sum_mul]
  have hi (i : Fin n) :
      (a (x i)*appendixSecondPartial f i x +
        (b (x i)+2*a (x i)*appendixPartial H i x/H x)*appendixPartial f i x)*H x =
      H x*diffusionGenerator a b (fun z => f (Function.update x i z)) (x i) +
        2*a (x i)*appendixPartial H i x*appendixPartial f i x := by
    unfold diffusionGenerator appendixPartial appendixSecondPartial
    field_simp [hHx]
    ring
  simp_rw [hi, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold appendixRowGenerator
  ring

/-- Local scalar C² regularity gives the actual coordinate C² regularity
of the evaluation determinant by its finite permutation expansion. -/
theorem determinantH_coordinate_contDiffAt {n : ℕ}
    (ψ : ℝ → ℝ → ℝ) (rate x : Row n) (i : Fin n)
    (hψ : ∀ j, ContDiffAt ℝ 2 (ψ (rate j)) (x i)) :
    ContDiffAt ℝ 2 (fun z => determinantH ψ rate (Function.update x i z)) (x i) := by
  have he (j k : Fin n) : ContDiffAt ℝ 2
      (fun z => ψ (rate j) ((Function.update x i z) k)) (x i) := by
    by_cases hk : k = i
    · subst k
      simpa only [Function.update_self] using hψ j
    · simp only [Function.update_of_ne hk]
      exact contDiffAt_const
  simp only [determinantH, Matrix.det_apply', Matrix.of_apply]
  apply ContDiffAt.sum
  intro σ _
  exact contDiffAt_const.mul (contDiffAt_prod fun j _ => he (σ j) j)




theorem DiffusionFamily.IsAdmissible.appendixA_generator_formula
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ} (rate x : Row n)
    (hr : ∀ i, 0 ≤ rate i) (hx : ∀ i, x i ∈ D.interval)
    (hHx : determinantH D.eigenfunction rate x ≠ 0) (f : Row n → ℝ)
    (hf : ∀ i, ContDiffAt ℝ 2 (fun z => f (Function.update x i z)) (x i)) :
    (appendixRowGenerator D.a D.b (fun y => determinantH D.eigenfunction rate y*f y) x -
      (∑ i, rate i)*determinantH D.eigenfunction rate x*f x) /
        determinantH D.eigenfunction rate x =
      ∑ i, (D.a (x i)*appendixSecondPartial f i x +
        (D.b (x i)+2*D.a (x i)*appendixPartial (determinantH D.eigenfunction rate) i x /
          determinantH D.eigenfunction rate x)*appendixPartial f i x) := by
  apply appendixRowGenerator_doob_local D.a D.b _ f (∑ i, rate i) x hHx
  · intro i
    apply determinantH_coordinate_contDiffAt
    intro j
    exact (((hD.2 _ (hr j)).eigenfunction_smooth_generator_on (hr j)
      D.isOpen_interval Subset.rfl).1.contDiffAt (D.isOpen_interval.mem_nhds (hx i)))
  · exact hf
  · exact hD.appendix_determinant_eigenfunction rate x hr hx

end MatrixBMDrift
