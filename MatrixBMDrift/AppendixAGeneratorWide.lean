module

public import MatrixBMDrift.AppendixAGenerator

/-! The two successive local gauge transformations in Appendix A:
the product of scalar eigenfunctions followed by determinant/product. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Matrix Filter Set
open scoped BigOperators Topology

namespace MatrixBMDrift

/-- Product of the coordinate eigenfunctions used for the scalar wide transforms. -/
def appendixProductWeight {n : ℕ} (ψ : ℝ → ℝ → ℝ) (rate x : Row n) : ℝ :=
  ∏ i, ψ (rate i) (x i)

/-- Sum of the actual scalar wide generators, with coordinate-dependent rates. -/
def appendixWideRowGenerator {n : ℕ} (a b : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ)
    (rate : Row n) (f : Row n → ℝ) (x : Row n) : ℝ :=
  ∑ i, diffusionGenerator a (wideDrift a b (ψ (rate i)))
    (fun z => f (Function.update x i z)) (x i)

/-- Ordinary diffusion generators commute with constant multiplication. -/
theorem diffusionGenerator_const_mul (a b f : ℝ → ℝ) (c x : ℝ) :
    diffusionGenerator a b (fun z => c*f z) x = c*diffusionGenerator a b f x := by
  simp only [diffusionGenerator, iteratedDeriv_const_mul_field, deriv_const_mul_field]
  ring

/-- The actual scalar eigenfunction transform has exactly `wideDrift`. -/
theorem diffusionGenerator_eigenfunction_product_local (a b ψ f : ℝ → ℝ)
    (eig x : ℝ) (hψx : ψ x ≠ 0) (hψ : ContDiffAt ℝ 2 ψ x) (hf : ContDiffAt ℝ 2 f x)
    (heig : diffusionGenerator a b ψ x = eig*ψ x) :
    diffusionGenerator a b (fun z => ψ z*f z) x =
      ψ x*(diffusionGenerator a (wideDrift a b ψ) f x + eig*f x) := by
  rw [diffusionGenerator_mul_local a b ψ f x hψ hf, heig]
  unfold diffusionGenerator wideDrift
  field_simp [hψx]
  ring

/-- Fixing all but one coordinate factors the product weight literally. -/
theorem appendixProductWeight_update {n : ℕ} (ψ : ℝ → ℝ → ℝ) (rate x : Row n)
    (i : Fin n) (z : ℝ) :
    appendixProductWeight ψ rate (Function.update x i z) =
      (∏ j ∈ Finset.univ.erase i, ψ (rate j) (x j))*ψ (rate i) z := by
  classical
  unfold appendixProductWeight
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  congr 1
  · apply Finset.prod_congr rfl
    intro j hj
    exact congrArg (ψ (rate j)) (Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _)
  · simp

/-- Product scalar gauges conjugate the ordinary generator to the sum of
the actual wide generators, with the exact sum-of-rates potential. -/
theorem appendixProductWeight_generator_local {n : ℕ} (a b : ℝ → ℝ)
    (ψ : ℝ → ℝ → ℝ) (rate x : Row n) (f : Row n → ℝ)
    (hψx : ∀ i, ψ (rate i) (x i) ≠ 0)
    (hψ : ∀ i, ContDiffAt ℝ 2 (ψ (rate i)) (x i))
    (hf : ∀ i, ContDiffAt ℝ 2 (fun z => f (Function.update x i z)) (x i))
    (hEigen : ∀ i, diffusionGenerator a b (ψ (rate i)) (x i) = rate i*ψ (rate i) (x i)) :
    appendixRowGenerator a b (fun y => appendixProductWeight ψ rate y*f y) x =
      appendixProductWeight ψ rate x *
        (appendixWideRowGenerator a b ψ rate f x + (∑ i, rate i)*f x) := by
  have hi (i : Fin n) :
      diffusionGenerator a b (fun z => appendixProductWeight ψ rate (Function.update x i z)*
        f (Function.update x i z)) (x i) = appendixProductWeight ψ rate x *
          (diffusionGenerator a (wideDrift a b (ψ (rate i)))
            (fun z => f (Function.update x i z)) (x i) + rate i*f x) := by
    let c := ∏ j ∈ Finset.univ.erase i, ψ (rate j) (x j)
    have he : (fun z => appendixProductWeight ψ rate (Function.update x i z)*
        f (Function.update x i z)) =
        (fun z => c*(ψ (rate i) z*f (Function.update x i z))) := by
      funext z
      rw [appendixProductWeight_update]
      dsimp [c]
      ring
    rw [he, diffusionGenerator_const_mul,
      diffusionGenerator_eigenfunction_product_local a b _ _ (rate i) (x i)
        (hψx i) (hψ i) (hf i) (hEigen i), Function.update_eq_self]
    have hc : c*ψ (rate i) (x i) = appendixProductWeight ψ rate x := by
      simpa only [Function.update_eq_self] using (appendixProductWeight_update ψ rate x i (x i)).symm
    rw [← mul_assoc, hc]
  unfold appendixRowGenerator appendixWideRowGenerator
  simp_rw [hi, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_mul]

/-- The local row expression depends only on the actual coordinate germs. -/
theorem appendixRowGenerator_congr_germs {n : ℕ} (a b : ℝ → ℝ) (F G : Row n → ℝ)
    (x : Row n)
    (h : ∀ i, (fun z => F (Function.update x i z)) =ᶠ[𝓝 (x i)]
      (fun z => G (Function.update x i z))) :
    appendixRowGenerator a b F x = appendixRowGenerator a b G x := by
  apply Finset.sum_congr rfl
  intro i _
  unfold diffusionGenerator
  rw [(h i).iteratedDeriv_eq 2, (h i).deriv_eq]

/-- The product-scalar gauge followed by the determinant/product gauge
is exactly the single determinant gauge. Only coordinate germs are used,
so no global nonvanishing or stochastic existence is silently required. -/
theorem appendixWideRowGenerator_ratio_conjugation_local {n : ℕ} (a b : ℝ → ℝ)
    (ψ : ℝ → ℝ → ℝ) (rate x : Row n) (H f : Row n → ℝ)
    (hψx : ∀ i, ψ (rate i) (x i) ≠ 0)
    (hψ : ∀ i, ContDiffAt ℝ 2 (ψ (rate i)) (x i))
    (hH : ∀ i, ContDiffAt ℝ 2 (fun z => H (Function.update x i z)) (x i))
    (hf : ∀ i, ContDiffAt ℝ 2 (fun z => f (Function.update x i z)) (x i))
    (hEigen : ∀ i, diffusionGenerator a b (ψ (rate i)) (x i) = rate i*ψ (rate i) (x i))
    (hHx : H x ≠ 0) :
    appendixWideRowGenerator a b ψ rate
      (fun y => (H y/appendixProductWeight ψ rate y)*f y) x /
        (H x/appendixProductWeight ψ rate x) =
      (appendixRowGenerator a b (fun y => H y*f y) x - (∑ i, rate i)*H x*f x)/H x := by
  let W := appendixProductWeight ψ rate
  let K := fun y => H y/W y
  have hWx : W x ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hψx i)
  have hW (i : Fin n) : ContDiffAt ℝ 2 (fun z => W (Function.update x i z)) (x i) := by
    change ContDiffAt ℝ 2 (fun z => appendixProductWeight ψ rate (Function.update x i z)) (x i)
    simp only [appendixProductWeight_update]
    exact contDiffAt_const.mul (hψ i)
  have hK (i : Fin n) : ContDiffAt ℝ 2 (fun z => K (Function.update x i z)) (x i) :=
    (hH i).div (hW i) (by simpa only [Function.update_eq_self] using hWx)
  have hN (i : Fin n) : ∀ᶠ z in 𝓝 (x i), W (Function.update x i z) ≠ 0 :=
    (hW i).continuousAt.eventually_ne (by simpa only [Function.update_eq_self] using hWx)
  have hGerm : appendixRowGenerator a b (fun y => W y*(K y*f y)) x =
      appendixRowGenerator a b (fun y => H y*f y) x := by
    apply appendixRowGenerator_congr_germs
    intro i
    filter_upwards [hN i] with z hz
    change W (Function.update x i z)*(H (Function.update x i z)/W (Function.update x i z)*
      f (Function.update x i z)) = H (Function.update x i z)*f (Function.update x i z)
    field_simp [hz]
  have hG := appendixProductWeight_generator_local a b ψ rate x (fun y => K y*f y)
    hψx hψ (fun i => (hK i).mul (hf i)) hEigen
  change appendixRowGenerator a b (fun y => W y*(K y*f y)) x =
    W x*(appendixWideRowGenerator a b ψ rate (fun y => K y*f y) x +
      (∑ i, rate i)*(K x*f x)) at hG
  rw [hGerm] at hG
  change appendixWideRowGenerator a b ψ rate (fun y => K y*f y) x / K x = _
  apply (div_eq_div_iff (div_ne_zero hHx hWx) hHx).mpr
  rw [hG]
  dsimp [K]
  field_simp [hWx]
  ring

/-- The first and second local gauge transformations in Appendix A
produce exactly equation (50)'s literal singular drift. -/
theorem DiffusionFamily.IsAdmissible.appendixA_wide_generator_formula
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ} (rate x : Row n)
    (hr : ∀ i, 0 ≤ rate i) (hx : ∀ i, x i ∈ D.interval)
    (hHx : determinantH D.eigenfunction rate x ≠ 0) (f : Row n → ℝ)
    (hf : ∀ i, ContDiffAt ℝ 2 (fun z => f (Function.update x i z)) (x i)) :
    appendixWideRowGenerator D.a D.b D.eigenfunction rate
      (fun y => (determinantH D.eigenfunction rate y /
        appendixProductWeight D.eigenfunction rate y)*f y) x /
        (determinantH D.eigenfunction rate x / appendixProductWeight D.eigenfunction rate x) =
      ∑ i, (D.a (x i)*appendixSecondPartial f i x +
        (D.b (x i)+2*D.a (x i)*appendixPartial (determinantH D.eigenfunction rate) i x /
          determinantH D.eigenfunction rate x)*appendixPartial f i x) := by
  have hψx (i : Fin n) : D.eigenfunction (rate i) (x i) ≠ 0 :=
    ((hD.2 _ (hr i)).2.2.1 _ (hx i)).ne'
  have hψ (i : Fin n) : ContDiffAt ℝ 2 (D.eigenfunction (rate i)) (x i) :=
    ((hD.2 _ (hr i)).eigenfunction_smooth_generator_on (hr i)
      D.isOpen_interval Subset.rfl).1.contDiffAt (D.isOpen_interval.mem_nhds (hx i))
  have hH (i : Fin n) : ContDiffAt ℝ 2
      (fun z => determinantH D.eigenfunction rate (Function.update x i z)) (x i) := by
    apply determinantH_coordinate_contDiffAt
    intro j
    exact ((hD.2 _ (hr j)).eigenfunction_smooth_generator_on (hr j)
      D.isOpen_interval Subset.rfl).1.contDiffAt (D.isOpen_interval.mem_nhds (hx i))
  have heig (i : Fin n) : diffusionGenerator D.a D.b (D.eigenfunction (rate i)) (x i) =
      rate i*D.eigenfunction (rate i) (x i) :=
    ((hD.2 _ (hr i)).eigenfunction_smooth_generator_on (hr i)
      D.isOpen_interval Subset.rfl).2 _ (hx i)
  exact (appendixWideRowGenerator_ratio_conjugation_local D.a D.b D.eigenfunction rate x
    _ f hψx hψ hH hf heig hHx).trans (hD.appendixA_generator_formula rate x hr hx hHx f hf)

/-- The determinant divided by the product of scalar eigenfunctions is
locally harmonic for the actual wide row generator. This is a differential
identity only; no local-martingale or global noncollision assertion is added. -/
theorem DiffusionFamily.IsAdmissible.appendixA_ratio_harmonic
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ} (rate x : Row n)
    (hr : ∀ i, 0 ≤ rate i) (hx : ∀ i, x i ∈ D.interval)
    (hHx : determinantH D.eigenfunction rate x ≠ 0) :
    appendixWideRowGenerator D.a D.b D.eigenfunction rate
      (fun y => determinantH D.eigenfunction rate y /
        appendixProductWeight D.eigenfunction rate y) x = 0 := by
  have h := hD.appendixA_wide_generator_formula rate x hr hx hHx (fun _ => 1)
    (fun _ => contDiffAt_const)
  have hzero : appendixWideRowGenerator D.a D.b D.eigenfunction rate
      (fun y => determinantH D.eigenfunction rate y /
        appendixProductWeight D.eigenfunction rate y) x /
      (determinantH D.eigenfunction rate x / appendixProductWeight D.eigenfunction rate x) = 0 := by
    simpa [appendixPartial, appendixSecondPartial, iteratedDeriv_const] using h
  have hprod : appendixProductWeight D.eigenfunction rate x ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => ((hD.2 _ (hr i)).2.2.1 _ (hx i)).ne')
  exact (div_eq_zero_iff.mp hzero).resolve_right (div_ne_zero hHx hprod)

end MatrixBMDrift
