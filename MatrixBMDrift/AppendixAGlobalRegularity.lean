module
public import MatrixBMDrift.AppendixAGeneratorWide
public import MatrixBMDrift.Section4GeneralScalarRegularity
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Joint interior regularity of the exact Appendix-A coefficients

This is the local coefficient prerequisite for Proposition A.1 of
arXiv:2107.05028v2, equation (50). It does not assert global nonexplosion or
construct a Brownian representation of the conditioned law.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology BigOperators
namespace MatrixBMDrift

/-- Rows whose coordinates lie in the supplied scalar state interval. -/
def appendixCoordinateDomain (D : DiffusionFamily) (n : ℕ) : Set (Row n) :=
  {x | ∀ i, x i ∈ D.interval}

/-- The actual regular domain of the singular drift, before any chamber restriction. -/
def appendixRegularDomain (D : DiffusionFamily) {n : ℕ} (rate : Row n) : Set (Row n) :=
  {x | x ∈ appendixCoordinateDomain D n ∧ determinantH D.eigenfunction rate x ≠ 0}

/-- The exact singular vector drift in equation (50). -/
def appendixSingularDrift (D : DiffusionFamily) {n : ℕ} (rate : Row n) (x : Row n) : Row n :=
  fun i => D.b (x i) + 2*D.a (x i)*appendixPartial (determinantH D.eigenfunction rate) i x /
    determinantH D.eigenfunction rate x

/-- The diagonal diffusion coefficient in equation (50). -/
def appendixDiffusionCoefficient (D : DiffusionFamily) {n : ℕ} (x : Row n) : Row n :=
  fun i => Real.sqrt (2*D.a (x i))

lemma isOpen_appendixCoordinateDomain (D : DiffusionFamily) (n : ℕ) :
    IsOpen (appendixCoordinateDomain D n) := by
  have h := isOpen_iInter_of_finite (fun i : Fin n =>
    D.isOpen_interval.preimage (continuous_apply i))
  convert h using 1
  ext x
  simp [appendixCoordinateDomain]

/-- Joint, rather than merely coordinatewise, smoothness of the eigenfunction determinant. -/
theorem determinantH_contDiffAt {n : ℕ} {s : WithTop ℕ∞}
    (ψ : ℝ → ℝ → ℝ) (rate x : Row n)
    (hψ : ∀ i j, ContDiffAt ℝ s (ψ (rate i)) (x j)) :
    ContDiffAt ℝ s (determinantH ψ rate) x := by
  change ContDiffAt ℝ s (fun y : Row n => determinantH ψ rate y) x
  simp only [determinantH, Matrix.det_apply', Matrix.of_apply]
  apply ContDiffAt.sum
  intro σ _
  exact contDiffAt_const.mul (contDiffAt_prod fun j _ =>
    (hψ (σ j) j).comp x (contDiffAt_apply ℝ (fun _ : Fin n => ℝ) j x))

theorem DiffusionFamily.IsAdmissible.appendix_determinant_contDiffOn
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ} (rate : Row n)
    (hr : ∀ i, 0 ≤ rate i) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (determinantH D.eigenfunction rate)
      (appendixCoordinateDomain D n) := by
  intro x hx
  apply (determinantH_contDiffAt D.eigenfunction rate x (fun i j => ?_)).contDiffWithinAt
  exact ((hD.2 _ (hr i)).eigenfunction_contDiffOn (hr i)).contDiffAt
    (D.isOpen_interval.mem_nhds (hx j))

lemma appendixPartial_eq_fderiv {n : ℕ} (H : Row n → ℝ) (x : Row n) (i : Fin n)
    (hH : DifferentiableAt ℝ H x) :
    appendixPartial H i x = (fderiv ℝ H x) (Pi.single i 1) := by
  have hd : HasFDerivAt H (fderiv ℝ H x) (Function.update x i (x i)) := by
    simpa only [Function.update_eq_self] using hH.hasFDerivAt
  exact (hd.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))).deriv

theorem DiffusionFamily.IsAdmissible.appendix_partial_contDiffOn
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ} (rate : Row n)
    (hr : ∀ i, 0 ≤ rate i) (i : Fin n) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (appendixPartial (determinantH D.eigenfunction rate) i) (appendixCoordinateDomain D n) := by
  have hH := hD.appendix_determinant_contDiffOn rate hr
  have hfd := hH.fderiv_of_isOpen (isOpen_appendixCoordinateDomain D n)
    (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  apply (hfd.clm_apply (contDiffOn_const (c := Pi.single i (1 : ℝ)))).congr
  intro x hx
  exact appendixPartial_eq_fderiv _ x i
    ((hH.contDiffAt ((isOpen_appendixCoordinateDomain D n).mem_nhds hx)).differentiableAt (by simp))

theorem DiffusionFamily.IsAdmissible.isOpen_appendixRegularDomain
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ} (rate : Row n)
    (hr : ∀ i, 0 ≤ rate i) : IsOpen (appendixRegularDomain D rate) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hcoord := (isOpen_appendixCoordinateDomain D n).mem_nhds hx.1
  have hH := ((hD.appendix_determinant_contDiffOn rate hr).contDiffAt hcoord).continuousAt
  have hne : {z : ℝ | z ≠ 0} ∈ 𝓝 (determinantH D.eigenfunction rate x) :=
    isOpen_compl_singleton.mem_nhds (by simpa using hx.2)
  filter_upwards [hcoord, hH.preimage_mem_nhds hne] with y hy hny
  exact ⟨hy, hny⟩

/-- Both literal equation-(50) vector coefficients are jointly smooth on the
entire regular open domain. In particular no extra regularity premise remains. -/
theorem DiffusionFamily.IsAdmissible.appendix_coefficients_contDiffOn
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ} (rate : Row n)
    (hr : ∀ i, 0 ≤ rate i) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (appendixSingularDrift D rate)
      (appendixRegularDomain D rate) ∧
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (@appendixDiffusionCoefficient D n)
      (appendixRegularDomain D rate) := by
  have hU := isOpen_appendixCoordinateDomain D n
  have hH := hD.appendix_determinant_contDiffOn rate hr
  constructor <;> intro x hx <;> apply ContDiffAt.contDiffWithinAt <;> apply contDiffAt_pi.mpr <;> intro i
  · have ha := (hD.1.2.1.contDiffAt (D.isOpen_interval.mem_nhds (hx.1 i))).comp x (contDiffAt_apply ℝ (fun _ : Fin n => ℝ) i x)
    have hb := (hD.1.2.2.1.contDiffAt (D.isOpen_interval.mem_nhds (hx.1 i))).comp x (contDiffAt_apply ℝ (fun _ : Fin n => ℝ) i x)
    have hpartial := (hD.appendix_partial_contDiffOn rate hr i).contDiffAt (hU.mem_nhds hx.1)
    exact hb.add (((contDiffAt_const.mul ha).mul hpartial).div (hH.contDiffAt (hU.mem_nhds hx.1)) hx.2)
  · have ha := (hD.1.2.1.contDiffAt (D.isOpen_interval.mem_nhds (hx.1 i))).comp x (contDiffAt_apply ℝ (fun _ : Fin n => ℝ) i x)
    exact (contDiffAt_const.mul ha).sqrt (mul_ne_zero (by norm_num) (hD.1.2.2.2 _ (hx.1 i)).ne')

/-- Actual local Lipschitz control of the coupled singular drift and diagonal
noise on a neighborhood of every regular interior point. -/
theorem DiffusionFamily.IsAdmissible.appendix_coefficients_locallyLipschitz
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ} (rate : Row n)
    (hr : ∀ i, 0 ≤ rate i) (x : Row n) (hx : x ∈ appendixRegularDomain D rate) :
    (∃ K, ∃ U ∈ 𝓝 x, LipschitzOnWith K (appendixSingularDrift D rate) U) ∧
    (∃ K, ∃ U ∈ 𝓝 x, LipschitzOnWith K (@appendixDiffusionCoefficient D n) U) := by
  have hopen := hD.isOpen_appendixRegularDomain rate hr
  have hcoeff := hD.appendix_coefficients_contDiffOn rate hr
  exact ⟨((hcoeff.1.contDiffAt (hopen.mem_nhds hx)).of_le (by simp)).exists_lipschitzOnWith,
    ((hcoeff.2.contDiffAt (hopen.mem_nhds hx)).of_le (by simp)).exists_lipschitzOnWith⟩

end MatrixBMDrift
