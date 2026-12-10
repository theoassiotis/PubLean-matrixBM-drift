module

public import MatrixBMDrift.AppendixAGlobalConditionedComplexTensorGenerator
public import MatrixBMDrift.Section3CompactFellerScalar
public import InterlacingDiffusions.Analysis.ScalarLamperti
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Lamperti coordinates for the actual singular generator, retaining
the exact unit covariance coefficient in each characteristic test. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped BigOperators Topology

namespace MatrixBMDrift

/-- Normalized drift of coordinate `i` in the genuine Lamperti chart
based at the supplied deterministic starting point. -/
def appendixLampertiDrift {n : ℕ} (D : DiffusionFamily) (rate x y : Row n) (i : Fin n) : ℝ :=
  D.a (y i) * iteratedDeriv 2 (scalarLampertiPrimitive D.a (x i)) (y i) +
    appendixSingularDrift D rate y i * deriv (scalarLampertiPrimitive D.a (x i)) (y i)

/-- Characteristic test for a single physical coordinate. -/
def appendixLampertiExponential (a : ℝ → ℝ) (c θ : ℝ) (z : ℝ) : ℂ :=
  Complex.exp (((θ * scalarLampertiPrimitive a c z : ℝ) : ℂ) * Complex.I)

private theorem appendix_lampertiSlope_smooth {D : DiffusionFamily} (hD : D.IsAdmissible) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (scalarLampertiSlope D.a) D.interval := by
  have ha (z : ℝ) (hz : z ∈ D.interval) : 0 < 2*D.a z := mul_pos (by norm_num) (hD.1.2.2.2 z hz)
  exact (ContDiffOn.sqrt (contDiffOn_const.mul hD.1.2.1) fun z hz => (ha z hz).ne').inv
    (fun z hz => (Real.sqrt_pos.mpr (ha z hz)).ne')

theorem DiffusionFamily.IsAdmissible.appendix_lampertiPrimitive_smooth
    {D : DiffusionFamily} (hD : D.IsAdmissible) (c : ℝ) (hc : c ∈ D.interval) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (scalarLampertiPrimitive D.a c) D.interval := by
  apply (contDiffOn_infty_iff_deriv_of_isOpen D.isOpen_interval).mpr
  refine ⟨fun z hz => (hD.scalarRegularOn.hasDerivAt_lampertiPrimitive hc hz).differentiableAt.differentiableWithinAt,?_⟩
  exact (appendix_lampertiSlope_smooth hD).congr
    (fun z hz => (hD.scalarRegularOn.hasDerivAt_lampertiPrimitive hc hz).deriv)

theorem DiffusionFamily.IsAdmissible.appendix_lampertiExponential_smooth
    {D : DiffusionFamily} (hD : D.IsAdmissible) (c θ : ℝ) (hc : c ∈ D.interval) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (appendixLampertiExponential D.a c θ) D.interval := by
  unfold appendixLampertiExponential
  exact (((Complex.ofRealCLM.contDiff.comp_contDiffOn
    (contDiffOn_const.mul (hD.appendix_lampertiPrimitive_smooth c hc))).mul contDiffOn_const).cexp)

/-- The square of the exact Lamperti derivative cancels the generator's
local `a` coefficient with the factor one half. -/
theorem DiffusionFamily.IsAdmissible.appendix_lamperti_diffusion_square
    {D : DiffusionFamily} (hD : D.IsAdmissible) {c z : ℝ} (hc : c ∈ D.interval)
    (hz : z ∈ D.interval) : D.a z * (deriv (scalarLampertiPrimitive D.a c) z)^2 = 1/2 := by
  have h := hD.scalarRegularOn.lampertiPrimitive_normalizes_noise hc hz
  have ht := congrArg (fun v : ℝ => v^2) h
  rw [mul_pow,Real.sq_sqrt (show 0 ≤ 2*D.a z from mul_nonneg (by norm_num) (hD.1.2.2.2 z hz).le)] at ht
  nlinarith only [ht]

private theorem appendix_hasDerivAt_exp_real {k : ℝ → ℂ} {k' : ℂ} {z : ℝ}
    (hk : HasDerivAt k k' z) : HasDerivAt (fun z => Complex.exp (k z)) (Complex.exp (k z)*k') z := by
  have he := (Complex.hasStrictFDerivAt_exp_real (k z)).hasFDerivAt
  simpa [Function.comp_def, smul_eq_mul] using (he.comp z hk.hasFDerivAt).hasDerivAt

private theorem appendix_hasDerivAt_lampertiExponential {D : DiffusionFamily} (hD : D.IsAdmissible)
    {c z : ℝ} (θ : ℝ) (hc : c ∈ D.interval) (hz : z ∈ D.interval) :
    HasDerivAt (appendixLampertiExponential D.a c θ)
      (appendixLampertiExponential D.a c θ z *
        ((θ : ℂ) * Complex.ofReal (deriv (scalarLampertiPrimitive D.a c) z) * Complex.I)) z := by
  have hp : HasDerivAt (scalarLampertiPrimitive D.a c) (deriv (scalarLampertiPrimitive D.a c) z) z :=
    ((hD.appendix_lampertiPrimitive_smooth c hc).differentiableOn (by simp)).differentiableAt
      (D.isOpen_interval.mem_nhds hz) |>.hasDerivAt
  have hv := hp.ofReal_comp.const_mul (θ : ℂ) |>.mul_const Complex.I
  unfold appendixLampertiExponential
  simpa only [Complex.ofReal_mul] using appendix_hasDerivAt_exp_real hv

private theorem appendix_deriv2_lampertiExponential {D : DiffusionFamily} (hD : D.IsAdmissible)
    {c z : ℝ} (θ : ℝ) (hc : c ∈ D.interval) (hz : z ∈ D.interval) :
    iteratedDeriv 2 (appendixLampertiExponential D.a c θ) z =
      appendixLampertiExponential D.a c θ z *
        (((θ : ℂ) * Complex.ofReal (deriv (scalarLampertiPrimitive D.a c) z) * Complex.I)^2 +
          (θ : ℂ) * Complex.ofReal (iteratedDeriv 2 (scalarLampertiPrimitive D.a c) z) * Complex.I) := by
  let f := scalarLampertiPrimitive D.a c
  let E := appendixLampertiExponential D.a c θ
  let g (z : ℝ) := (θ : ℂ) * Complex.ofReal (deriv f z) * Complex.I
  have he : HasDerivAt E (E z*g z) z := appendix_hasDerivAt_lampertiExponential hD θ hc hz
  have hder : deriv E =ᶠ[𝓝 z] fun u => E u*g u := by
    filter_upwards [D.isOpen_interval.mem_nhds hz] with u hu
    exact (appendix_hasDerivAt_lampertiExponential hD θ hc hu).deriv
  have hf : HasDerivAt (deriv f) (deriv (deriv f) z) z :=
    (((hD.appendix_lampertiPrimitive_smooth c hc).deriv_of_isOpen D.isOpen_interval
      (m := 1) (by simp)).differentiableOn (by norm_num)).differentiableAt
      (D.isOpen_interval.mem_nhds hz) |>.hasDerivAt
  have hg : HasDerivAt g ((θ : ℂ) * Complex.ofReal (deriv (deriv f) z) * Complex.I) z :=
    hf.ofReal_comp.const_mul (θ : ℂ) |>.mul_const Complex.I
  rw [show (2 : ℕ) = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one,
    ((he.mul hg).congr_of_eventuallyEq hder).deriv]
  dsimp [g, f, E]
  simp only [show (2 : ℕ) = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_zero]
  ring

/-- Each factor of the characteristic tensor carries its exact
normalized quadratic coefficient and transformed singular drift. -/
theorem DiffusionFamily.IsAdmissible.appendix_lampertiExponential_generator
    {D : DiffusionFamily} (hD : D.IsAdmissible) {c z : ℝ} (θ b : ℝ)
    (hc : c ∈ D.interval) (hz : z ∈ D.interval) :
    (D.a z : ℂ) * iteratedDeriv 2 (appendixLampertiExponential D.a c θ) z +
      (b : ℂ) * deriv (appendixLampertiExponential D.a c θ) z =
      (-(θ^2/2 : ℝ) + ((θ * (D.a z * iteratedDeriv 2 (scalarLampertiPrimitive D.a c) z +
        b * deriv (scalarLampertiPrimitive D.a c) z) : ℝ) : ℂ) * Complex.I) *
        appendixLampertiExponential D.a c θ z := by
  rw [appendix_deriv2_lampertiExponential hD θ hc hz,
    (appendix_hasDerivAt_lampertiExponential hD θ hc hz).deriv]
  have hs : (D.a z : ℂ) * Complex.ofReal (deriv (scalarLampertiPrimitive D.a c) z)^2 = 1/2 := by
    simpa only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_ofNat,
      Complex.ofReal_one] using
      congrArg Complex.ofReal (hD.appendix_lamperti_diffusion_square hc hz)
  push_cast
  linear_combination -appendixLampertiExponential D.a c θ z * (θ : ℂ)^2 * hs +
    appendixLampertiExponential D.a c θ z * (D.a z : ℂ) * (θ : ℂ)^2 *
      Complex.ofReal (deriv (scalarLampertiPrimitive D.a c) z)^2 * Complex.I_sq

end MatrixBMDrift
