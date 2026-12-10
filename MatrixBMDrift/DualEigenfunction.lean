module

public import MatrixBMDrift.FellerCompatibility
import MatrixBMDrift.ConditionedSpectral
public import MatrixBMDrift.TwoLevel

/-!
# The scalar dual eigenfunctions in Section 4

The ratio flux satisfies the adjoint generator equation in the interior.
The entrance zero-flux result supplies its zero boundary value. The
transition-semigroup eigenrelation still needs the killed boundary law.
-/

@[expose] public section

open Filter MeasureTheory Set
open InterlacingDiffusions
open scoped Topology BigOperators

namespace MatrixBMDrift

/-- The positive-sign version of the ratio flux appearing in the dual
determinant. -/
noncomputable def dualEigenfunction (a b u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  -eigenfunctionRatioFlux a b u v x

/-- The paper's exact scalar differential equation for the dual member of
an adjacent pair. The speed derivative is taken from the pinned scalar
diffusion theory with its normalization converted at the base point. -/
theorem diffusionGenerator_dualEigenfunction {D : DiffusionFamily}
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    {rate θ x : ℝ} (hr : 0 ≤ rate) (hθ : 0 ≤ θ)
    (hrD : D.IsAdmissibleAt rate) (hθD : D.IsAdmissibleAt θ) (hx : 0 < x) :
    diffusionGenerator D.a (fun z => deriv D.a z -
      wideDrift D.a D.b (D.eigenfunction θ) z)
      (dualEigenfunction D.a D.b (D.eigenfunction rate) (D.eigenfunction θ)) x =
      (rate - θ) * dualEigenfunction D.a D.b (D.eigenfunction rate) (D.eigenfunction θ) x := by
  let a := D.a
  let u := D.eigenfunction rate
  let v := D.eigenfunction θ
  let b := wideDrift a D.b v
  let m := speedDensity a b
  let q := fun z => u z / v z
  let w := dualEigenfunction a D.b u v
  have R : ScalarDiffusionRegularOn a b (Ioi 0) :=
    hcoef.wideDrift_regularOn hθD hθ hI
  obtain ⟨hu, huL⟩ := hrD.eigenfunction_smooth_generator_on hr isOpen_Ioi hI.ge
  obtain ⟨hv, hvL⟩ := hθD.eigenfunction_smooth_generator_on hθ isOpen_Ioi hI.ge
  have hapos (z : ℝ) (hz : z ∈ Ioi (0 : ℝ)) : 0 < a z := R.positive z hz
  have ha0 (z : ℝ) (hz : z ∈ Ioi (0 : ℝ)) : a z ≠ 0 := (hapos z hz).ne'
  have hv0 (z : ℝ) (hz : z ∈ Ioi (0 : ℝ)) : v z ≠ 0 :=
    (hθD.2.2.1 z (hI ▸ hz)).ne'
  have hq : ContDiffOn ℝ 2 q (Ioi 0) := hu.div hv hv0
  have hqD : DifferentiableAt ℝ q x :=
    (hq.differentiableOn (by norm_num) x hx).differentiableAt (Ioi_mem_nhds hx)
  have hflux (z : ℝ) (hz : z ∈ Ioi (0 : ℝ)) :
      HasDerivAt w ((θ-rate) * (q z * m z)) z := by
    have hh := (hasDerivAt_eigenfunctionRatioFlux isOpen_Ioi ordConnected_Ioi
      (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one) R.diffusion.continuousOn
      (hI ▸ hcoef.2.2.1.continuousOn) ha0 hu hv hv0 hz (huL z hz) (hvL z hz)).neg
    convert hh using 1
    · rfl
    change (θ-rate) * (q z * m z) = -((rate-θ) * q z * m z)
    ring
  have hm : HasDerivAt m (-((deriv a x - b x) / a x) * m x) x := by
    simpa only [scalarSpeedDensity_one_one, m] using
      R.hasDerivAt_speedDensity (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one) hx zero_lt_one
  have hfirst : deriv w =ᶠ[𝓝 x] (fun z => (θ-rate) * (q z * m z)) := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    exact (hflux z hz).deriv
  have hsecond := ((hqD.hasDerivAt.fun_mul hm).const_mul (θ-rate)).deriv
  change diffusionGenerator a (fun z => deriv a z - b z) w x = _
  simp only [diffusionGenerator, iteratedDeriv_succ, iteratedDeriv_zero]
  rw [hfirst.eq_of_nhds, hfirst.deriv_eq, hsecond]
  change _ = (rate-θ) * (-(deriv q x / scaleDensity a b x))
  simp only [m, speedDensity]
  field_simp [ha0 x hx, scaleDensity_ne_zero a b x]
  ring

/-- The normalized dual eigenfunction vanishes at the absorbing left
boundary. The entrance hypothesis belongs to the original primal diffusion. -/
theorem tendsto_dualEigenfunction_zero {D : DiffusionFamily}
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {rate θ : ℝ} (hr : 0 ≤ rate) (hθ : 0 ≤ θ)
    (hrD : D.IsAdmissibleAt rate) (hθD : D.IsAdmissibleAt θ) :
    Tendsto (dualEigenfunction D.a D.b (D.eigenfunction rate) (D.eigenfunction θ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨hu, huL⟩ := hrD.eigenfunction_smooth_generator_on hr isOpen_Ioi hI.ge
  obtain ⟨hv, hvL⟩ := hθD.eigenfunction_smooth_generator_on hθ isOpen_Ioi hI.ge
  have h := entrance_eigenfunctionRatio_integral
    (hI ▸ hcoef.2.1.continuousOn) (hI ▸ hcoef.2.2.1.continuousOn)
    (hI ▸ hcoef.2.2.2) hu hv (hI ▸ hrD.2.2.1) (hI ▸ hθD.2.2.1)
    (hI ▸ hrD.eigenfunction_monotoneOn hr) (hI ▸ hθD.eigenfunction_monotoneOn hθ)
    hr hθ huL hvL hentrance (r := 1) zero_lt_one
  change Tendsto (fun z => -eigenfunctionRatioFlux D.a D.b
    (D.eigenfunction rate) (D.eigenfunction θ) z) (𝓝[>] (0 : ℝ)) (𝓝 0)
  simpa only [neg_zero] using h.2.1.neg

/-- The determinant weight is the column evaluation of those signed dual
eigenfunctions. This is the weight in the killed semigroup construction. -/
theorem dualWeight_eq_det_dualEigenfunction {n : ℕ} (a b : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ)
    (rate : Row n) (θ : ℝ) (x : Row n) :
    dualWeight a b ψ rate θ x =
      (Matrix.of fun (i j : Fin n) => dualEigenfunction a b (ψ (rate i)) (ψ θ) (x j)).det := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    eigenfunctionRatioFlux a b (ψ (rate i)) (ψ θ) (x j)
  change (-1 : ℝ)^n * A.det = _
  have hA : (Matrix.of fun (i j : Fin n) => dualEigenfunction a b (ψ (rate i)) (ψ θ) (x j)) = -A :=
    rfl
  rw [hA, Matrix.det_neg, Fintype.card_fin]

/-- Ordered Andréief lifts the scalar killed-dual eigenrelations to the
determinant used by the unequal-width transform. This leaves the scalar
eigenrelations for the actual killed density as the probabilistic input. -/
theorem dualWeight_ordered_spectral_integral {n : ℕ}
    (D : DiffusionFamily) (rate : Row n) (θ : ℝ) (pDual : Time → ℝ → ℝ → ℝ)
    (t : Time) (x : Row n)
    (hScalar : ∀ i j : Fin n,
      let w := dualEigenfunction D.a D.b (D.eigenfunction (rate j)) (D.eigenfunction θ)
      IntegrableOn (fun y => pDual t (x i) y * w y) (Ioi 0) ∧
      (∫ y in Ioi (0 : ℝ), pDual t (x i) y * w y) =
        Real.exp ((rate j - θ) * (t : ℝ)) * w (x i)) :
    let f := fun y : Row n => (Matrix.of fun i j => pDual t (x i) (y j)).det *
      dualWeight D.a D.b D.eigenfunction rate θ y
    IntegrableOn f (positiveChamber n) ∧
      (∫ y in positiveChamber n, f y) =
        Real.exp ((∑ j, (rate j - θ)) * (t : ℝ)) * dualWeight D.a D.b D.eigenfunction rate θ x := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let w (r : ℝ) := dualEigenfunction D.a D.b (D.eigenfunction (r+θ)) (D.eigenfunction θ)
  let rates : Row n := fun j => rate j - θ
  have hw (j : Fin n) : w (rates j) =
      dualEigenfunction D.a D.b (D.eigenfunction (rate j)) (D.eigenfunction θ) := by
    simp [w, rates]
  have hInt (i j : Fin n) :
      Integrable (fun y => pDual t (x i) y * w (rates j) y) μ := by
    rw [hw j]
    exact (hScalar i j).1
  have hMeas : (Measure.pi (fun _ : Fin n => μ)).restrict
      (InterlacingDiffusions.strictChamber n) =
      (volume : Measure (Row n)).restrict (positiveChamber n) :=
    restrict_pi_orderedIn (Ioi (0 : ℝ)) n
  have hI := InterlacingDiffusions.integrableOn_ordered_andreief μ (fun i => pDual t (x i))
    (fun j => w (rates j)) hInt
  have hE := InterlacingDiffusions.integral_ordered_andreief μ (fun i => pDual t (x i))
    (fun j => w (rates j)) hInt
  change Integrable _ ((Measure.pi (fun _ : Fin n => μ)).restrict
    (InterlacingDiffusions.strictChamber n)) at hI
  rw [hMeas] at hI hE
  have hEntry : (Matrix.of fun i j : Fin n => ∫ y, pDual t (x i) y * w (rates j) y ∂μ) =
      Matrix.of (fun i j : Fin n => Real.exp (rates j * (t : ℝ)) * w (rates j) (x i)) := by
    ext i j
    simp only [Matrix.of_apply, hw]
    exact (hScalar i j).2
  rw [hEntry, determinantH_exp_rates w rates x (t : ℝ)] at hE
  rw [determinantH] at hE
  simp_rw [hw] at hI hE
  simpa only [dualWeight_eq_det_dualEigenfunction, IntegrableOn, rates] using And.intro hI hE

end MatrixBMDrift
