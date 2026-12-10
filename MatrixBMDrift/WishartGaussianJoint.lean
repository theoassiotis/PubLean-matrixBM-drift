module

public import MatrixBMDrift.WishartGaussianResidual

/-! The fixed preceding columns determine independent off-diagonal and
Schur-residual coordinates of the next Gaussian column. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped InnerProductSpace

namespace MatrixBMDrift

/-- Read a single matrix column in Euclidean coordinates. -/
def wishartReadColumn {k : ℕ} (v : CMatrix k 1) : EuclideanSpace ℂ (Fin k) :=
  toLp 2 (fun i => v i 0)

/-- Write a Euclidean vector as a single matrix column. -/
def wishartWriteColumn {k : ℕ} (v : EuclideanSpace ℂ (Fin k)) : CMatrix k 1 :=
  fun i _ => v i

@[simp] theorem wishartReadColumn_write {k : ℕ} (v : EuclideanSpace ℂ (Fin k)) :
    wishartReadColumn (wishartWriteColumn v) = v := rfl

@[simp] theorem wishartWriteColumn_read {k : ℕ} (v : CMatrix k 1) :
    wishartWriteColumn (wishartReadColumn v) = v := by
  funext i j
  have : j = 0 := Subsingleton.elim _ _
  subst j
  rfl

theorem measurable_wishartReadColumn (k : ℕ) :
    Measurable (wishartReadColumn (k := k)) :=
  (WithLp.measurable_toLp 2 _).comp <| Measurable.of_eval fun i =>
    (measurable_pi_apply 0).comp (measurable_pi_apply i)

theorem measurable_wishartWriteColumn (k : ℕ) :
    Measurable (wishartWriteColumn (k := k)) := by
  exact Measurable.of_eval fun i => Measurable.of_eval fun _ =>
    (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)

theorem wishartReadColumn_mul {k n : ℕ} (A : CMatrix k n) (v : CMatrix n 1) :
    wishartReadColumn (A * v) = A.toEuclideanLin (wishartReadColumn v) := rfl

theorem wishartReadColumn_energy {k : ℕ} (v : CMatrix k 1) :
    ‖wishartReadColumn v‖^2 = driftEnergy v := by
  simp [EuclideanSpace.norm_sq_eq, wishartReadColumn, driftEnergy,
    Complex.normSq_eq_norm_sq]

/-- The real continuous linear map associated with a complex column matrix. -/
def wishartColumnLinear {k n : ℕ} (A : CMatrix k n) :
    EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin k) :=
  A.toEuclideanLin.toContinuousLinearMap.restrictScalars ℝ

@[simp] theorem wishartColumnLinear_apply {k n : ℕ} (A : CMatrix k n)
    (v : EuclideanSpace ℂ (Fin n)) :
    wishartColumnLinear A v = A.toEuclideanLin v := rfl

theorem wishartColumnLinear_adjoint {k n : ℕ} (A : CMatrix k n) :
    (wishartColumnLinear A).adjoint = wishartColumnLinear Aᴴ := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  change ⟪Aᴴ.toEuclideanLin x, y⟫_ℝ = ⟪x, A.toEuclideanLin y⟫_ℝ
  have hre : ∀ {m : ℕ} (x y : EuclideanSpace ℂ (Fin m)),
      ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
    intro m x y
    simp only [PiLp.inner_apply]
    exact (Complex.re_sum _ _).symm
  rw [hre, hre, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_left]

/-- The concrete least-squares residual agrees with the real orthogonal
projection used in the joint standard-Gaussian law. -/
theorem wishartColumnLinear_residual_projection {k n : ℕ} (A : CMatrix k n)
    [Invertible (Aᴴ * A)] (v : CMatrix k 1) :
    (LinearMap.range (wishartColumnLinear A).toLinearMap)ᗮ.starProjection
        (wishartReadColumn v) = wishartReadColumn (wishartColumnResidual A v) := by
  let U := LinearMap.range (wishartColumnLinear A).toLinearMap
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := Uᗮ) ?_ ?_
  · rw [LinearMap.orthogonal_range, LinearMap.mem_ker]
    change (wishartColumnLinear A).adjoint
      (wishartReadColumn (wishartColumnResidual A v)) = 0
    rw [wishartColumnLinear_adjoint]
    change Aᴴ.toEuclideanLin (wishartReadColumn (wishartColumnResidual A v)) = 0
    rw [← wishartReadColumn_mul, wishartColumnResidual_orthogonal]
    rfl
  · intro y hy
    have hdiff : wishartReadColumn v -
        wishartReadColumn (wishartColumnResidual A v) ∈ U := by
      refine ⟨wishartReadColumn ((Aᴴ * A)⁻¹ * (Aᴴ * v)), ?_⟩
      change A.toEuclideanLin _ = _
      rw [← wishartReadColumn_mul]
      apply WithLp.ofLp_injective
      funext i
      simp [wishartReadColumn, wishartColumnResidual]
    exact (Submodule.mem_orthogonal U y).mp hy _ hdiff

/-- Scaling an isotropic Gaussian preserves the product law of the adjoint
coordinate and the squared orthogonal-residual norm. -/
theorem scaled_stdGaussian_map_adjoint_residual_norm_sq
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (L : F →L[ℝ] E) (c : ℝ) :
    ((stdGaussian E).map (fun v => c • v)).map (fun v =>
      (L.adjoint v, ‖(LinearMap.range L.toLinearMap)ᗮ.starProjection v‖^2)) =
      (((stdGaussian E).map (fun v => c • v)).map L.adjoint).prod
        (((stdGaussian E).map (fun v => c • v)).map
          (fun v => ‖(LinearMap.range L.toLinearMap)ᗮ.starProjection v‖^2)) := by
  let R := (LinearMap.range L.toLinearMap)ᗮ.starProjection
  have hcE : Measurable (fun v : E => c • v) := by fun_prop
  have hcF : Measurable (fun v : F => c • v) := by fun_prop
  have hsq : Measurable (fun r : ℝ => c^2 * r) := by fun_prop
  have hnorm : Measurable (fun v : E => ‖R v‖^2) := by fun_prop
  have hpair : Measurable (fun v : E => (L.adjoint v, ‖R v‖^2)) := by fun_prop
  have h := congrArg (fun μ : Measure (F × ℝ) =>
    μ.map (Prod.map (fun v : F => c • v) (fun r : ℝ => c^2 * r)))
    (stdGaussian_map_adjoint_residual_norm_sq L)
  rw [← Measure.map_prod_map _ _ hcF hsq] at h
  rw [Measure.map_map (hcF.prodMap hsq) (by fun_prop),
    Measure.map_map hcF L.adjoint.continuous.measurable,
    Measure.map_map hsq (by fun_prop)] at h
  rw [Measure.map_map hpair hcE, Measure.map_map L.adjoint.continuous.measurable hcE,
    Measure.map_map hnorm hcE]
  simpa only [Function.comp_def, Prod.map_apply, map_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, R] using h

/-- For fixed full-rank preceding columns, the off-diagonal block and the
actual Schur-residual energy have their product law, including at time zero. -/
theorem matrixGaussian_wishartColumnResidual_joint {k n : ℕ} (A : CMatrix k n)
    [Invertible (Aᴴ * A)] (t : Time) :
    (matrixGaussian k 1 t).map (fun v =>
      (Aᴴ * v, driftEnergy (wishartColumnResidual A v))) =
      (wishartOffDiagonalLaw t A).prod
        ((matrixGaussian k 1 t).map (fun v => driftEnergy (wishartColumnResidual A v))) := by
  let L := wishartColumnLinear A
  let R := (LinearMap.range L.toLinearMap)ᗮ.starProjection
  have hpair : Measurable (fun v : EuclideanSpace ℂ (Fin k) =>
      (L.adjoint v, ‖R v‖^2)) := by fun_prop
  have hnorm : Measurable (fun v : EuclideanSpace ℂ (Fin k) => ‖R v‖^2) := by
    fun_prop
  have h := scaled_stdGaussian_map_adjoint_residual_norm_sq L (Real.sqrt (t : ℝ))
  rw [← matrixGaussian_column_eq_scaled_stdGaussian k t] at h
  change ((matrixGaussian k 1 t).map (wishartReadColumn (k := k))).map
      (fun v => (L.adjoint v, ‖R v‖^2)) =
    (((matrixGaussian k 1 t).map (wishartReadColumn (k := k))).map L.adjoint).prod
      (((matrixGaussian k 1 t).map (wishartReadColumn (k := k))).map
        (fun v => ‖R v‖^2)) at h
  have hw := measurable_wishartWriteColumn n
  have hpost : Measurable (Prod.map (wishartWriteColumn (k := n)) (id : ℝ → ℝ)) :=
    hw.prodMap measurable_id
  have h' := congrArg (fun μ : Measure (EuclideanSpace ℂ (Fin n) × ℝ) =>
    μ.map (Prod.map (wishartWriteColumn (k := n)) (id : ℝ → ℝ))) h
  rw [← Measure.map_prod_map _ _ hw measurable_id,
    Measure.map_map hpost hpair,
    Measure.map_map hw L.adjoint.continuous.measurable,
    Measure.map_map measurable_id hnorm] at h'
  rw [Measure.map_map (hpost.comp hpair) (measurable_wishartReadColumn k),
    Measure.map_map (hw.comp L.adjoint.continuous.measurable)
      (measurable_wishartReadColumn k),
    Measure.map_map (measurable_id.comp hnorm) (measurable_wishartReadColumn k)] at h'
  have hfirst (v : CMatrix k 1) :
      wishartWriteColumn (L.adjoint (wishartReadColumn v)) = Aᴴ * v := by
    dsimp [L]
    rw [wishartColumnLinear_adjoint]
    change wishartWriteColumn (Aᴴ.toEuclideanLin (wishartReadColumn v)) = _
    rw [← wishartReadColumn_mul, wishartWriteColumn_read]
  have hsecond (v : CMatrix k 1) :
      ‖R (wishartReadColumn v)‖^2 = driftEnergy (wishartColumnResidual A v) := by
    change ‖(LinearMap.range (wishartColumnLinear A).toLinearMap)ᗮ.starProjection
      (wishartReadColumn v)‖^2 = _
    rw [wishartColumnLinear_residual_projection, wishartReadColumn_energy]
  simpa only [Function.comp_def, Prod.map_apply, id_eq, hfirst, hsecond,
    wishartOffDiagonalLaw] using h'

/-- The exact joint conditional block/residual law in the Wishart column
induction: the off-diagonal Gaussian block is independent of a Gamma residual
whose shape is the remaining complex dimension. -/
theorem matrixGaussian_wishartColumnResidual_joint_gamma {k n : ℕ} (A : CMatrix k n)
    [Invertible (Aᴴ * A)] (hn : n < k) {t : Time} (ht : 0 < t) :
    (matrixGaussian k 1 t).map (fun v =>
      (Aᴴ * v, driftEnergy (wishartColumnResidual A v))) =
      (wishartOffDiagonalLaw t A).prod
        (gammaMeasure ((k - n : ℕ) : ℝ) ((2 * (t : ℝ))⁻¹)) := by
  rw [matrixGaussian_wishartColumnResidual_joint,
    matrixGaussian_wishartColumnResidual_energy_gamma A hn ht]

end MatrixBMDrift
