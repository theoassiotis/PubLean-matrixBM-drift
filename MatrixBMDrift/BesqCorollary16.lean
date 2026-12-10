module

public import MatrixBMDrift.BesqTheorem14
public import MatrixBMDrift.MarkovHistory

/-! Corollary 1.6. At time one the two Bessel factors exchange roles
under comparison of the starting row and the spectral parameter row. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators

namespace MatrixBMDrift

private def besselFactor {n : ℕ} (ν : ℝ) (x y : Row n) : ℝ :=
  (Matrix.of fun i j : Fin n => besselSeries ν (x i * y j)).det

private theorem besselFactor_comm {n : ℕ} (ν : ℝ) (x y : Row n) :
    besselFactor ν x y = besselFactor ν y x := by
  unfold besselFactor
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  exact congrArg (besselSeries ν) (mul_comm _ _)

private theorem besselFactor_eq_phi_det {n : ℕ} (ν : ℝ) (x y : Row n) :
    besselFactor ν x y =
      (Matrix.of fun i j : Fin n => besselPhi ν (x i / 2) (y j)).det := by
  unfold besselFactor
  congr 1
  ext i j
  change besselSeries ν (x i * y j) = besselSeries ν (2 * (x i / 2) * y j)
  congr 1
  ring

private theorem det_besqDensity_one {n : ℕ} (ν : ℝ) (x y : Row n) :
    (Matrix.of fun i j : Fin n => besqDensity ν 1 (x i) (y j)).det =
      Real.exp (-(∑ i, x i) / 2) * besselFactor ν x y *
        ∏ j, ((2 : ℝ)⁻¹ * (y j) ^ ν * Real.exp (-(y j) / 2)) := by
  let r (i : Fin n) := Real.exp (-(x i) / 2)
  let c (j : Fin n) := (2 : ℝ)⁻¹ * (y j) ^ ν * Real.exp (-(y j) / 2)
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => besselSeries ν (x i * y j)
  have hM : (Matrix.of fun i j : Fin n => besqDensity ν 1 (x i) (y j)) =
      Matrix.diagonal r * B * Matrix.diagonal c := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    change besqDensity ν 1 (x i) (y j) = r i * B i j * c j
    simp only [besqDensity, NNReal.coe_one, mul_one, one_pow, div_one, r, c, B,
      Matrix.of_apply]
    rw [show -(x i + y j) / 2 = -(x i) / 2 + -(y j) / 2 by ring, Real.exp_add]
    ring
  have hr : ∏ i, r i = Real.exp (-(∑ i, x i) / 2) := by
    rw [← Real.exp_sum]
    congr 1
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, hr]
  rfl

/-- The time-one transition density is symmetric under interchanging the
strict positive initial row and the strict positive drift spectrum. -/
theorem driftSpectralDensity_one_swap {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (x μ : Chamber n) {y : Row n} (hy : y ∈ positiveChamber n) :
    driftSpectralDensity ν μ.val 1 x.val y = driftSpectralDensity ν x.val 1 μ.val y := by
  have hnz (u v : Chamber n) :
      (Matrix.of fun i j : Fin n => besselPhi ν (u.val i / 2) (v.val j)).det ≠ 0 :=
    (det_besselPhi_pos_of_nonneg_rates hν (fun i => u.val i / 2) v.val
      (u.property.2.div_const (by norm_num)) v.property.2
      (fun i => div_nonneg (u.property.1 i).le (by norm_num)) v.property.1).ne'
  rw [driftSpectralDensity_of_strictMono _ _ μ.property.2 x.property.2 hy.2 (hnz μ x),
    driftSpectralDensity_of_strictMono _ _ x.property.2 μ.property.2 hy.2 (hnz x μ)]
  simp only [← besselFactor_eq_phi_det, det_besqDensity_one, NNReal.coe_one, mul_one]
  rw [besselFactor_comm ν μ.val x.val]
  ring

private theorem conditionedBesq_at_one_hasDensity {n : ℕ} (δ : ℝ) (hδ : 2 ≤ δ)
    (x μ : Chamber n) (L : Fin n → ℝ → Measure RealPath)
    (hL : ∀ i, IsWideBESQ δ (μ.val i / 2) (L i)) :
    let P := ProbabilityTheory.cond (independentLaw L x.val) (noCollision (n := n) (Ioi 0))
    HasDensityOn (P.map (observe 1)) volume (positiveChamber n)
      (driftSpectralDensity (δ / 2 - 1) μ.val 1 x.val) := by
  let P := independentLaw L x.val
  let A := noCollision (n := n) (Ioi 0)
  obtain ⟨Q, hQ, hDensity⟩ := (theorem14 n δ μ hδ).2 L hL
  have hStarts (i : Fin n) : ∀ᵐ w ∂L i (x.val i), w.val 0 = x.val i := by
    rcases hL i with ⟨Qi, hi⟩
    exact ((hi _ (x.property.1 i).le).1).mono fun _ h => h.1
  have hProb (i : Fin n) : IsProbabilityMeasure (L i (x.val i)) := by
    rcases hL i with ⟨Qi, hi⟩
    exact (hi _ (x.property.1 i).le).2.1.1
  have hStart : ∀ᵐ w ∂P, observe 0 w = x.val := by
    have hi (i : Fin n) : ∀ᵐ w ∂P, observe 0 w i = x.val i :=
      (measurePreserving_eval (fun j => L j (x.val j)) i).quasiMeasurePreserving.ae (hStarts i)
    exact (ae_all_iff.mpr hi).mono fun _ h => funext h
  have hStart' := (ProbabilityTheory.cond_absolutelyContinuous (μ := P) (s := A)).ae_le hStart
  have h := (hQ x).2.map_eq_kernel hStart' 1
  change HasDensityOn ((ProbabilityTheory.cond P A).map (observe 1)) volume _
    (driftSpectralDensity (δ / 2 - 1) μ.val 1 x.val)
  rw [h]
  exact hDensity x 1 zero_lt_one

/-- Corollary 1.6 for every choice of the corresponding independent
wide-BESQ path laws. The equality is for the actual conditioned measures
at time one. Theorem 1.4 supplies both families. -/
theorem corollary16 {n : ℕ} (δ : ℝ) (hδ : 2 ≤ δ) (x μ : Chamber n)
    (L K : Fin n → ℝ → Measure RealPath)
    (hL : ∀ i, IsWideBESQ δ (μ.val i / 2) (L i))
    (hK : ∀ i, IsWideBESQ δ (x.val i / 2) (K i)) :
    let A := noCollision (n := n) (Ioi 0)
    (ProbabilityTheory.cond (independentLaw L x.val) A).map (observe 1) =
      (ProbabilityTheory.cond (independentLaw K μ.val) A).map (observe 1) := by
  have h₁ := conditionedBesq_at_one_hasDensity δ hδ x μ L hL
  have h₂ := conditionedBesq_at_one_hasDensity δ hδ μ x K hK
  have hν : 0 ≤ δ / 2 - 1 := by linarith
  have h₁' := h₁.congr_ae ((ae_restrict_mem ((isOpen_orderedIn (n := n) isOpen_Ioi).measurableSet)).mono
    fun _ hy => driftSpectralDensity_one_swap hν x μ hy)
  exact h₁'.2.2.trans h₂.2.2.symm

end MatrixBMDrift
