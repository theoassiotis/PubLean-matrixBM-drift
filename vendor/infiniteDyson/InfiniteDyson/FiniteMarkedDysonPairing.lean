module

public import InfiniteDyson.FiniteMarkedGaussianTransfer
public import InfiniteDyson.FiniteRowChainProduct
public import InfiniteDyson.FiniteGaussianContourDual

/-! The finite matrix of Gaussian pairings for the marked Dyson chain.
The orientation below is the transpose of the extended correlation kernel. -/

@[expose] public section

noncomputable section

open Set MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal BigOperators

namespace InfiniteDyson

private theorem det_marked_forward_pairing {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] {m : ℕ} (level : ι → Fin m)
    (U : Matrix α ι ℂ) (V : Matrix ι α ℂ) (W : Matrix ι ι ℂ) (d : ι → ℂ)
    (hW : ∀ i j, ¬ level i < level j → W i j = 0) :
    (1 + (U * Matrix.diagonal d) * ((1 - W * Matrix.diagonal d)⁻¹ * V)).det =
      (1 + Matrix.diagonal d * (V * U - W)).det := by
  let D := Matrix.diagonal d
  let A := 1-W*D
  have hWD (i j : ι) (h : ¬ level i < level j) : (W*D) i j = 0 := by
    simp [D, hW i j h]
  have hd : A.det = 1 := strictLevelTransfer_det_one_sub level (W*D) hWD
  have hAu : IsUnit A.det := hd ▸ isUnit_one
  change (1+(U*D)*(A⁻¹*V)).det = (1+D*(V*U-W)).det
  rw [Matrix.det_one_add_mul_comm (U*D), Matrix.det_one_add_mul_comm D]
  have he : A*(1+(A⁻¹*V)*(U*D)) = 1+(V*U-W)*D := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc A, ← Matrix.mul_assoc A,
      Matrix.mul_nonsing_inv A hAu, Matrix.one_mul]
    dsimp [A]
    rw [Matrix.sub_mul, Matrix.mul_assoc V U D]
    abel
  rw [← he, Matrix.det_mul, hd, one_mul]

theorem gaussianDualValue_zero_at_node {n : ℕ} {a : Fin n → ℝ} (ha : Injective a)
    (i j : Fin n) : gaussianDualValue a j 0 (a i) = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
  have h := integral_gaussian_lagrange_duality (0 : ℝ≥0) ha j i
  rw [gaussianReal_zero_var, integral_dirac'] at h
  · simpa [gaussianDualValue, gaussianDualPolynomial, Matrix.one_apply, eq_comm] using h
  · exact ((gaussianDualPolynomial a j 0).continuous.comp Complex.continuous_ofReal).stronglyMeasurable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Initial Gaussian heat values at the observation marks. -/
def markedDysonInjection {n : ℕ} (a : Fin n → ℝ) (τ : ι → ℝ≥0) (z : ι → ℝ) :
    Matrix (Fin n) ι ℂ := fun i k => (gaussianPDFReal (a i) (τ k) (z k) : ℂ)

/-- The backward dual values at each marked observation. -/
def markedDysonDual {n : ℕ} (a : Fin n → ℝ) (τ : ι → ℝ≥0) (z : ι → ℝ) :
    Matrix ι (Fin n) ℂ := fun k j => gaussianDualValue a j (τ k) (z k)

/-- Directed heat transfer between marks at distinct, ordered times. -/
def markedDysonTransfer (τ : ι → ℝ≥0) (z : ι → ℝ) : Matrix ι ι ℂ :=
  fun i j => if τ i < τ j then (gaussianPDFReal (z i) (τ j-τ i) (z j) : ℂ) else 0

/-- This matrix is the transpose of the extended Dyson heat kernel on the
finite set of candidate marks. -/
def markedDysonTransposeKernel {n : ℕ} (a : Fin n → ℝ) (τ : ι → ℝ≥0) (z : ι → ℝ) :
    Matrix ι ι ℂ := markedDysonDual a τ z * markedDysonInjection a τ z - markedDysonTransfer τ z

/-- A finite selected set of marks acts by multiplication by its indicator. -/
def markedDysonIndicator (S : Finset ι) : ι → ℂ := fun i => if i ∈ S then 1 else 0

private theorem markedDysonTransfer_support {m : ℕ} {t : Fin m → ℝ≥0} (ht : StrictMono t)
    (level : ι → Fin m) (z : ι → ℝ) :
    ∀ i j, ¬ level i < level j → markedDysonTransfer (t ∘ level) z i j = 0 := by
  intro i j h
  exact ite_eq_right (fun h' => h (ht.lt_iff_lt.mp h'))

private theorem markedDysonTransfer_sum (S : Finset ι) (τ : ι → ℝ≥0) (z : ι → ℝ)
    {n : ℕ} (R : Matrix ι (Fin n) ℂ) (i : ι) (j : Fin n) :
    ((markedDysonTransfer τ z * Matrix.diagonal (markedDysonIndicator S))*R) i j =
      ∑ k ∈ S.filter (fun k => τ i < τ k), (gaussianPDFReal (z i) (τ k-τ i) (z k) : ℂ) * R k j := by
  rw [Matrix.mul_apply, Finset.sum_filter]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun k _ hk => by
    rw [Matrix.mul_diagonal, markedDysonIndicator, ite_eq_right hk, mul_zero, zero_mul])]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_diagonal, markedDysonIndicator, ite_eq_left hk, mul_one, markedDysonTransfer]
  split_ifs <;> simp

/-- Exact finite Gaussian pairing matrix after replacing scalar Lebesgue
measures by the marked measures at the chosen observation levels. -/
theorem observationMarkedChain_pairing_matrix {m n : ℕ} {a : Fin n → ℝ}
    (ha : Injective a) (t : Fin m → ℝ≥0) (ht : StrictMono t) (hpos : ∀ k, 0<t k)
    (level : ι → Fin m) (z : ι → ℝ) (S : Finset ι) :
    let τ := t ∘ level
    let L := observationMarkedChain S τ z m t 0
    let T := observationChainTerminal m t 0
    let D := Matrix.diagonal (markedDysonIndicator S)
    let U := markedDysonInjection a τ z
    let V := markedDysonDual a τ z
    let W := markedDysonTransfer τ z
    (Matrix.of fun i j => scalarAndreiefChain L (gaussianDualValue a j T) (a i)) =
      1 + (U*D)*((1-W*D)⁻¹*V) := by
  let τ := t ∘ level
  let L := observationMarkedChain S τ z m t 0
  let T := observationChainTerminal m t 0
  let D := Matrix.diagonal (markedDysonIndicator S)
  let U := markedDysonInjection a τ z
  let V := markedDysonDual a τ z
  let W := markedDysonTransfer τ z
  let A := 1-W*D
  let R := A⁻¹*V
  have hW := markedDysonTransfer_support ht level z
  have hWD (i j : ι) (h : ¬ level i < level j) : (W*D) i j = 0 := by
    rw [Matrix.mul_diagonal]
    change markedDysonTransfer (t ∘ level) z i j * markedDysonIndicator S j = 0
    rw [hW i j h, zero_mul]
  have hA : IsUnit A.det :=
    strictLevelTransfer_det_one_sub level (W*D) hWD ▸ isUnit_one
  have he : A*R = V := by
    change A*(A⁻¹*V) = V
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA, Matrix.one_mul]
  have hr : R = V+(W*D)*R := by
    change (1-W*D)*R = V at he
    rw [Matrix.sub_mul, Matrix.one_mul] at he
    exact sub_eq_iff_eq_add.mp he
  have hrec (j : Fin n) (i : ι) (_hi : i ∈ S) :
      R i j = markedGaussianContinuation a j S τ z (fun k => R k j) (τ i) (z i) := by
    have h := congrArg (fun M : Matrix ι (Fin n) ℂ => M i j) hr
    change R i j = (V+(markedDysonTransfer τ z * Matrix.diagonal (markedDysonIndicator S))*R) i j at h
    rw [Matrix.add_apply, markedDysonTransfer_sum] at h
    exact h
  change (Matrix.of fun i j => scalarAndreiefChain L (gaussianDualValue a j T) (a i)) = 1+(U*D)*R
  ext i j
  change scalarAndreiefChain L (gaussianDualValue a j T) (a i) =
    ((1 : Matrix (Fin n) (Fin n) ℂ)+(U*D)*R) i j
  have h := scalarAndreiefChain_eq_markedGaussianContinuation a j S τ z (fun k => R k j)
    (hrec j) t ht hpos (fun k _ _ => ⟨level k,rfl⟩) (a i)
  rw [h, markedGaussianContinuation, gaussianDualValue_zero_at_node ha, Matrix.add_apply]
  congr 1
  have hsel : S.filter (fun k => 0 < τ k) = S := Finset.filter_true_of_mem fun k _ => hpos (level k)
  rw [hsel, Matrix.mul_apply]
  change (∑ k ∈ S, (gaussianPDFReal (a i) (τ k - 0) (z k) : ℂ) * R k j) =
    ∑ k, (U * Matrix.diagonal (markedDysonIndicator S)) i k * R k j
  simp_rw [Matrix.mul_diagonal]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun k _ hk => by
    rw [markedDysonIndicator, ite_eq_right hk, mul_zero, zero_mul])]
  apply Finset.sum_congr rfl
  intro k hk
  rw [markedDysonIndicator, ite_eq_left hk, mul_one]
  simp [markedDysonInjection, U]

/-- The determinant of the actual marked pairings is the finite extended
generating determinant on the prescribed marks. -/
theorem observationMarkedChain_pairing_det {m n : ℕ} {a : Fin n → ℝ}
    (ha : Injective a) (t : Fin m → ℝ≥0) (ht : StrictMono t) (hpos : ∀ k, 0<t k)
    (level : ι → Fin m) (z : ι → ℝ) (S : Finset ι) :
    let τ := t ∘ level
    let L := observationMarkedChain S τ z m t 0
    let T := observationChainTerminal m t 0
    (Matrix.of fun i j => scalarAndreiefChain L (gaussianDualValue a j T) (a i)).det =
      (1 + Matrix.diagonal (markedDysonIndicator S) * markedDysonTransposeKernel a τ z).det := by
  dsimp only
  rw [observationMarkedChain_pairing_matrix ha t ht hpos level z S]
  exact det_marked_forward_pairing level _ _ _ _ (markedDysonTransfer_support ht level z)

theorem markedDysonTransposeKernel_transpose_apply {n : ℕ} (a : Fin n → ℝ)
    (τ : ι → ℝ≥0) (z : ι → ℝ) (i j : ι) :
    (markedDysonTransposeKernel a τ z).transpose i j =
      finiteGaussianHeatDualKernel a (τ i) (z i) (τ j) (z j) := by
  simp only [Matrix.transpose_apply, markedDysonTransposeKernel, Matrix.sub_apply,
    markedDysonTransfer, Matrix.mul_apply, markedDysonDual, markedDysonInjection,
    finiteGaussianHeatDualKernel, gaussianDualValue, gaussianDualPolynomial, mul_comm]

private theorem markedDysonTransposeKernel_eq_map_real {n : ℕ} (a : Fin n → ℝ)
    (τ : ι → ℝ≥0) (z : ι → ℝ) :
    ∃ K : Matrix ι ι ℝ, K.map Complex.ofRealHom = markedDysonTransposeKernel a τ z := by
  let V := markedDysonDual a τ z
  let U := markedDysonInjection a τ z
  let W := markedDysonTransfer τ z
  let f := Complex.ofRealHom
  refine ⟨V.map Complex.re * U.map Complex.re - W.map Complex.re, ?_⟩
  have hV : (V.map Complex.re).map f = V := by
    ext i j
    exact ofReal_re_imaginaryGaussianLagrange_real (τ i) a j (z i)
  have hU : (U.map Complex.re).map f = U := by
    ext i j
    simp [U, markedDysonInjection, f]
  have hW : (W.map Complex.re).map f = W := by
    ext i j
    change f (W i j).re = W i j
    by_cases h : τ i < τ j <;> simp [W, markedDysonTransfer, h, f]
  change (V.map Complex.re * U.map Complex.re - W.map Complex.re).map f = V*U-W
  rw [Matrix.map_sub _ (map_sub f), Matrix.map_mul, hV, hU, hW]

/-- Alternating over all selected marked reference measures picks out the
actual real extended determinant, represented as a complex number. -/
theorem sum_alternating_markedDyson_det {n : ℕ} (a : Fin n → ℝ)
    (τ : ι → ℝ≥0) (z : ι → ℝ) :
    (∑ S ∈ (Finset.univ : Finset ι).powerset,
      (-1 : ℝ)^(Fintype.card ι - S.card) •
        (1 + Matrix.diagonal (markedDysonIndicator S) * markedDysonTransposeKernel a τ z).det) =
    (markedDysonTransposeKernel a τ z).det := by
  obtain ⟨K,hK⟩ := markedDysonTransposeKernel_eq_map_real a τ z
  let d (S : Finset ι) (i : ι) : ℝ := if i ∈ S then 1 else 0
  let f := Complex.ofRealHom
  have hD (S : Finset ι) : (Matrix.diagonal (d S)).map f = Matrix.diagonal (markedDysonIndicator S) := by
    ext i j
    by_cases h : i=j
    · subst j
      by_cases hm : i ∈ S <;> simp [d, markedDysonIndicator, hm, f]
    · simp [Matrix.diagonal_apply_ne _ h, f]
  have hdet (S : Finset ι) :
      f ((1 + Matrix.diagonal (d S) * K).det) =
        (1 + Matrix.diagonal (markedDysonIndicator S) * markedDysonTransposeKernel a τ z).det := by
    rw [f.map_det]
    change ((1 + Matrix.diagonal (d S) * K).map f).det = _
    rw [Matrix.map_add _ (map_add f), Matrix.map_mul,
      Matrix.map_one _ (map_zero f) (map_one f), hD S, hK]
  have hr := sum_alternating_det_marked_indicator K
  change (∑ S ∈ (Finset.univ : Finset ι).powerset,
    (-1 : ℝ)^(Fintype.card ι - S.card) * (1 + Matrix.diagonal (d S) * K).det) = K.det at hr
  have he := congrArg f hr
  change f (∑ S ∈ (Finset.univ : Finset ι).powerset,
    (-1 : ℝ)^(Fintype.card ι - S.card) * (1 + Matrix.diagonal (d S) * K).det) = f K.det at he
  have hkdet : f K.det = (markedDysonTransposeKernel a τ z).det := by
    rw [f.map_det]
    exact congrArg Matrix.det hK
  simp_rw [map_sum, map_mul, hdet, hkdet] at he
  exact he

end InfiniteDyson
