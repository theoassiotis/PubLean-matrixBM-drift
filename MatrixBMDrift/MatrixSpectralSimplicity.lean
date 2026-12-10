module

public import MatrixBMDrift.MatrixGramRank
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Fixed-time spectral simplicity

The moment determinant detects collisions of a Hermitian spectrum. All
probabilistic conclusions in this module concern a single fixed time.
-/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Matrix Set Polynomial
open scoped NNReal ENNReal Matrix BigOperators ComplexOrder

namespace MatrixBMDrift
noncomputable section

/-- The Hankel determinant of traces of powers, a polynomial detector of
repeated eigenvalues. -/
def spectralMomentDet {R : Type*} [CommRing R] {n : ℕ} (G : Matrix (Fin n) (Fin n) R) : R :=
  (Matrix.of fun i j : Fin n => (G ^ (i.val + j.val)).trace).det

/-- On a diagonal matrix the moment determinant is a squared Vandermonde. -/
theorem spectralMomentDet_diagonal {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    spectralMomentDet (Matrix.diagonal v) = (Matrix.vandermonde v).det ^ 2 := by
  have hmat : (Matrix.of fun i j : Fin n =>
      ((Matrix.diagonal v) ^ (i.val + j.val)).trace) =
      (Matrix.vandermonde v)ᵀ * Matrix.vandermonde v := by
    ext i j
    simp only [Matrix.of_apply, Matrix.diagonal_pow, Matrix.trace_diagonal,
      Matrix.vandermonde_transpose_mul_vandermonde, Pi.pow_apply]
  rw [spectralMomentDet, hmat, Matrix.det_mul, Matrix.det_transpose, pow_two]

/-- A nonzero moment determinant on a diagonal matrix means its diagonal
entries are pairwise distinct. -/
theorem spectralMomentDet_diagonal_ne_zero_iff {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} (v : Fin n → R) :
    spectralMomentDet (Matrix.diagonal v) ≠ 0 ↔ Function.Injective v := by
  rw [spectralMomentDet_diagonal, pow_ne_zero_iff (by decide : (2 : ℕ) ≠ 0),
    Matrix.det_vandermonde_ne_zero_iff]

/-- Taking moments commutes with a coefficient ring homomorphism. -/
theorem map_spectralMomentDet {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {n : ℕ} (G : Matrix (Fin n) (Fin n) R) :
    f (spectralMomentDet G) = spectralMomentDet (G.map f) := by
  rw [spectralMomentDet, spectralMomentDet, RingHom.map_det]
  congr 1
  ext i j
  change f ((G ^ (i.val + j.val)).trace) = ((G.map f) ^ (i.val + j.val)).trace
  rw [AddMonoidHom.map_trace, Matrix.map_pow]

/-- The polynomial moment detector is nonzero precisely for a simple
Hermitian spectrum. -/
theorem spectralMomentDet_ne_zero_iff {n : ℕ} {G : CMatrix n n} (hG : G.IsHermitian) :
    spectralMomentDet G ≠ 0 ↔ Function.Injective hG.eigenvalues := by
  have hm (m : ℕ) : (G ^ m).trace =
      ((Matrix.diagonal (fun i => (hG.eigenvalues i : ℂ))) ^ m).trace := by
    calc
      _ = (((Unitary.conjStarAlgAut ℂ (CMatrix n n)) hG.eigenvectorUnitary)
          (Matrix.diagonal (fun i => (hG.eigenvalues i : ℂ))) ^ m).trace := by
        simpa only [Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using
          congrArg (fun X : CMatrix n n => (X ^ m).trace) hG.spectral_theorem
      _ = _ := by rw [← map_pow, Matrix.trace_map]
  have hd : spectralMomentDet G =
      spectralMomentDet (Matrix.diagonal (fun i => (hG.eigenvalues i : ℂ))) := by
    unfold spectralMomentDet
    congr 1
    ext i j
    exact hm _
  rw [hd, spectralMomentDet_diagonal_ne_zero_iff]
  exact ⟨fun h i j hij => h (Complex.ofReal_injective.eq_iff.mpr hij),
    Complex.ofReal_injective.comp⟩

@[fun_prop]
theorem continuous_spectralMomentDet {n : ℕ} :
    Continuous (spectralMomentDet : CMatrix n n → ℂ) := by
  unfold spectralMomentDet Matrix.trace
  fun_prop

private theorem finiteGaussian_equivalent_volume {ι : Type*} [Fintype ι]
    (t : Time) (ht : t ≠ 0) :
    (Measure.pi (fun _ : ι => gaussianReal 0 t)) ≪ (volume : Measure (ι → ℝ)) ∧
      (volume : Measure (ι → ℝ)) ≪ Measure.pi (fun _ : ι => gaussianReal 0 t) := by
  let w : (ι → ℝ) → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (∏ i, gaussianPDFReal 0 t (x i))
  have hπ : (volume : Measure (ι → ℝ)).withDensity w =
      Measure.pi (fun _ : ι => gaussianReal 0 t) := by
    exact finite_pi_withDensity_ofReal (fun _ => volume) (fun _ => gaussianReal 0 t)
      (fun _ => gaussianPDFReal 0 t) (fun _ => integrable_gaussianPDFReal 0 t)
      (fun _ => gaussianPDFReal_nonneg 0 t)
      (fun _ => (gaussianReal_of_var_ne_zero 0 ht).symm)
  rw [← hπ]
  refine ⟨withDensity_absolutelyContinuous _ _, withDensity_absolutelyContinuous' ?_ ?_⟩
  · exact (show Measurable w by unfold w; fun_prop).aemeasurable
  · exact Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr
      (Finset.prod_pos fun i hi => gaussianPDFReal_pos 0 t (x i) ht)).ne'

/-- Every two positive-variance matrix Gaussians have the same null sets. -/
theorem matrixGaussian_variance_equivalent {k n : ℕ} (s t : Time)
    (hs : s ≠ 0) (ht : t ≠ 0) :
    matrixGaussian k n s ≪ matrixGaussian k n t ∧
      matrixGaussian k n t ≪ matrixGaussian k n s := by
  have h₁ := finiteGaussian_equivalent_volume (ι := (Fin k × Fin n) × Bool) s hs
  have h₂ := finiteGaussian_equivalent_volume (ι := (Fin k × Fin n) × Bool) t ht
  exact ⟨(h₁.1.trans h₂.2).map measurable_complexCoordinates,
    (h₂.1.trans h₁.2).map measurable_complexCoordinates⟩

/-- Scalar multiplication changes the Gaussian variance by its square. -/
theorem matrixGaussian_map_real_smul {k n : ℕ} (t : Time) (a : ℝ) :
    (matrixGaussian k n t).map (fun A => a • A) =
      matrixGaussian k n ((NNReal.mk (a ^ 2) (sq_nonneg a)) * t) := by
  let μ := Measure.pi (fun _ : (Fin k × Fin n) × Bool => gaussianReal 0 t)
  let S : (((Fin k × Fin n) × Bool) → ℝ) → ((Fin k × Fin n) × Bool) → ℝ :=
    fun x i => a * x i
  have hS : Measurable S := by unfold S; fun_prop
  have hpi : μ.map S = Measure.pi
      (fun _ : (Fin k × Fin n) × Bool => gaussianReal 0 ((NNReal.mk (a ^ 2) (sq_nonneg a)) * t)) := by
    have hscale : (gaussianReal 0 t).map (a * ·) =
        gaussianReal 0 ((NNReal.mk (a ^ 2) (sq_nonneg a)) * t) := by
      simpa only [mul_zero] using gaussianReal_map_const_mul (μ := 0) (v := t) a
    let _ (i : (Fin k × Fin n) × Bool) : IsProbabilityMeasure
        ((gaussianReal 0 t).map (a * ·)) := by rw [hscale]; infer_instance
    rw [Measure.pi_map_pi (fun _ => (show Measurable (a * ·) by fun_prop).aemeasurable)]
    exact congrArg Measure.pi (funext fun _ => hscale)
  change (μ.map complexCoordinates).map (fun A => a • A) = _
  rw [Measure.map_map (by fun_prop) measurable_complexCoordinates]
  change μ.map _ = _
  have he : (fun x : ((Fin k × Fin n) × Bool) → ℝ => a • complexCoordinates x) =
      complexCoordinates ∘ S := by
    funext x
    ext i j
    apply Complex.ext <;> simp [complexCoordinates, S]
  change μ.map (fun x => a • complexCoordinates x) = _
  rw [he, ← Measure.map_map measurable_complexCoordinates hS, hpi]
  rfl

/-- Every nondegenerate affine scalar transformation of a matrix Gaussian
has the same null sets as the original Gaussian. -/
theorem matrixGaussian_absolutelyContinuous_affine {k n : ℕ} (t : Time)
    (ht : t ≠ 0) (a : ℝ) (ha : a ≠ 0) (D : CMatrix k n) :
    matrixGaussian k n t ≪
      (matrixGaussian k n t).map (fun A => D + a • A) := by
  let v : Time := (NNReal.mk (a ^ 2) (sq_nonneg a)) * t
  have hv : v ≠ 0 := mul_ne_zero (by
    change (NNReal.mk (a ^ 2) (sq_nonneg a) : Time) ≠ 0
    intro hzero
    apply pow_ne_zero 2 ha
    exact congrArg (fun v : Time => (v : ℝ)) hzero) ht
  have h := (matrixGaussian_variance_equivalent t v ht hv).1.trans
    (matrixGaussian_add_equivalent v hv D).2
  have hm : Measurable (fun A : CMatrix k n => D + A) := by fun_prop
  rw [← matrixGaussian_map_real_smul t a, Measure.map_map hm (by fun_prop)] at h
  exact h

/-- A polynomial matrix representing the Gram matrix along an affine line. -/
def affineGramPolynomial {k n : ℕ} (A V : CMatrix k n) :
    Matrix (Fin n) (Fin n) ℂ[X] :=
  (Aᴴ.map (Polynomial.C : ℂ →+* ℂ[X]) + (Polynomial.X : ℂ[X]) • Vᴴ.map (Polynomial.C : ℂ →+* ℂ[X])) *
    (A.map (Polynomial.C : ℂ →+* ℂ[X]) + (Polynomial.X : ℂ[X]) • V.map (Polynomial.C : ℂ →+* ℂ[X]))

private theorem eval_matrix_affine {k n : ℕ} (A V : CMatrix k n) (z : ℂ) :
    (A.map (Polynomial.C : ℂ →+* ℂ[X]) + (Polynomial.X : ℂ[X]) • V.map (Polynomial.C : ℂ →+* ℂ[X])).map
      (Polynomial.evalRingHom z) = A + z • V := by
  ext i j
  simp [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply]
  exact mul_comm _ _

/-- Evaluation on the real line respects the conjugate-transpose Gram product. -/
theorem eval_affineGramPolynomial {k n : ℕ} (A V : CMatrix k n) (z : ℝ) :
    (affineGramPolynomial A V).map (Polynomial.evalRingHom (z : ℂ)) =
      (gram (A + (z : ℂ) • V)).val := by
  rw [affineGramPolynomial, Matrix.map_mul, eval_matrix_affine, eval_matrix_affine]
  simp [gram, Matrix.conjTranspose_add, Matrix.conjTranspose_smul]

/-- If one endpoint of an affine matrix line has simple Gram spectrum,
only finitely many real points on the line can have a collision. -/
theorem finite_real_gram_collision_interpolation {k n : ℕ}
    (A D : CMatrix k n) (hD : spectralMomentDet (gram D).val ≠ 0) :
    Set.Finite {z : ℝ |
      spectralMomentDet (gram (A + (z : ℂ) • (D - A))).val = 0} := by
  let p : ℂ[X] := spectralMomentDet (affineGramPolynomial A (D - A))
  have he (z : ℝ) : p.eval (z : ℂ) =
      spectralMomentDet (gram (A + (z : ℂ) • (D - A))).val := by
    exact (map_spectralMomentDet (Polynomial.evalRingHom (z : ℂ)) _).trans
      (congrArg spectralMomentDet (eval_affineGramPolynomial A (D - A) z))
  have hp : p ≠ 0 := by
    intro hp
    have hz := he 1
    simp only [hp, Polynomial.eval_zero, Complex.ofReal_one, one_smul,
      add_sub_cancel] at hz
    exact hD hz.symm
  have hfin := (Polynomial.finite_setOfPred_isRoot hp).preimage Complex.ofReal_injective.injOn
  convert hfin using 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Polynomial.IsRoot, he]

/-- A rectangular witness with pairwise distinct squared singular values. -/
def simpleGramWitness {k n : ℕ} (hkn : n ≤ k) : CMatrix k n :=
  rowInclusion hkn * Matrix.diagonal (fun i : Fin n => (i.val : ℂ))

theorem gram_simpleGramWitness {k n : ℕ} (hkn : n ≤ k) :
    (gram (simpleGramWitness hkn)).val =
      Matrix.diagonal (fun i : Fin n => (i.val : ℂ) ^ 2) := by
  change (rowInclusion hkn * Matrix.diagonal (fun i : Fin n => (i.val : ℂ)))ᴴ *
    (rowInclusion hkn * Matrix.diagonal (fun i : Fin n => (i.val : ℂ))) = _
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (rowInclusion hkn)ᴴ, rowInclusion_conjTranspose_mul, Matrix.one_mul]
  simp [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, pow_two]

theorem spectralMomentDet_simpleGramWitness_ne_zero {k n : ℕ} (hkn : n ≤ k) :
    spectralMomentDet (gram (simpleGramWitness hkn)).val ≠ 0 := by
  rw [gram_simpleGramWitness, spectralMomentDet_diagonal_ne_zero_iff]
  intro i j hij
  apply Fin.ext
  change (i.val : ℂ) ^ 2 = (j.val : ℂ) ^ 2 at hij
  have hij' : (i.val : ℝ) ^ 2 = (j.val : ℝ) ^ 2 := by exact_mod_cast hij
  have he : (i.val : ℝ) = (j.val : ℝ) := by
    have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have hj : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    nlinarith
  exact_mod_cast he

private theorem continuous_gramMomentDet {k n : ℕ} :
    Continuous (fun A : CMatrix k n => spectralMomentDet (gram A).val) :=
  continuous_spectralMomentDet.comp
    (continuous_id.matrix_conjTranspose.matrix_mul continuous_id)

/-- A positive-variance matrix Gaussian has nonzero spectral moment
determinant almost surely. This is a fixed-time assertion. -/
theorem matrixGaussian_ae_gram_spectralMomentDet_ne_zero {k n : ℕ}
    (hkn : n ≤ k) (t : Time) (ht : 0 < t) :
    ∀ᵐ A ∂matrixGaussian k n t, spectralMomentDet (gram A).val ≠ 0 := by
  let D : CMatrix k n := simpleGramWitness hkn
  let η : Measure ℝ := gaussianReal 0 1
  have : NullSingletonClass η := nullSingletonClass_gaussianReal (by norm_num : (1 : Time) ≠ 0)
  have hall : ∀ᵐ A ∂matrixGaussian k n t, ∀ᵐ z : ℝ ∂η,
      spectralMomentDet (gram (A + (z : ℂ) • (D - A))).val ≠ 0 ∧ z ≠ 1 := by
    apply Eventually.of_forall
    intro A
    have hz := (finite_real_gram_collision_interpolation A D
      (spectralMomentDet_simpleGramWitness_ne_zero hkn)).countable.ae_notMem η
    have hz1 := (Set.finite_singleton (1 : ℝ)).countable.ae_notMem η
    filter_upwards [hz, hz1] with z hz hz1
    exact ⟨hz, by simpa only [Set.mem_singleton_iff] using hz1⟩
  have hmeas : MeasurableSet {p : CMatrix k n × ℝ |
      spectralMomentDet (gram (p.1 + (p.2 : ℂ) • (D - p.1))).val ≠ 0 ∧ p.2 ≠ 1} := by
    apply MeasurableSet.inter
    · exact ((continuous_gramMomentDet.comp
        (continuous_fst.add ((Complex.continuous_ofReal.comp continuous_snd).smul
          (continuous_const.sub continuous_fst)))).isOpen_preimage _ isOpen_ne).measurableSet
    · exact (continuous_snd.isOpen_preimage _ isOpen_ne).measurableSet
  obtain ⟨z, hz⟩ := ((ae_ae_comm hmeas).mp hall).exists
  obtain ⟨A, hA⟩ := hz.exists
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hA.2)
  let F : CMatrix k n → CMatrix k n := fun A => (z : ℂ) • D + (1 - z) • A
  have hF : Measurable F := by unfold F; fun_prop
  have he (A : CMatrix k n) : A + (z : ℂ) • (D - A) = F A := by
    ext i j
    apply Complex.ext <;> simp [F, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply] <;> ring
  have hp : MeasurableSet {A : CMatrix k n | spectralMomentDet (gram A).val ≠ 0} :=
    (continuous_gramMomentDet.isOpen_preimage _ isOpen_ne).measurableSet
  have hgood : ∀ᵐ A ∂(matrixGaussian k n t).map F,
      spectralMomentDet (gram A).val ≠ 0 := by
    apply (ae_map_iff hF.aemeasurable hp).mpr
    filter_upwards [hz] with A hA
    simpa only [he] using hA.1
  exact (matrixGaussian_absolutelyContinuous_affine t ht.ne' (1-z) hz1 ((z : ℂ) • D)).ae_le hgood

/-- A simple Hermitian spectrum gives strictly increasing ascending eigenvalues. -/
theorem strictMono_ascendingEigenvalues_of_spectralMomentDet_ne_zero {n : ℕ}
    (X : PSDMatrix n) (hX : spectralMomentDet X.val ≠ 0) :
    StrictMono (ascendingEigenvalues X).val := by
  have hinj := (spectralMomentDet_ne_zero_iff X.property.1).mp hX
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have he0 : Function.Injective X.property.1.eigenvalues₀ := by
    intro i j hij
    apply e.injective
    apply hinj
    change X.property.1.eigenvalues₀ (e.symm (e i)) =
      X.property.1.eigenvalues₀ (e.symm (e j))
    simpa only [e.symm_apply_apply] using hij
  apply (ascendingEigenvalues X).property.2.strictMono_of_injective
  intro i j hij
  have hi := he0 hij
  exact Fin.rev_injective (Fin.cast_injective _ hi)

/-- The ascending Gram spectrum of a positive-variance matrix Gaussian is
strictly ordered almost surely, for each fixed time. -/
theorem matrixGaussian_ae_gram_strictMono {k n : ℕ}
    (hkn : n ≤ k) (t : Time) (ht : 0 < t) :
    ∀ᵐ A ∂matrixGaussian k n t, StrictMono (ascendingEigenvalues (gram A)).val := by
  filter_upwards [matrixGaussian_ae_gram_spectralMomentDet_ne_zero hkn t ht] with A hA
  exact strictMono_ascendingEigenvalues_of_spectralMomentDet_ne_zero (gram A) hA

/-- Fixed deterministic translation preserves the almost-sure simplicity
of the Gram spectrum. -/
theorem matrixGaussian_ae_gram_add_strictMono {k n : ℕ}
    (hkn : n ≤ k) (t : Time) (ht : 0 < t) (D : CMatrix k n) :
    ∀ᵐ A ∂matrixGaussian k n t, StrictMono (ascendingEigenvalues (gram (A + D))).val := by
  have hgood := (matrixGaussian_add_equivalent t ht.ne' D).1.ae_le
    (matrixGaussian_ae_gram_strictMono hkn t ht)
  have hm : Measurable (fun A : CMatrix k n => D + A) := by fun_prop
  have h := ae_of_ae_map hm.aemeasurable hgood
  simpa only [add_comm] using h

/-- Every fixed positive-time drifted Gram spectrum is simple almost surely.
The time quantifier is deliberately outside the almost-everywhere quantifier. -/
theorem IsComplexMatrixBrownian.driftedGram_strictMono_ae
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} {P : Measure Ω}
    {B : Time → Ω → CMatrix k n} (h : IsComplexMatrixBrownian P B)
    (hkn : n ≤ k) (M : CMatrix k n) (t : Time) (ht : 0 < t) :
    ∀ᵐ ω ∂P, StrictMono (ascendingEigenvalues (driftedGram B M t ω)).val := by
  have hLaw := h.hasLaw_eval t
  apply ae_of_ae_map (p := fun A : CMatrix k n =>
    StrictMono (ascendingEigenvalues (gram (A + (t : ℝ) • M))).val) hLaw.aemeasurable
  rw [hLaw.map_eq]
  exact matrixGaussian_ae_gram_add_strictMono hkn t ht ((t : ℝ) • M)

/-- Positive definiteness gives positive ascending eigenvalues, independently
of whether eigenvalues coincide. -/
theorem ascendingEigenvalues_pos_of_posDef {n : ℕ} (X : PSDMatrix n)
    (hX : X.val.PosDef) (i : Fin n) : 0 < (ascendingEigenvalues X).val i := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let q : Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm i.rev
  have hp := hX.eigenvalues_pos (e q)
  change 0 < X.property.1.eigenvalues₀ (e.symm (e q)) at hp
  change 0 < X.property.1.eigenvalues₀ q
  simpa only [e.symm_apply_apply] using hp

/-- The Gaussian Gram spectrum belongs to the open positive chamber at
each fixed positive time, almost surely. -/
theorem matrixGaussian_ae_gram_positiveChamber {k n : ℕ}
    (hkn : n ≤ k) (t : Time) (ht : 0 < t) :
    ∀ᵐ A ∂matrixGaussian k n t,
      (ascendingEigenvalues (gram A)).val ∈ positiveChamber n := by
  filter_upwards [matrixGaussian_ae_gram_strictMono hkn t ht,
    matrixGaussian_ae_gram_posDef hkn t ht] with A hs hp
  exact ⟨ascendingEigenvalues_pos_of_posDef (gram A) hp, hs⟩

/-- The drifted Gram spectrum is in the open positive chamber almost surely
at every individually fixed positive time. -/
theorem IsComplexMatrixBrownian.driftedGram_positiveChamber_ae
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} {P : Measure Ω}
    {B : Time → Ω → CMatrix k n} (h : IsComplexMatrixBrownian P B)
    (hkn : n ≤ k) (M : CMatrix k n) (t : Time) (ht : 0 < t) :
    ∀ᵐ ω ∂P, (ascendingEigenvalues (driftedGram B M t ω)).val ∈ positiveChamber n := by
  filter_upwards [h.driftedGram_strictMono_ae hkn M t ht,
    h.driftedGram_posDef_ae hkn M t ht] with ω hs hp
  exact ⟨ascendingEigenvalues_pos_of_posDef (driftedGram B M t ω) hp, hs⟩

end
end MatrixBMDrift
