module

public import MatrixBMDrift.UnitarySchurOrbitEvaluationSingle
public import MatrixBMDrift.UnitarySchurRankStabilityClosed
public import MatrixBMDrift.UnitaryBesselConfluenceSingleOrbits

/-! The rectangular double-Haar moment. The forced zero variables keep only
the smaller partitions. The second normalized Schur average contributes the
other dimension factor. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Matrix MeasureTheory
open scoped BigOperators Matrix ComplexOrder
open MatrixBMDrift.UnitaryPolynomialRepresentation

namespace MatrixBMDrift.CompactHaarSchur

/-- The permitted degree-r indices of low rank embed into those of high rank. -/
def prependExponentDegreeEmbedding (m n r : ℕ) :
    increasingExponentsOfDegree n r ↪ increasingExponentsOfDegree (m+n) r where
  toFun ell :=
    ⟨⟨prependStandardExponents m ell.val.val, strictMono_prependStandardExponents ell.val.property⟩,
      (mem_increasingExponentsOfDegree _).mpr (by
        rw [exponentDegree_prependStandardExponents]
        exact (mem_increasingExponentsOfDegree ell.val).mp ell.property)⟩
  inj' := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    have he := congrArg (fun e : increasingExponentsOfDegree (m+n) r =>
      e.val.val (i.natAdd m)) h
    change prependStandardExponents m a.val.val (i.natAdd m) =
      prependStandardExponents m b.val.val (i.natAdd m) at he
    simpa only [prependStandardExponents_natAdd, Nat.add_left_cancel_iff] using he

@[simp] theorem prependExponentDegreeEmbedding_val {m n r : ℕ}
    (ell : increasingExponentsOfDegree n r) :
    (prependExponentDegreeEmbedding m n r ell).val.val = prependStandardExponents m ell.val.val :=
  rfl

theorem mem_range_prependExponentDegreeEmbedding {m n r : ℕ}
    (ell : increasingExponentsOfDegree (m+n) r) :
    ell ∈ Set.range (prependExponentDegreeEmbedding m n r) ↔
      ∀ i : Fin m, ell.val.val (i.castAdd n) = i.val := by
  constructor
  · rintro ⟨u, rfl⟩ i
    simp
  · intro h
    have he := prependStandardExponents_shiftedHighExponents ell.val.property h
    let u : IncreasingExponents n :=
      ⟨shiftedHighExponents ell.val.val, shiftedHighExponents_strictMono ell.val.property⟩
    have hd : exponentDegree u.val = r := by
      rw [← exponentDegree_prependStandardExponents (m := m), show prependStandardExponents m u.val = ell.val.val from he]
      exact (mem_increasingExponentsOfDegree ell.val).mp ell.property
    refine ⟨⟨u, (mem_increasingExponentsOfDegree u).mpr hd⟩, ?_⟩
    exact Subtype.ext (Subtype.ext he)

theorem schurExponentialCoefficient_prependExponentDegreeEmbedding {m n r : ℕ}
    (ell : increasingExponentsOfDegree n r) :
    schurExponentialCoefficient (prependExponentDegreeEmbedding m n r ell).val =
      schurExponentialCoefficient ell.val :=
  det_factorialCoefficient_prependStandardExponents ell.val.val

theorem factorialAlternantRatio_prependExponentDegreeEmbedding {m n r : ℕ}
    (ell : increasingExponentsOfDegree n r) :
    factorialAlternantRatio (prependExponentDegreeEmbedding m n r ell).val.val =
      (∏ i : Fin n, ((i.val + m).factorial : ℝ)) /
        ∏ i : Fin n, ((ell.val.val i + m).factorial : ℝ) := by
  rw [factorialAlternantRatio_eq (prependExponentDegreeEmbedding m n r ell).val.property]
  simpa only [prependExponentDegreeEmbedding_val, Nat.add_comm m] using
    factorialProductRatio_prependStandardExponents (K := ℝ) (m := m) ell.val.val

/-- The inner Haar factor after division by the Taylor and central phase factors. -/
def innerSchurCoefficient {d r : ℕ} (ell : increasingExponentsOfDegree d r) : ℂ :=
  (schurExponentialCoefficient ell.val : ℂ)^2 /
    ((schurDimension ell.val : ℂ) * (2 : ℂ)^(2*r))

theorem TensorPowerSchurCharacterData.inner_balanced_eq_schurSum {d r : ℕ}
    (H : TensorPowerSchurCharacterData d r) (B : CMatrix d d) :
    (∫ U : Matrix.unitaryGroup (Fin d) ℂ, (B * U.val).trace ^ r *
        star ((B * U.val).trace ^ r) ∂unitaryHaar d) /
      ((2 : ℂ)^(2*r) * (r.factorial : ℂ)^2) =
        ∑ ell : increasingExponentsOfDegree d r, innerSchurCoefficient ell *
          (singleAlternant (fun j z => z ^ ell.val.val j)
            (ascendingEigenvalues (⟨B * Bᴴ, Matrix.posSemidef_self_mul_conjTranspose B⟩ :
              PSDMatrix d)).val : ℂ) := by
  rw [H.decomposition.integral_trace_pow_mul_star_trace_pow, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ell _
  have hn : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdim : (H.decomposition.dimension ell : ℂ) = (schurDimension ell.val : ℂ) := by
    exact_mod_cast H.dimension_eq ell
  have hmult : (H.decomposition.multiplicity ell : ℂ) =
      (r.factorial : ℂ) * (schurExponentialCoefficient ell.val : ℂ) := by
    exact_mod_cast H.multiplicity_eq ell
  simp only [Matrix.star_eq_conjTranspose]
  change (H.decomposition.multiplicity ell : ℂ)^2 *
      (H.decomposition.matrixHom ell
        (⟨B * Bᴴ, Matrix.posSemidef_self_mul_conjTranspose B⟩ : PSDMatrix d).val).trace /
        (H.decomposition.dimension ell : ℂ) / _ = _
  rw [H.trace_psd_eq_singleAlternant, hdim, hmult, innerSchurCoefficient]
  field_simp

/-- At a padded ordered spectrum the degree-r rank-(m+n) sum keeps exactly
the padded images of the rank-n indices. This statement includes repeated zeros. -/
theorem schurSum_prependZero {m n r : ℕ} (x : ClosedChamber n) :
    (∑ ell : increasingExponentsOfDegree (m+n) r, innerSchurCoefficient ell *
      (singleAlternant (fun j z => z ^ ell.val.val j) (prependZeroRow m x.val) : ℂ)) =
    ∑ ell : increasingExponentsOfDegree n r,
      innerSchurCoefficient (prependExponentDegreeEmbedding m n r ell) *
        (singleAlternant (fun j z => z ^ ell.val.val j) x.val : ℂ) := by
  let e := prependExponentDegreeEmbedding m n r
  let f (ell : increasingExponentsOfDegree (m+n) r) : ℂ :=
    innerSchurCoefficient ell *
      (singleAlternant (fun j z => z ^ ell.val.val j) (prependZeroRow m x.val) : ℂ)
  have hzero (ell : increasingExponentsOfDegree (m+n) r)
      (h : ell ∉ Finset.univ.map e) : f ell = 0 := by
    have hn : ell ∉ Set.range e := by
      rintro ⟨u, hu⟩
      exact h (Finset.mem_map.mpr ⟨u, Finset.mem_univ u, hu⟩)
    have hp := fun hs => hn ((mem_range_prependExponentDegreeEmbedding ell).mpr hs)
    dsimp only [f]
    rw [singleAlternant_monomials_prependZero_eq_zero _ ell.val.property x.val hp,
      Complex.ofReal_zero, mul_zero]
  change (∑ ell, f ell) = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) (fun ell _ h => hzero ell h),
    Finset.sum_map]
  apply Finset.sum_congr rfl
  intro ell _
  dsimp only [Function.comp_apply, f, e, prependExponentDegreeEmbedding_val]
  rw [singleAlternant_monomials_prependStandardExponents_closed _ ell.val.property
    x.property.1 x.property.2]

/-- The outer Haar integral is the usual conjugation average in the smaller
unitary group, and hence divides by its irreducible dimension. -/
theorem TensorPowerSchurCharacterData.integral_rectangularHaarInnerGram_schur_eq
    {k n r : ℕ} (H : TensorPowerSchurCharacterData n r) (M A : CMatrix k n)
    (ell : increasingExponentsOfDegree n r) :
    (∫ V : Matrix.unitaryGroup (Fin n) ℂ,
      (singleAlternant (fun j z => z ^ ell.val.val j)
        (ascendingEigenvalues (rectangularHaarInnerGram M A V)).val : ℂ) ∂unitaryHaar n) =
      (singleAlternant (fun j z => z ^ ell.val.val j) (ascendingEigenvalues (gram A)).val : ℂ) *
        (singleAlternant (fun j z => z ^ ell.val.val j) (ascendingEigenvalues (gram M)).val : ℂ) /
          (schurDimension ell.val : ℂ) := by
  let D := H.decomposition
  let τ := D.unitaryHom ell
  letI : Representation.IsIrreducible (representation τ) := D.irreducible ell
  simp_rw [← H.trace_psd_eq_singleAlternant]
  have htrace (V : Matrix.unitaryGroup (Fin n) ℂ) :
      (D.matrixHom ell (rectangularHaarInnerGram M A V).val).trace =
        ((D.matrixHom ell (gram M).val) * ((τ V).valᴴ * (D.matrixHom ell (gram A).val) *
          (τ V).val)).trace := by
    rw [trace_map_rectangularHaarInnerGram]
    simp only [← Matrix.star_eq_conjTranspose, D.map_star, D.restrict_unitary, τ]
  change (∫ V, (D.matrixHom ell (rectangularHaarInnerGram M A V).val).trace ∂unitaryHaar n) = _
  simp_rw [htrace]
  have hstar (V : Matrix.unitaryGroup (Fin n) ℂ) :
      ((τ V⁻¹).val : CMatrix (D.dimension ell) (D.dimension ell)) = (τ V).valᴴ := by
    rw [map_inv]
    rfl
  rw [← integral_inv_eq_self]
  simp_rw [hstar, Matrix.conjTranspose_conjTranspose, ← Matrix.star_eq_conjTranspose]
  rw [unitaryHaar_integral_trace_conjugation n τ (D.continuous ell)]
  rw [show (D.dimension ell : ℂ) = (schurDimension ell.val : ℂ) by
    exact_mod_cast H.dimension_eq ell]

/-- Continuity of the outer integrand follows from the matrix coefficient
realization, including at repeated eigenvalues. -/
theorem TensorPowerSchurCharacterData.integrable_rectangularHaarInnerGram_schur
    {k n r : ℕ} (H : TensorPowerSchurCharacterData n r) (M A : CMatrix k n)
    (ell : increasingExponentsOfDegree n r) :
    Integrable (fun V : Matrix.unitaryGroup (Fin n) ℂ =>
      (singleAlternant (fun j z => z ^ ell.val.val j)
        (ascendingEigenvalues (rectangularHaarInnerGram M A V)).val : ℂ)) (unitaryHaar n) := by
  let D := H.decomposition
  let τ := D.unitaryHom ell
  have hτ := D.continuous ell
  have hcont : Continuous (fun V : Matrix.unitaryGroup (Fin n) ℂ =>
        ((D.matrixHom ell (gram M).val) * ((τ V).valᴴ * (D.matrixHom ell (gram A).val) *
          (τ V).val)).trace) := by
    exact (continuous_const.matrix_mul (((hτ.matrix_conjTranspose).matrix_mul continuous_const).matrix_mul hτ)).matrix_trace
  have heq (V : Matrix.unitaryGroup (Fin n) ℂ) :
      (singleAlternant (fun j z => z ^ ell.val.val j)
        (ascendingEigenvalues (rectangularHaarInnerGram M A V)).val : ℂ) =
        ((D.matrixHom ell (gram M).val) * ((τ V).valᴴ * (D.matrixHom ell (gram A).val) *
          (τ V).val)).trace := by
    rw [← H.trace_psd_eq_singleAlternant]
    change (D.matrixHom ell (rectangularHaarInnerGram M A V).val).trace = _
    rw [trace_map_rectangularHaarInnerGram]
    simp only [← Matrix.star_eq_conjTranspose, D.map_star, D.restrict_unitary, τ]
  simpa only [heq] using
    (hcont.integrable_of_hasCompactSupport (μ := unitaryHaar n) (HasCompactSupport.of_compactSpace _))

end MatrixBMDrift.CompactHaarSchur
