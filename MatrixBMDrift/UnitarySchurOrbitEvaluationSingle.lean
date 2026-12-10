module

public import MatrixBMDrift.UnitaryHaarSpectralMoments
public import MatrixBMDrift.UnitaryBesselSchurNormalization
public import MatrixBMDrift.UnitarySchurCharacterIdentification

/-! Confluent evaluation of the indexed tensor characters and the summation
of square single-unitary moments into the normalized Bessel alternant. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Matrix MeasureTheory Filter
open scoped BigOperators Matrix Topology
open MatrixBMDrift.UnitaryPolynomialRepresentation

namespace MatrixBMDrift.CompactHaarSchur

/-- The finite Schur indexing and factorial multiplicities of the actual
degree-r tensor action. The diagonal identity states the ordinary alternant
relation on every complex row, including repeated entries. -/
structure TensorPowerSchurCharacterData (d r : ℕ) where
  decomposition : TensorPowerIrreducibleTraceDecomposition d r (increasingExponentsOfDegree d r)
  multiplicity_eq : ∀ ell : increasingExponentsOfDegree d r,
    (decomposition.multiplicity ell : ℝ) = (r.factorial : ℝ) * schurExponentialCoefficient ell.val
  diagonal_alternant : ∀ (ell : increasingExponentsOfDegree d r) (z : Fin d → ℂ),
    (decomposition.matrixHom ell (Matrix.diagonal z)).trace *
      (Matrix.of fun i j => z i ^ j.val).det =
        (Matrix.of fun i j => z i ^ ell.val.val j).det
  continuous_diagonal_trace : ∀ ell : increasingExponentsOfDegree d r,
    Continuous (fun x : Row d =>
      (decomposition.matrixHom ell (Matrix.diagonal fun i => (x i : ℂ))).trace)

namespace TensorPowerSchurCharacterData

variable {d r : ℕ} (H : TensorPowerSchurCharacterData d r)

/-- The signed-free diagonal identity selects precisely the confluent Schur
value even at a repeated diagonal entry. -/
theorem trace_diagonal_eq_singleAlternant (ell : increasingExponentsOfDegree d r)
    (x : Row d) (hx : Monotone x) :
    (H.decomposition.matrixHom ell (Matrix.diagonal fun i => (x i : ℂ))).trace =
      (singleAlternant (fun j z => z ^ ell.val.val j) x : ℂ) := by
  let F : Row d → ℂ := fun y =>
    (H.decomposition.matrixHom ell (Matrix.diagonal fun i => (y i : ℂ))).trace
  have hstrict (y : Row d) (hy : StrictMono y) :
      F y = (singleAlternant (fun j z => z ^ ell.val.val j) y : ℂ) := by
    have he := H.diagonal_alternant ell (fun i => (y i : ℂ))
    rw [← ofReal_det_monomial y (fun j => j.val), ← ofReal_det_monomial y ell.val.val] at he
    have hv : (Matrix.of fun i j : Fin d => y i ^ j.val).det =
        crossBlockVandermonde y := by
      simpa only [confluenceOrder_eq_zero_of_injective hy.injective, dividedDerivative_zero] using
        det_dividedDerivative_monomials y
    rw [hv] at he
    apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (crossBlockVandermonde_ne_zero y))).mpr at he
    rw [← monomialSchurQuotient_eq_singleAlternant _ _ hy.injective, monomialSchurQuotient,
      Complex.ofReal_div]
    exact he
  have hF : Tendsto (fun ε => F (strictRowApproximation x ε)) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (F x)) :=
    ((H.continuous_diagonal_trace ell).continuousAt.tendsto).comp
      (tendsto_strictRowApproximation x)
  have hG := tendsto_singleAlternant_strictRowApproximation x hx (fun j z => z ^ ell.val.val j)
    (fun _ _ => (contDiff_id.pow _).contDiffAt)
  have hGc := (Complex.continuous_ofReal.continuousAt.tendsto).comp hG
  have he : (fun ε => F (strictRowApproximation x ε)) =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
      (fun ε => (singleAlternant (fun j z => z ^ ell.val.val j) (strictRowApproximation x ε) : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hstrict _ (strictRowApproximation_strictMono x hx hε)
  exact tendsto_nhds_unique (hF.congr' he) hGc

/-- The character at a PSD matrix is the Schur value on its actual ordered spectrum. -/
theorem trace_psd_eq_singleAlternant (ell : increasingExponentsOfDegree d r) (X : PSDMatrix d) :
    (H.decomposition.matrixHom ell X.val).trace =
      (singleAlternant (fun j z => z ^ ell.val.val j) (ascendingEigenvalues X).val : ℂ) := by
  rw [trace_map_eq_ascendingEigenvalues]
  exact H.trace_diagonal_eq_singleAlternant ell _ (ascendingEigenvalues X).property.2

/-- The literal finite representation dimension is the all-one confluent value. -/
theorem dimension_eq (ell : increasingExponentsOfDegree d r) :
    (H.decomposition.dimension ell : ℝ) = schurDimension ell.val := by
  have he := H.trace_diagonal_eq_singleAlternant ell (fun _ => 1) (monotone_const)
  have hm : (Matrix.diagonal fun _ : Fin d => ((1 : ℝ) : ℂ)) = 1 := by
    simp only [Complex.ofReal_one, Matrix.diagonal_one]
  rw [hm, map_one, Matrix.trace_one, Fintype.card_fin] at he
  exact_mod_cast he

include H in
/-- The actual square single-orbit moment equals the degree-r sum of the
normalized Bessel coefficients on a strict Gram spectrum. -/
theorem singleMoment_eq_besselSchurSum (B : CMatrix d d)
    (hx : StrictMono (ascendingEigenvalues (gram B)).val) :
    unitaryOrbitMoment B (1 : CMatrix d d) (2*r) / ((2*r).factorial : ℝ) =
      ∑ ell ∈ increasingExponentsOfDegree d r,
        singleBesselSchurTerm 0 (ascendingEigenvalues (gram B)).val ell / matrixBesselNormalization d := by
  apply Complex.ofReal_injective
  rw [unitaryOrbitMoment_square_of_decomposition H.decomposition, Finset.sum_div]
  simp only [Complex.ofReal_sum, ← Finset.sum_attach (increasingExponentsOfDegree d r)]
  apply Finset.sum_congr rfl
  intro ell _
  have hn : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdim : (H.decomposition.dimension ell : ℂ) = (schurDimension ell.val : ℂ) := by
    exact_mod_cast H.dimension_eq ell
  have hmult : (H.decomposition.multiplicity ell : ℂ) =
      (r.factorial : ℂ) * (schurExponentialCoefficient ell.val : ℂ) := by
    exact_mod_cast H.multiplicity_eq ell
  have hr := (mem_increasingExponentsOfDegree ell.val).mp ell.property
  rw [H.trace_psd_eq_singleAlternant, ← monomialSchurQuotient_eq_singleAlternant _ _ hx.injective,
    hdim, hmult, singleBesselSchurTerm_normalized, hr]
  push_cast
  field_simp

end TensorPowerSchurCharacterData

/-- The square Bessel integral follows by comparing normalized even Taylor
moments degree by degree. The entire infinite Bessel sum is already summable. -/
theorem squareSingleHaarEvaluation_of_schurData {d : ℕ}
    (H : ∀ r, TensorPowerSchurCharacterData d r) (B : CMatrix d d)
    (hx : StrictMono (ascendingEigenvalues (gram B)).val) :
    singleAlternant (fun j : Fin d => matrixBesselColumn j.val) (ascendingEigenvalues (gram B)).val =
      matrixBesselNormalization d * unitaryOrbitWeight B 1 := by
  let x := ascendingEigenvalues (gram B)
  have hv : matrixBesselNormalization d ≠ 0 := (matrixBesselNormalization_pos d).ne'
  have hs := (hasSum_singleBesselSchurTerm 0 x.val hx x.property.1).div_const
    (matrixBesselNormalization d)
  have hp := HasSum.by_exponentDegree hs
  have hsum : (∑' r, ∑ ell ∈ increasingExponentsOfDegree d r,
      singleBesselSchurTerm 0 x.val ell / matrixBesselNormalization d) =
      singleAlternant (fun j : Fin d => matrixBesselColumn j.val) x.val / matrixBesselNormalization d := by
    simpa only [Nat.zero_add, matrixBesselColumn] using! hp.tsum_eq
  rw [unitaryOrbitWeight_eq_tsum_even_moments]
  simp_rw [fun r => (H r).singleMoment_eq_besselSchurSum B hx]
  rw [hsum]
  field_simp
  rfl

end MatrixBMDrift.CompactHaarSchur
