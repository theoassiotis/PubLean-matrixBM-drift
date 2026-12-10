module

public import MatrixBMDrift.UnitaryHaarPhaseMoments
public import MatrixBMDrift.UnitaryTensorHaarDecomposition
public import MatrixBMDrift.RectangularBessel
public import Mathlib.MeasureTheory.Integral.Prod

/-! The trace algebra for the two orbital integrals. In the double integral,
the first Haar integration sees the padded spectrum of a smaller Gram matrix.
Cyclicity moves its surviving character to an ordinary unitary conjugation. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Matrix MeasureTheory
open scoped BigOperators Matrix ComplexOrder
open MatrixBMDrift.UnitaryPolynomialRepresentation

namespace MatrixBMDrift.CompactHaarSchur

/-- A full-matrix monoid hom preserves traces along unitary conjugation. -/
theorem trace_map_spectralConjugate {d q : ℕ} (π : CMatrix d d →* CMatrix q q)
    (V : Matrix.unitaryGroup (Fin d) ℂ) (X : PSDMatrix d) :
    (π (spectralConjugate V X).val).trace = (π X.val).trace := by
  change (π (V.val * X.val * V.valᴴ)).trace = _
  rw [map_mul, map_mul, Matrix.trace_mul_cycle]
  have hV : V.valᴴ * V.val = 1 := Matrix.mem_unitaryGroup_iff'.mp V.property
  rw [← map_mul, hV, map_one, Matrix.one_mul]

/-- A matrix representation character at a PSD matrix is determined by its
value on the diagonal of the actual ordered eigenvalues. -/
theorem trace_map_eq_ascendingEigenvalues {d q : ℕ} (π : CMatrix d d →* CMatrix q q)
    (X : PSDMatrix d) :
    (π X.val).trace =
      (π (Matrix.diagonal fun i => ((ascendingEigenvalues X).val i : ℂ))).trace := by
  let x := ascendingEigenvalues X
  obtain ⟨V, hV⟩ := (ascendingEigenvalues_eq_iff_unitary_conjugate (spectralDiagonal x) X).mp
    (ascendingEigenvalues_spectralDiagonal x)
  have he : (π X.val).trace = (π (spectralDiagonal x).val).trace := by
    rw [← hV, trace_map_spectralConjugate]
  exact he

/-- Each single-orbit Taylor coefficient is the balanced Schur moment of the
Gram matrix, with both the central-circle and Taylor factorials included. -/
theorem unitaryOrbitMoment_square_of_decomposition {d r : ℕ} {κ : Type*} [Fintype κ]
    (D : TensorPowerIrreducibleTraceDecomposition d r κ) (B : CMatrix d d) :
    ((unitaryOrbitMoment B (1 : CMatrix d d) (2*r) / ((2*r).factorial : ℝ) : ℝ) : ℂ) =
      (∑ i, (D.multiplicity i : ℂ) ^ 2 *
        (D.matrixHom i (gram B).val).trace / (D.dimension i : ℂ)) /
          ((2 : ℂ)^(2*r) * (r.factorial : ℂ)^2) := by
  let Z : Matrix.unitaryGroup (Fin d) ℂ → ℂ := fun U => (Bᴴ * U.val).trace
  have hc : Continuous Z := by unfold Z; fun_prop
  have hZ := trace_mul_phaseUnitary d Bᴴ
  rw [Complex.ofReal_div, Complex.ofReal_natCast]
  simp only [unitaryOrbitMoment, orbitTrace, Matrix.mul_one]
  change (↑((∫ U, (Z U).re ^ (2*r) ∂unitaryHaar d) : ℝ) : ℂ) / ((2*r).factorial : ℂ) = _
  rw [integral_unitaryHaar_real_moment_div_factorial d r Z hc hZ]
  unfold Z
  rw [D.integral_trace_pow_mul_star_trace_pow]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, gram]

/-- Fubini and the central phase average extract the exact balanced inner
coefficient from the rectangular even Taylor moment. -/
theorem doubleUnitaryOrbitMoment_balanced {k n : ℕ} (M A : CMatrix k n) (r : ℕ) :
    ((doubleUnitaryOrbitMoment M A (2*r) / ((2*r).factorial : ℝ) : ℝ) : ℂ) =
      (∫ V : Matrix.unitaryGroup (Fin n) ℂ,
        ∫ U : Matrix.unitaryGroup (Fin k) ℂ,
          ((A * V.val * Mᴴ * U.val).trace)^r *
            star (((A * V.val * Mᴴ * U.val).trace)^r) ∂unitaryHaar k ∂unitaryHaar n) /
        ((2 : ℂ)^(2*r) * (r.factorial : ℂ)^2) := by
  let F := fun p => doubleOrbitTrace M A p ^ (2*r)
  have hF : Continuous F := (continuous_doubleOrbitTrace M A).pow _
  have hI : Integrable F ((unitaryHaar k).prod (unitaryHaar n)) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hswap : doubleUnitaryOrbitMoment M A (2*r) =
      ∫ V, ∫ U, F (U,V) ∂unitaryHaar k ∂unitaryHaar n :=
    integral_prod_symm F hI
  rw [hswap, ← integral_div]
  simp only [← integral_complex_ofReal, Complex.ofReal_div, Complex.ofReal_natCast, ← integral_div]
  apply integral_congr_ae
  filter_upwards [] with V
  let Z : Matrix.unitaryGroup (Fin k) ℂ → ℂ := fun U => (A * V.val * Mᴴ * U.val).trace
  have hc : Continuous Z := by unfold Z; fun_prop
  have hZ := trace_mul_phaseUnitary k (A * V.val * Mᴴ)
  have htrace (U : Matrix.unitaryGroup (Fin k) ℂ) : doubleOrbitTrace M A (U,V) = (Z U).re := by
    unfold doubleOrbitTrace Z
    congr 1
    calc
      _ = ((Mᴴ * U.val) * (A * V.val)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * V.val) * (Mᴴ * U.val)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  simp only [F, htrace, integral_div, integral_complex_ofReal]
  exact integral_unitaryHaar_real_moment_div_factorial k r Z hc hZ

/-- The smaller Gram matrix used in the inner rectangular spectral computation. -/
def rectangularHaarInnerGram {k n : ℕ} (M A : CMatrix k n)
    (V : Matrix.unitaryGroup (Fin n) ℂ) : PSDMatrix n :=
  gram (A * V.val * (gramSection (le_refl n) (gram M))ᴴ)

/-- In the balanced rectangular moment, the spectrum in rank m+n is the
smaller Gram spectrum with exactly m forced zero coordinates prepended. -/
theorem ascendingEigenvalues_double_balanced {m n : ℕ} (M A : CMatrix (m+n) n)
    (V : Matrix.unitaryGroup (Fin n) ℂ) :
    let B := A * V.val * Mᴴ
    ascendingEigenvalues (⟨B * Bᴴ, Matrix.posSemidef_self_mul_conjTranspose B⟩ :
      PSDMatrix (m+n)) =
      prependZeroChamber m (ascendingEigenvalues (rectangularHaarInnerGram M A V)) := by
  let S := gramSection (le_refl n) (gram M)
  let C := A * V.val * Sᴴ
  let B := A * V.val * Mᴴ
  have hS : Sᴴ * S = Mᴴ * M := congrArg Subtype.val (gram_gramSection (le_refl n) (gram M))
  have hB : B * Bᴴ = C * Cᴴ := by
    dsimp only [B, C]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    calc
      _ = (A * V.val) * ((Mᴴ * M) * (A * V.val)ᴴ) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (A * V.val) * ((Sᴴ * S) * (A * V.val)ᴴ) := by rw [hS]
      _ = _ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have heq : (⟨B * Bᴴ, Matrix.posSemidef_self_mul_conjTranspose B⟩ : PSDMatrix (m+n)) =
      ⟨C * Cᴴ, Matrix.posSemidef_self_mul_conjTranspose C⟩ := Subtype.ext hB
  change ascendingEigenvalues (⟨B * Bᴴ, _⟩ : PSDMatrix (m+n)) = _
  rw [heq, ascendingEigenvalues_mulConjTranspose]
  rfl

/-- At the smaller rank, the Gram factors can be cycled so that the outer
Haar variable occurs exactly as a unitary conjugation of the other Gram matrix. -/
theorem trace_map_rectangularHaarInnerGram {k n q : ℕ} (π : CMatrix n n →* CMatrix q q)
    (M A : CMatrix k n) (V : Matrix.unitaryGroup (Fin n) ℂ) :
    (π (rectangularHaarInnerGram M A V).val).trace =
      (π (gram M).val * (π V.valᴴ * π (gram A).val * π V.val)).trace := by
  let S := gramSection (le_refl n) (gram M)
  have hS : Sᴴ * S = Mᴴ * M := congrArg Subtype.val (gram_gramSection (le_refl n) (gram M))
  change (π ((A * V.val * Sᴴ)ᴴ * (A * V.val * Sᴴ))).trace = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have heq : S * (V.valᴴ * Aᴴ) * (A * V.val * Sᴴ) =
      S * (V.valᴴ * (Aᴴ * A) * V.val) * Sᴴ := by simp only [Matrix.mul_assoc]
  rw [heq, map_mul, map_mul, Matrix.trace_mul_cycle, ← map_mul, hS]
  simp only [gram, map_mul]

end MatrixBMDrift.CompactHaarSchur
