module

public import MatrixBMDrift.UnitaryHaar
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap





















@[expose] public section

open MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise

namespace MatrixBMDrift.CompactHaarSchur
noncomputable section

variable {G : Type*} [Group G]
variable {m n : ℕ}

local instance matrixContinuousENorm (a b : ℕ) :
    ContinuousENorm (Matrix (Fin a) (Fin b) ℂ) :=
  inferInstanceAs (ContinuousENorm (Fin a → Fin b → ℂ))

/-- The ordinary complex representation underlying a unitary matrix representation. -/
def representation (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ) :
    Representation ℂ G (Fin n → ℂ) where
  toFun g := Matrix.toLin' (ρ g : Matrix (Fin n) (Fin n) ℂ)
  map_one' := by change Matrix.toLin' _ = LinearMap.id; simp
  map_mul' g h := by simp [Matrix.toLin'_mul, Module.End.mul_eq_comp]

/-- Haar average of a rectangular operator between two unitary representations. -/
def average [MeasurableSpace G] (μ : Measure G)
    (ρ : G →* Matrix.unitaryGroup (Fin m) ℂ)
    (σ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (T : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  ∫ g, (ρ g : Matrix (Fin m) (Fin m) ℂ) * T * star (σ g : Matrix (Fin n) (Fin n) ℂ) ∂μ

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (ρ : G →* Matrix.unitaryGroup (Fin m) ℂ)
    (σ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (hρ : Continuous fun g => (ρ g : Matrix (Fin m) (Fin m) ℂ))
    (hσ : Continuous fun g => (σ g : Matrix (Fin n) (Fin n) ℂ))
    (T : Matrix (Fin m) (Fin n) ℂ)

omit [IsTopologicalGroup G] [μ.IsMulLeftInvariant] in
include hρ hσ in
lemma integrable_orbit :
    Integrable (fun g => (ρ g : Matrix (Fin m) (Fin m) ℂ) * T *
      star (σ g : Matrix (Fin n) (Fin n) ℂ)) μ := by
  exact ((hρ.matrix_mul continuous_const).matrix_mul hσ.star).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

include hρ hσ in
/-- Left translation fixes the averaged operator under the diagonal action. -/
theorem average_fixed (h : G) :
    (ρ h : Matrix (Fin m) (Fin m) ℂ) * average μ ρ σ T *
      star (σ h : Matrix (Fin n) (Fin n) ℂ) = average μ ρ σ T := by
  let L : Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin n) ℂ :=
    (mulRightLinearMap (Fin m) ℂ (star (σ h : Matrix (Fin n) (Fin n) ℂ))).comp
      (mulLeftLinearMap (Fin n) ℂ (ρ h : Matrix (Fin m) (Fin m) ℂ))
  have hL := L.toContinuousLinearMap.integral_comp_comm (integrable_orbit μ ρ σ hρ hσ T)
  change (∫ g, L ((ρ g : Matrix (Fin m) (Fin m) ℂ) * T *
    star (σ g : Matrix (Fin n) (Fin n) ℂ)) ∂μ) = L (average μ ρ σ T) at hL
  change L (average μ ρ σ T) = average μ ρ σ T
  rw [← hL]
  change (∫ g, (ρ h : Matrix (Fin m) (Fin m) ℂ) *
    ((ρ g : Matrix (Fin m) (Fin m) ℂ) * T * star (σ g : Matrix (Fin n) (Fin n) ℂ)) *
    star (σ h : Matrix (Fin n) (Fin n) ℂ) ∂μ) = _
  calc
    _ = ∫ g, (ρ (h * g) : Matrix (Fin m) (Fin m) ℂ) * T *
        star (σ (h * g) : Matrix (Fin n) (Fin n) ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with g
      simp only [map_mul, Submonoid.coe_mul, star_mul]
      simp only [Matrix.mul_assoc]
    _ = average μ ρ σ T := by
      exact integral_mul_left_eq_self (μ := μ)
        (fun g => (ρ g : Matrix (Fin m) (Fin m) ℂ) * T *
          star (σ g : Matrix (Fin n) (Fin n) ℂ)) h

include hρ hσ in
/-- The average really intertwines the two representations. -/
theorem average_intertwines (h : G) :
    average μ ρ σ T * (σ h : Matrix (Fin n) (Fin n) ℂ) =
      (ρ h : Matrix (Fin m) (Fin m) ℂ) * average μ ρ σ T := by
  have H := congrArg (fun A : Matrix (Fin m) (Fin n) ℂ =>
      A * (σ h : Matrix (Fin n) (Fin n) ℂ)) (average_fixed μ ρ σ hρ hσ T h)
  simpa only [Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.mul_one] using H.symm

/-- The Haar average bundled as a Mathlib representation intertwiner. -/
def averageIntertwiningMap : Representation.IntertwiningMap (representation σ) (representation ρ) where
  toLinearMap := Matrix.toLin' (average μ ρ σ T)
  isIntertwining' h := by
    change (Matrix.toLin' (average μ ρ σ T)).comp (Matrix.toLin' _) =
      (Matrix.toLin' _).comp (Matrix.toLin' (average μ ρ σ T))
    simpa only [← Matrix.toLin'_mul] using
      congrArg Matrix.toLin' (average_intertwines μ ρ σ hρ hσ T h)

include hρ hσ in
/-- Inequivalent irreducibles have zero rectangular Haar average. -/
theorem average_eq_zero
    [Representation.IsIrreducible (representation ρ)]
    [Representation.IsIrreducible (representation σ)]
    [IsEmpty (Representation.Equiv (representation σ) (representation ρ))] :
    average μ ρ σ T = 0 := by
  have H : averageIntertwiningMap μ ρ σ hρ hσ T = 0 := Subsingleton.elim _ _
  apply Matrix.toLin'.injective
  simpa only [averageIntertwiningMap, Representation.IntertwiningMap.zero_toLinearMap, map_zero] using
    congrArg Representation.IntertwiningMap.toLinearMap H

/-- Schur's lemma over the algebraically closed field `ℂ`, applied to the actual Haar average. -/
theorem average_isScalar
    (τ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (hτ : Continuous fun g => (τ g : Matrix (Fin n) (Fin n) ℂ))
    [Representation.IsIrreducible (representation τ)]
    (S : Matrix (Fin n) (Fin n) ℂ) :
    ∃ c : ℂ, average μ τ τ S = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := representation τ)).2
      (averageIntertwiningMap μ τ τ hτ hτ S)
  refine ⟨c, Matrix.toLin'.injective ?_⟩
  have H := congrArg Representation.IntertwiningMap.toLinearMap hc
  change c • (LinearMap.id : (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ) =
    Matrix.toLin' (average μ τ τ S) at H
  simpa only [map_smul, Matrix.toLin'_one] using H.symm

omit [IsTopologicalGroup G] [μ.IsMulLeftInvariant] in
/-- Conjugation averaging preserves trace because Haar measure has total mass one. -/
theorem trace_average
    (τ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (hτ : Continuous fun g => (τ g : Matrix (Fin n) (Fin n) ℂ))
    (S : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (average μ τ τ S) = Matrix.trace S := by
  have H := (Matrix.traceLinearMap (Fin n) ℂ ℂ).toContinuousLinearMap.integral_comp_comm
    (integrable_orbit μ τ τ hτ hτ S)
  change (∫ g, Matrix.trace ((τ g : Matrix (Fin n) (Fin n) ℂ) * S *
    star (τ g : Matrix (Fin n) (Fin n) ℂ)) ∂μ) = Matrix.trace (average μ τ τ S) at H
  rw [← H]
  calc
    _ = ∫ _g : G, Matrix.trace S ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with g
      rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
    _ = Matrix.trace S := by simp

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- An irreducible matrix representation necessarily has positive dimension. -/
theorem dimension_ne_zero
    (τ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    [Representation.IsIrreducible (representation τ)] : n ≠ 0 := by
  intro hn
  have hbot : (⊥ : Subrepresentation (representation τ)) = ⊤ := by
    apply Subrepresentation.toSubmodule_injective
    apply Submodule.ext
    intro v
    have hv : v = 0 := by
      funext i
      exact (Nat.not_lt_zero i.val (hn ▸ i.isLt)).elim
    simp [hv]
  exact bot_ne_top hbot

/-- The exact normalized Schur average in positive dimension. -/
theorem average_eq_trace_div_dim
    (τ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (hτ : Continuous fun g => (τ g : Matrix (Fin n) (Fin n) ℂ))
    [Representation.IsIrreducible (representation τ)]
    (S : Matrix (Fin n) (Fin n) ℂ) :
    average μ τ τ S = (Matrix.trace S / (n : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  obtain ⟨c, hc⟩ := average_isScalar μ τ hτ S
  have ht := trace_average μ τ hτ S
  rw [hc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at ht
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (dimension_ne_zero τ)
  have hct : c = Matrix.trace S / (n : ℂ) := (eq_div_iff hn').mpr ht
  simpa [hct] using hc

/-- Evaluation at a matrix entry as a complex linear map. -/
def entryLinearMap (i : Fin m) (j : Fin n) : Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ] ℂ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsTopologicalGroup G] [μ.IsMulLeftInvariant] in
include hρ hσ in
/-- Averaging a matrix unit extracts the corresponding product of matrix coefficients. -/
theorem average_single_entry (i a : Fin m) (j b : Fin n) :
    average μ ρ σ (Matrix.single a b (1 : ℂ)) i j =
      ∫ g, (ρ g : Matrix (Fin m) (Fin m) ℂ) i a *
        star ((σ g : Matrix (Fin n) (Fin n) ℂ) j b) ∂μ := by
  have H := (entryLinearMap i j).toContinuousLinearMap.integral_comp_comm
    (integrable_orbit μ ρ σ hρ hσ (Matrix.single a b (1 : ℂ)))
  change (∫ g, ((ρ g : Matrix (Fin m) (Fin m) ℂ) * Matrix.single a b (1 : ℂ) *
    star (σ g : Matrix (Fin n) (Fin n) ℂ)) i j ∂μ) =
      average μ ρ σ (Matrix.single a b (1 : ℂ)) i j at H
  rw [← H]
  apply integral_congr_ae
  filter_upwards [] with g
  simp [Matrix.mul_apply, Matrix.single_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, ite_and]

include hρ hσ in
/-- Exact matrix coefficient orthogonality between inequivalent irreducibles. -/
theorem matrix_coefficient_orthogonality_of_inequivalent
    [Representation.IsIrreducible (representation ρ)]
    [Representation.IsIrreducible (representation σ)]
    [IsEmpty (Representation.Equiv (representation σ) (representation ρ))]
    (i a : Fin m) (j b : Fin n) :
    (∫ g, (ρ g : Matrix (Fin m) (Fin m) ℂ) i a *
      star ((σ g : Matrix (Fin n) (Fin n) ℂ) j b) ∂μ) = 0 := by
  rw [← average_single_entry μ ρ σ hρ hσ i a j b,
    average_eq_zero μ ρ σ hρ hσ]
  rfl

/-- Exact matrix coefficient orthogonality within one irreducible representation. -/
theorem matrix_coefficient_orthogonality
    (τ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (hτ : Continuous fun g => (τ g : Matrix (Fin n) (Fin n) ℂ))
    [Representation.IsIrreducible (representation τ)]
    (i a j b : Fin n) :
    (∫ g, (τ g : Matrix (Fin n) (Fin n) ℂ) i a *
      star ((τ g : Matrix (Fin n) (Fin n) ℂ) j b) ∂μ) =
      if i = j ∧ a = b then (n : ℂ)⁻¹ else 0 := by
  rw [← average_single_entry μ τ τ hτ hτ i a j b,
    average_eq_trace_div_dim μ τ hτ]
  by_cases hij : i = j <;> by_cases hab : a = b
  · subst j; subst b
    simp [Matrix.trace_single_eq_same]
  · simp [hij, hab]
  · simp [Matrix.smul_apply, hij]
  · simp [Matrix.smul_apply, hij]

omit [IsTopologicalGroup G] [μ.IsMulLeftInvariant] in
include hρ hσ in
/-- The character product is a finite sum of diagonal matrix coefficient products. -/
theorem integral_trace_mul_star_trace :
    (∫ g, Matrix.trace (ρ g : Matrix (Fin m) (Fin m) ℂ) *
      star (Matrix.trace (σ g : Matrix (Fin n) (Fin n) ℂ)) ∂μ) =
      ∑ i : Fin m, ∑ j : Fin n, ∫ g,
        (ρ g : Matrix (Fin m) (Fin m) ℂ) i i *
          star ((σ g : Matrix (Fin n) (Fin n) ℂ) j j) ∂μ := by
  have hf (i : Fin m) (j : Fin n) : Integrable (fun g =>
      (ρ g : Matrix (Fin m) (Fin m) ℂ) i i *
        star ((σ g : Matrix (Fin n) (Fin n) ℂ) j j)) μ :=
    ((hρ.matrix_elem i i).mul (hσ.matrix_elem j j).star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [Matrix.trace, Matrix.diag_apply, star_sum]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hf i j))]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_finsetSum _ (fun j _ => hf i j)

include hρ hσ in
/-- Character orthogonality for inequivalent complex irreducible unitary representations. -/
theorem character_orthogonality_of_inequivalent
    [Representation.IsIrreducible (representation ρ)]
    [Representation.IsIrreducible (representation σ)]
    [IsEmpty (Representation.Equiv (representation σ) (representation ρ))] :
    (∫ g, Matrix.trace (ρ g : Matrix (Fin m) (Fin m) ℂ) *
      star (Matrix.trace (σ g : Matrix (Fin n) (Fin n) ℂ)) ∂μ) = 0 := by
  rw [integral_trace_mul_star_trace μ ρ σ hρ hσ]
  simp only [matrix_coefficient_orthogonality_of_inequivalent μ ρ σ hρ hσ,
    Finset.sum_const_zero]

/-- An irreducible character has squared `L²` norm one for Haar probability. -/
theorem character_orthonormality
    (τ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (hτ : Continuous fun g => (τ g : Matrix (Fin n) (Fin n) ℂ))
    [Representation.IsIrreducible (representation τ)] :
    (∫ g, Matrix.trace (τ g : Matrix (Fin n) (Fin n) ℂ) *
      star (Matrix.trace (τ g : Matrix (Fin n) (Fin n) ℂ)) ∂μ) = 1 := by
  rw [integral_trace_mul_star_trace μ τ τ hτ hτ]
  simp only [matrix_coefficient_orthogonality μ τ hτ, and_self]
  simp [Nat.cast_ne_zero.mpr (dimension_ne_zero τ)]

/-- The conjugation trace factor appearing in the double-unitary Schur average. -/
theorem integral_trace_conjugation
    (τ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (hτ : Continuous fun g => (τ g : Matrix (Fin n) (Fin n) ℂ))
    [Representation.IsIrreducible (representation τ)]
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    (∫ g, Matrix.trace (B * ((τ g : Matrix (Fin n) (Fin n) ℂ) * A *
      star (τ g : Matrix (Fin n) (Fin n) ℂ))) ∂μ) =
        Matrix.trace A * Matrix.trace B / (n : ℂ) := by
  let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
    (Matrix.traceLinearMap (Fin n) ℂ ℂ).comp (mulLeftLinearMap (Fin n) ℂ B)
  have H := L.toContinuousLinearMap.integral_comp_comm (integrable_orbit μ τ τ hτ hτ A)
  change (∫ g, Matrix.trace (B * ((τ g : Matrix (Fin n) (Fin n) ℂ) * A *
      star (τ g : Matrix (Fin n) (Fin n) ℂ))) ∂μ) =
        Matrix.trace (B * average μ τ τ A) at H
  rw [H, average_eq_trace_div_dim μ τ hτ, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, smul_eq_mul]
  ring

/-- A direct consumer with the repository's normalized Haar probability on `U(d)`. -/
theorem unitaryHaar_average_eq_trace_div_dim (d : ℕ)
    (τ : Matrix.unitaryGroup (Fin d) ℂ →* Matrix.unitaryGroup (Fin n) ℂ)
    (hτ : Continuous fun g => (τ g : Matrix (Fin n) (Fin n) ℂ))
    [Representation.IsIrreducible (representation τ)]
    (S : Matrix (Fin n) (Fin n) ℂ) :
    average (unitaryHaar d) τ τ S =
      (Matrix.trace S / (n : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) :=
  average_eq_trace_div_dim (unitaryHaar d) τ hτ S

/-- Matrix coefficients on the actual unitary group, with Haar mass exactly one. -/
theorem unitaryHaar_matrix_coefficient_orthogonality (d : ℕ)
    (τ : Matrix.unitaryGroup (Fin d) ℂ →* Matrix.unitaryGroup (Fin n) ℂ)
    (hτ : Continuous fun g => (τ g : Matrix (Fin n) (Fin n) ℂ))
    [Representation.IsIrreducible (representation τ)]
    (i a j b : Fin n) :
    (∫ g, (τ g : Matrix (Fin n) (Fin n) ℂ) i a *
      star ((τ g : Matrix (Fin n) (Fin n) ℂ) j b) ∂unitaryHaar d) =
      if i = j ∧ a = b then (n : ℂ)⁻¹ else 0 :=
  matrix_coefficient_orthogonality (unitaryHaar d) τ hτ i a j b

/-- The irreducible character integral with the repository's normalized Haar measure. -/
theorem unitaryHaar_character_orthonormality (d : ℕ)
    (τ : Matrix.unitaryGroup (Fin d) ℂ →* Matrix.unitaryGroup (Fin n) ℂ)
    (hτ : Continuous fun g => (τ g : Matrix (Fin n) (Fin n) ℂ))
    [Representation.IsIrreducible (representation τ)] :
    (∫ g, Matrix.trace (τ g : Matrix (Fin n) (Fin n) ℂ) *
      star (Matrix.trace (τ g : Matrix (Fin n) (Fin n) ℂ)) ∂unitaryHaar d) = 1 :=
  character_orthonormality (unitaryHaar d) τ hτ

/-- The double-unitary conjugation factor specialized to Haar probability on `U(d)`. -/
theorem unitaryHaar_integral_trace_conjugation (d : ℕ)
    (τ : Matrix.unitaryGroup (Fin d) ℂ →* Matrix.unitaryGroup (Fin n) ℂ)
    (hτ : Continuous fun g => (τ g : Matrix (Fin n) (Fin n) ℂ))
    [Representation.IsIrreducible (representation τ)]
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    (∫ g, Matrix.trace (B * ((τ g : Matrix (Fin n) (Fin n) ℂ) * A *
      star (τ g : Matrix (Fin n) (Fin n) ℂ))) ∂unitaryHaar d) =
        Matrix.trace A * Matrix.trace B / (n : ℂ) :=
  integral_trace_conjugation (unitaryHaar d) τ hτ A B

/-- Inequivalent irreducible characters are orthogonal for normalized Haar on `U(d)`. -/
theorem unitaryHaar_character_orthogonality_of_inequivalent (d : ℕ)
    (ρ : Matrix.unitaryGroup (Fin d) ℂ →* Matrix.unitaryGroup (Fin m) ℂ)
    (σ : Matrix.unitaryGroup (Fin d) ℂ →* Matrix.unitaryGroup (Fin n) ℂ)
    (hρ : Continuous fun g => (ρ g : Matrix (Fin m) (Fin m) ℂ))
    (hσ : Continuous fun g => (σ g : Matrix (Fin n) (Fin n) ℂ))
    [Representation.IsIrreducible (representation ρ)]
    [Representation.IsIrreducible (representation σ)]
    [IsEmpty (Representation.Equiv (representation σ) (representation ρ))] :
    (∫ g, Matrix.trace (ρ g : Matrix (Fin m) (Fin m) ℂ) *
      star (Matrix.trace (σ g : Matrix (Fin n) (Fin n) ℂ)) ∂unitaryHaar d) = 0 :=
  character_orthogonality_of_inequivalent (unitaryHaar d) ρ σ hρ hσ

end
end MatrixBMDrift.CompactHaarSchur
