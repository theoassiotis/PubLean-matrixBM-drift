module

public import InfiniteDyson.DenseWegnerResolventScaling
public import InfiniteDyson.DenseWegnerExpectedCountDensity
public import InfiniteDyson.TheoremAFromDenseRegions

/-! Conditional APSSS route to the exact native Dyson input of Lemma 5.13.
The existence of normalized matrix models, their spectral correspondence
with the original finite Dyson law, and the uniform fixed-vector estimate
are separate inputs. No Gaussian matrix law or matrix-to-Dyson identity
is asserted or proved by introducing these interfaces. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal Matrix
namespace InfiniteDyson

/-- The source normalization of the shift of a physical Hermitian matrix. -/
def denseWegnerNormalizedShift (n : ℕ) (t E : ℝ)
    (M : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
    (ω : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ((Real.sqrt ((n : ℝ) * t))⁻¹ : ℂ) • (M ω - (E : ℂ) • 1)

/-- Candidate matrix data at the actual particle count. The fields only
state the displayed matrix properties; a GUE construction must supply
them, and the two probability inputs below remain separate. -/
structure DenseWegnerNormalizedMatrixModel (ξ : Configuration) (t : ℝ) where
  size : ℕ
  mass_eq_size : ξ.mass univ = (size : ℝ≥0∞)
  law : Measure (Matrix (Fin size) (Fin size) ℂ)
  probability : IsProbabilityMeasure law
  physical : Matrix (Fin size) (Fin size) ℂ → Matrix (Fin size) (Fin size) ℂ
  measurable_physical : Measurable physical
  hermitian : ∀ E : ℝ, ∀ᵐ ω ∂law, (denseWegnerNormalizedShift size t E physical ω).IsHermitian
  invertible : ∀ E : ℝ, ∀ᵐ ω ∂law, IsUnit (denseWegnerNormalizedShift size t E physical ω).det

attribute [instance] DenseWegnerNormalizedMatrixModel.probability

namespace DenseWegnerNormalizedMatrixModel

theorem measurable_shift {ξ : Configuration} {t : ℝ}
    (M : DenseWegnerNormalizedMatrixModel ξ t) (E : ℝ) :
    Measurable (denseWegnerNormalizedShift M.size t E M.physical) := by
  apply Measurable.of_eval_matrix
  intro i j
  change Measurable (fun ω => ((Real.sqrt ((M.size : ℝ) * t))⁻¹ : ℂ) *
    (M.physical ω i j - ((E : ℂ) • (1 : Matrix (Fin M.size) (Fin M.size) ℂ)) i j))
  exact measurable_const.mul (M.measurable_physical.eval_matrix.sub measurable_const)

/-- The scaling in the model is exactly the physical centered matrix,
for nonempty size and positive Dyson time. -/
theorem scale_shift_eq {ξ : Configuration} {t : ℝ}
    (M : DenseWegnerNormalizedMatrixModel ξ t) (hn : 0 < M.size) (ht : 0 < t)
    (E : ℝ) (ω : Matrix (Fin M.size) (Fin M.size) ℂ) :
    (Real.sqrt ((M.size : ℝ) * t) : ℂ) • denseWegnerNormalizedShift M.size t E M.physical ω =
      M.physical ω - (E : ℂ) • 1 := by
  have hnR : 0 < (M.size : ℝ) := by exact_mod_cast hn
  have hs : (Real.sqrt ((M.size : ℝ) * t) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (mul_pos hnR ht)))
  unfold denseWegnerNormalizedShift
  rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

end DenseWegnerNormalizedMatrixModel

/-- One family of candidate matrix constructions, for all source rows
and positive times. This is data that must be supplied, not a theorem
asserting existence of a deformed GUE representation. -/
abbrev DenseWegnerMatrixModels := ∀ (ξ : Configuration) (P : ConfigurationLaw),
  ξ.Simple → FiniteDysonLaw ξ P → ∀ t : ℝ, 0 < t → DenseWegnerNormalizedMatrixModel ξ t

/-- Literal correspondence of closed hit events with the original law.
It is deliberately distinct from both matrix construction and inverse
tail estimates. The zero-size case is included. -/
def DenseWegnerMatrixSpectralCorrespondence (models : DenseWegnerMatrixModels) : Prop :=
  ∀ (ξ : Configuration) (P : ConfigurationLaw) (hs : ξ.Simple) (hf : FiniteDysonLaw ξ P)
    (t : ℝ) (ht : 0 < t) (E δ : ℝ), 0 < δ →
    let M := models ξ P hs hf t ht
    P {z | (z t).mass (Icc (E - δ) (E + δ)) ≠ 0} =
      M.law {ω | denseMatrixSpectralHit (M.physical ω - (E : ℂ) • 1) δ}

/-- APSSS Theorem 1's nonzero-vector weak-L1 estimate, with one constant
uniform in the row, size, time, and energy shift. -/
def DenseWegnerUniformVectorTail (models : DenseWegnerMatrixModels) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
    ∀ (ξ : Configuration) (P : ConfigurationLaw) (hs : ξ.Simple) (hf : FiniteDysonLaw ξ P)
      (t : ℝ) (ht : 0 < t) (E : ℝ),
      let M := models ξ P hs hf t ht
      ∀ g : EuclideanSpace ℂ (Fin M.size), g ≠ 0 → ∀ τ : ℝ, 1 ≤ τ →
        M.law {ω | τ * Real.sqrt (M.size : ℝ) * ‖g‖ ≤
          ‖((denseWegnerNormalizedShift M.size t E M.physical ω)⁻¹).toEuclideanLin g‖} ≤
            ENNReal.ofReal (C / τ)

/-- An empty finite matrix has no characteristic-polynomial spectral hit. -/
theorem not_denseMatrixSpectralHit_size_zero
    (A : Matrix (Fin 0) (Fin 0) ℂ) (δ : ℝ) : ¬ denseMatrixSpectralHit A δ := by
  simp [denseMatrixSpectralHit, Matrix.det_isEmpty]

/-- The matrix route yields the literal closed-hit bound for every
actual finite simple Dyson row, including empty rows. -/
theorem denseWegner_closed_hit_bound_of_matrix_inputs
    (models : DenseWegnerMatrixModels)
    (hSpectrum : DenseWegnerMatrixSpectralCorrespondence models)
    {C : ℝ} (hC : 1 ≤ C)
    (hTail : ∀ (ξ : Configuration) (P : ConfigurationLaw) (hs : ξ.Simple) (hf : FiniteDysonLaw ξ P)
      (t : ℝ) (ht : 0 < t) (E : ℝ),
      let M := models ξ P hs hf t ht
      ∀ g : EuclideanSpace ℂ (Fin M.size), g ≠ 0 → ∀ τ : ℝ, 1 ≤ τ →
        M.law {ω | τ * Real.sqrt (M.size : ℝ) * ‖g‖ ≤
          ‖((denseWegnerNormalizedShift M.size t E M.physical ω)⁻¹).toEuclideanLin g‖} ≤
            ENNReal.ofReal (C / τ))
    (ξ : Configuration) (P : ConfigurationLaw) (hs : ξ.Simple) (hf : FiniteDysonLaw ξ P)
    (t : ℝ) (ht : 0 < t) (l r : ℝ) (hlr : l < r) :
    P {z | (z t).mass (Icc l r) ≠ 0} ≤
      ENNReal.ofReal ((C / (2 * denseGaussianProbeProbability)) *
        Real.sqrt ((ξ.mass univ).toReal / t) * (r - l)) := by
  let M := models ξ P hs hf t ht
  let E := (l + r) / 2
  let δ := (r - l) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hleft : E - δ = l := by dsimp [E, δ]; ring
  have hright : E + δ = r := by dsimp [E, δ]; ring
  have hSpec := hSpectrum ξ P hs hf t ht E δ hδ
  change _ = M.law _ at hSpec
  rw [hleft, hright] at hSpec
  rw [hSpec]
  by_cases hn : M.size = 0
  · have he : {ω | denseMatrixSpectralHit (M.physical ω - (E : ℂ) • 1) δ} = ∅ := by
      ext ω
      have hi : IsEmpty (Fin M.size) := by rw [hn]; infer_instance
      simp [denseMatrixSpectralHit, Matrix.det_isEmpty]
    rw [he, measure_empty]
    exact bot_le
  · have hn' : 0 < M.size := Nat.pos_of_ne_zero hn
    have hBound := denseMatrixSpectralHit_brownian_measure_le_of_source_vector_tail
      M.size hn' (denseWegnerNormalizedShift M.size t E M.physical) (M.measurable_shift E)
      (M.hermitian E) (M.invertible E) hC ht hδ (hTail ξ P hs hf t ht E)
    simp_rw [M.scale_shift_eq hn' ht E] at hBound
    have hm : (ξ.mass univ).toReal = (M.size : ℝ) := by rw [M.mass_eq_size]; simp
    rw [hm]
    convert hBound using 1
    congr 1
    dsimp [δ]
    ring

/-- Separate matrix construction, spectral correspondence, and uniform
inverse-tail inputs imply the exact native source input of Lemma 5.13.
The universal constant is `C/(2*p)`, independent of all source data. -/
theorem denseWegnerIntervalInput_of_matrix_inputs
    (models : DenseWegnerMatrixModels)
    (hSpectrum : DenseWegnerMatrixSpectralCorrespondence models)
    (hTail : DenseWegnerUniformVectorTail models) : DenseWegnerIntervalInput := by
  obtain ⟨C, hC, hTail⟩ := hTail
  have hConst : 0 < C / (2 * denseGaussianProbeProbability) :=
    div_pos (by linarith) (mul_pos (by norm_num) denseGaussianProbeProbability_pos)
  refine ⟨C / (2 * denseGaussianProbeProbability), hConst, ?_⟩
  intro ξ P hs hf t ht l r hlr
  obtain ⟨n, _, hSimple, _⟩ := hf.2.2
  apply (hSimple hs).expected_Ioc_count_le_of_closed_interval_hit_bound
    (⟨t, ht.le⟩ : Time)
    (mul_nonneg hConst.le (Real.sqrt_nonneg _)) (fun a b hab => ?_) hlr.le
  exact denseWegner_closed_hit_bound_of_matrix_inputs models hSpectrum hC hTail ξ P hs hf t ht a b hab

end InfiniteDyson
