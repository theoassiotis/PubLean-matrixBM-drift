module

public import MatrixBMDrift.GramOrbitSemigroup
public import MatrixBMDrift.GramPathTilt
public import MatrixBMDrift.MatrixBrownianMarkov
import MatrixBMDrift.HorizonDoob

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal NNReal

namespace MatrixBMDrift

/-- Proposition 2.1 with the actual unitary orbital weight. The transformation
holds on the closed PSD state space, including the zero initial matrix. -/
theorem IsComplexMatrixBrownian.hasMarkovLaw_driftedGramOrbit
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} {P : Measure Ω}
    {B : Time → Ω → CMatrix k n} (h : IsComplexMatrixBrownian P B)
    (hkn : n ≤ k) (M : CMatrix k n) :
    HasMarkovLaw P (driftedGram B M) (driftGramOrbitSemigroup hkn M) := by
  apply hasMarkovLaw_of_horizon_doob (h.hasMarkovLaw_gram hkn)
    (fun t => measurable_gram.comp ((h.2.1 t).add_const _))
    (gramOrbitH hkn M) (measurable_gramOrbitH hkn M) (gramOrbitH_pos_finite hkn M)
    (gramOrbitEigenvalue M) (gramOrbitEigenvalue_pos_finite M) (gramOrbitEigenvalue_add M)
    (fun t => rfl)
  intro T
  change P.map (fun ω (u : Set.Iic T) => driftedGram B M u ω) = _
  simpa only [gramOrbitH, gramOrbitEigenvalue_inv, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    using h.map_gramPath_drift hkn M T



theorem proposition21_of_orbital_evaluation_and_positive_times
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} (hkn : n ≤ k)
    (horbit : ∀ M : CMatrix k n, ∃ c : ℝ, 0 < c ∧
      ∀ X : PSDMatrix n, matrixBesselH M X = c * gramOrbitWeight hkn M X)
    (hpos : ∀ (P : Measure Ω) (B : Time → Ω → CMatrix k n) (M : CMatrix k n),
      IsComplexMatrixBrownian P B →
      ∀ᵐ ω ∂P, ∀ t : Time, 0 < t → (driftedGram B M t ω).val.PosDef) :
    proposition21Statement k n (Ω := Ω) := by
  intro _ P B M hB
  obtain ⟨c, hc, hformula⟩ := horbit M
  refine ⟨centralGramSemigroup hkn, driftGramOrbitSemigroup hkn M,
    centralGramKernel_apply hkn, hB.hasMarkovLaw_driftedGramOrbit hkn M,
    hB.driftedGram_zero_ae M, hpos P B M hB, ?_, ?_⟩
  · intro X
    rw [hformula]
    exact mul_pos hc (gramOrbitWeight_pos hkn M X)
  · intro t X
    rw [driftGramOrbitSemigroup_kernel]
    congr 1
    funext Y
    rw [hformula Y, hformula X, mul_div_mul_left _ _ hc.ne']

end MatrixBMDrift
