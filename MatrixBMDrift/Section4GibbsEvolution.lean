module

public import MatrixBMDrift.HalfArrayGibbsIdentification
import MatrixBMDrift.MarkovHistory

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace MatrixBMDrift

/-- The exact evolved measure in Proposition 4.17 follows from the
all-history posterior and the top row's Markov law with its interior
transition density. -/
theorem section4_map_eq_evolved_gibbs {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : 0 < n) (D : DiffusionFamily) (hI : D.interval = Ioi 0)
    (hcoef : D.HasSmoothCoefficients) (hzero : D.IsAdmissibleAt 0)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ) (hr : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (M : Measure (Row n)) (hM : M (positiveChamber n)ᶜ = 0)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Time → Ω → HalfArray n) (hX : ∀ t, Measurable (X t))
    (Q : MarkovSemigroup (Row n))
    (hInit : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n) M)
    (hMarkov : HasMarkovLaw P (fun t ω => topRow hn (X t ω)) Q)
    (hDensity : ∀ x ∈ positiveChamber n, ∀ t : Time, 0 < t →
      HasDensityOn (Q.kernel t x) volume (positiveChamber n)
        (generalConditionedDensity D.eigenfunction D.p (gibbsRatePrefix parameter n) t x))
    (t : Time)
    (hPosterior : HasCondDistrib (X t)
      (InterlacingDiffusions.Multilevel.rowHistory (halfArrayRowProcess X) t (2 * n - 2))
      ((finiteGibbsArrayKernel hn D hI hcoef hzero hentrance parameter hr hr0 hrD).comap
        (fun p : Iic t → HalfArrayRow (2 * n - 2) => halfArrayTopRowEquiv hn (p ⟨t, le_rfl⟩))
        ((halfArrayTopRowEquiv hn).measurable.comp (measurable_pi_apply _))) P) :
    P.map (X t) = gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n)
      (M.bind (Q.kernel t)) := by
  have hInitTop : P.map (fun ω => topRow hn (X 0 ω)) = M := by
    rw [show (fun ω => topRow hn (X 0 ω)) = topRow hn ∘ X 0 from rfl,
      ← Measure.map_map (measurable_topRow hn) (hX 0), hInit]
    exact gibbsLaw_top_marginal hn D hI hcoef hzero hentrance
      (gibbsRatePrefix parameter n) hr hr0 hrD M hM
  have hTop : P.map (fun ω => topRow hn (X t ω)) = M.bind (Q.kernel t) := by
    rw [← hInitTop]
    exact hMarkov.map_eq_bind_initial t
  have hSupport : (P.map (fun ω => topRow hn (X t ω))) (positiveChamber n)ᶜ = 0 := by
    rcases eq_or_lt_of_le (show 0 ≤ t from zero_le) with ht | ht
    · subst t
      rwa [hInitTop]
    · have hC := measurableSet_positiveChamber n
      rw [hTop, Measure.bind_apply hC.compl (Q.kernel t).aemeasurable]
      have hPos : ∀ᵐ x ∂M, x ∈ positiveChamber n := by
        rw [ae_iff]
        exact hM
      trans ∫⁻ _ : Row n, (0 : ℝ≥0∞) ∂M
      · apply lintegral_congr_ae
        filter_upwards [hPos] with x hx
        rw [(hDensity x hx t ht).2.2, densityOn]
        apply withDensity_absolutelyContinuous
        rw [Measure.restrict_apply hC.compl]
        simp
      · exact lintegral_zero
  rw [← hTop]
  exact finiteGibbs_map_eq_gibbsLaw_of_history_posterior hn D hI hcoef hzero hentrance
    parameter hr hr0 hrD P X t hPosterior hSupport

end MatrixBMDrift
