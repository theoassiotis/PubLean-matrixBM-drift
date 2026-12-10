module

public import MatrixBMDrift.BesqGibbsInitialization
public import MatrixBMDrift.BesqSection4Application
public import MatrixBMDrift.Section4BesqSuppliedLaws
public import MatrixBMDrift.Section4Theorem

/-! The paper's strict Gibbs start top-row theorem, using the actual
bottom law and alternating equal and unequal supplied pair projections. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic

namespace MatrixBMDrift

/-- The supplied top-row law of Theorem 1.7, together with the exact
fixed-time Gibbs evolution used in Proposition 5.7. -/
theorem wideBesq_supplied_top_evolved_gibbs
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (μ : ClosedChamber n) (hδ : 2 ≤ δ) (hμ : StrictMono μ.val)
    (M : Measure (Row n)) (P : Measure Ω) (X W Kplus Kminus : Time → Ω → HalfArray n)
    (hMprob : IsProbabilityMeasure M) (hM : M (positiveChamber n)ᶜ = 0)
    (hInit : P.map (X 0) = gibbsLaw hn (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1))
      (fun i => μ.val i / 2) M)
    (hReflected : IsReflectedHalfArray P X W Kplus Kminus (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i / 2))) :
    ∃ Q : MarkovSemigroup (Row n),
      P.map (fun ω => topRow hn (X 0 ω)) = M ∧
      HasMarkovLaw P (fun t ω => topRow hn (X t ω)) Q ∧
      HasInteriorDensity Q (driftSpectralDensity (δ/2-1) μ.val) ∧
      ∀ t, P.map (X t) = gibbsLaw hn (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1))
        (fun i => μ.val i / 2) (M.bind (Q.kernel t)) := by
  classical
  let : IsProbabilityMeasure M := hMprob
  let : IsProbabilityMeasure P := hReflected.1
  let ν := δ / 2 - 1
  have hν : 0 ≤ ν := by dsimp [ν]; linarith
  have hdim : 2 * (ν+1) = δ := by dsimp [ν]; ring
  let rate : Row n := fun i => μ.val i / 2
  let parameter := gibbsParameterExtension rate
  have hparam : gibbsRatePrefix parameter n = rate := gibbsRatePrefix_parameterExtension rate
  have hrate : StrictMono (gibbsRatePrefix parameter n) := by
    rw [hparam]
    exact hμ.div_const (by norm_num)
  have hr0 (i : Fin n) : 0 ≤ parameter i.val := by
    change 0 ≤ gibbsRatePrefix parameter n i
    rw [hparam]
    exact div_nonneg (μ.property.1 i) (by norm_num)
  obtain ⟨D, hI, ha, hb, hp, hψ, hD⟩ := exists_besq_admissibleInteriorDiffusionFamily δ hδ
  have hb' : D.b = fun _ => 2*(ν+1) := by rw [hdim]; exact hb
  have hentrance : EntranceZeroNaturalInfinity D.a D.b := by
    rw [ha, hb']
    exact entranceZeroNaturalInfinity_bessel hν
  have hInit' : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction
      (gibbsRatePrefix parameter n) M := by
    rw [ha, hb, hψ, hparam]
    exact hInit
  have hRef : IsReflectedHalfArray P X W Kplus Kminus (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν)
        (gibbsRatePrefix parameter n)) := by
    rw [hdim, hparam]
    exact hReflected
  obtain ⟨Q, _, hMarkov, hDensity, _, hEvolution⟩ := wideBesq_supplied_array_law hn hν
    D hI hD.1 (hD.2 0 le_rfl) hentrance ha hb' hp hψ parameter hrate hr0
    (fun i => hD.2 _ (hr0 i)) P X W Kplus Kminus hRef M hM hInit'
  refine ⟨Q, theorem17_initial_top_marginal hn δ hδ μ hμ M hM P (X 0)
    hReflected.2.2.1 hInit, hMarkov, ?_, ?_⟩
  · intro x hx t ht
    apply (hDensity x hx t ht).congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_positiveChamber n)] with y hy
    rw [hparam, hp, hψ]
    exact generalConditionedDensity_besq_eq_driftSpectralDensity hν μ hμ t hx hy
  · simpa only [ha, hb, hψ, hparam] using hEvolution

/-- Theorem 1.7 follows by specializing the general alternating construction
of Proposition 4.17 to wide-sense squared Bessel diffusions. -/
theorem theorem17 {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) :
    theorem17Statement n (Ω := Ω) :=
  theorem17_of_section4 (section4 (Ω := Ω) n)

end MatrixBMDrift
