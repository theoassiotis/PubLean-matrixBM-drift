module

public import MatrixBMDrift.Section5DegenerateProjections
public import MatrixBMDrift.Section4AmbientReadout
public import MatrixBMDrift.BaseKilledKarlinMcGregor

/-! Fixed-upper supplied laws for the actual unperturbed reflected systems.
All processes remain on the supplied space, filtration and Brownian drivers. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon
attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift
variable {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))

include R hE hYW hYWD

/-- Proposition 5.4 on the actual supplied original space, at a fixed upper start. -/
theorem degenerateUnequal_supplied_fixedUpper
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
    {n : ℕ} {B : Fin (n+2) → Time → Ω → ℝ}
    {hB : ∀ i, IsBrownianReal (B i) P} {F : Filtration Time ‹MeasurableSpace Ω›}
    {hBa : ∀ i, StronglyAdapted F (B i)}
    {hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (F s) P}
    (x : interiorStrictChamber (Ioi 0) (n+2))
    (U : SuppliedTransformedSystem P B hB F hBa hind a b (Ioi 0)
      (InterlacingWallIndices.unequal (n+1)) x.val)
    (hLower : HasMarkovLaw P U.lower (degenerateDualSemigroup R hE n))
    (hInit : P.map (U.lower 0) = ((degenerateUnequalLink a b n) x).map liveYProjection) :
    ∃ z : DegenerateUnequalPair n,
      let X (t : Time) (ω : Ω) := observationIn x Prod.fst (U.observation t ω)
      let J (t : Time) (ω : Ω) := observationIn z id (U.observation t ω)
      (∀ᵐ ω ∂P, ∀ t, U.upper t ω ∈ interiorStrictChamber (Ioi 0) (n+2) ∧
        (X t ω).val = U.upper t ω ∧ (J t ω).val = U.observation t ω) ∧
      P.map (X 0) = Measure.dirac x ∧ P.map (J 0) = degenerateUnequalLink a b n x ∧
      HasMarkovLaw P X (degeneratePrimalSemigroup R hE (n+1)) ∧
      ∃ (MJ : MarkovTransitionFamily (DegenerateUnequalPair n)) (hJ : ∀ t, StronglyMeasurable (J t)),
        (∀ s t, MJ.kernel s t = degenerateUnequalPairKernel R hE n (t-s)) ∧
        HasNaturalMarkovProperty P J hJ MJ := by
  obtain ⟨ρ,Lb,_,_,hρ,hb,hNoise⟩ := hYW.pinnedCompatibility
  obtain ⟨ρd,Ly,_,_,hρd,hyb,hNoiseD⟩ := hYWD.pinnedCompatibility
  have hbnd := hE.interlacing_nonregular_bounds R
  have hEigen := degenerate_unequal_lower_eigen R hE n
  have hNorm : ∀ x', 0 < kernelNormalizer
      (physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1))
        (actualPhysicalDualSpeed (Ioi 0) a b 1 1))
      (degenerateDualWeight a b n ∘ liveYProjection) x' ∧
      kernelNormalizer (physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1))
        (actualPhysicalDualSpeed (Ioi 0) a b 1 1))
        (degenerateDualWeight a b n ∘ liveYProjection) x' < ∞ := by
    rw [degenerate_unequal_normalizer R]
    exact degeneratePrimalWeight_pos_finite R hE (n+1)
  have hInit' : P.map (U.lower 0) = Measure.map liveYProjection
      (normalizedLink (physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1))
        (actualPhysicalDualSpeed (Ioi 0) a b 1 1))
        (degenerateDualWeight a b n ∘ liveYProjection) ∘ₘ Measure.dirac x) := by
    rw [← degenerateUnequalLink_eq_actual a b n, Measure.dirac_bind (degenerateUnequalLink a b n).measurable]
    exact hInit
  obtain ⟨hPhysical,hXinit,hJinit,⟨MX,hXm,hXK,hXM⟩,⟨MJ,hJm,hJK,hJM⟩⟩ :=
    suppliedUnequalDoob_markov_of_nonregular_BC
      (degeneratePrimalFamily R) (degenerateDualFamily R) R
      constructedScalarFiltration_null_initial (by norm_num) (by norm_num) x 0
      (degenerateDualWeight a b n) hB hBa hind
      (by norm_num) hbnd.1 hbnd.2.1 Lb Ly 2 hb hyb hρ
      (fun s hs r hr _ => hNoise s hs r hr)
      (measurable_degenerateDualWeight a b n) (degenerateDualWeight_pos_finite R hE n)
      hEigen hNorm U (degenerateDualSemigroup R hE n).transitionFamily
      (fun t => ((U.lower_adapted t).mono (F.le t)))
      (fun s t hst f hf C hC => hLower.condExp_bounded f hf C hC hst)
      (fun _ _ _ => by simp only [MarkovSemigroup.transitionFamily, fellerDoobEigenvalue_zero_rate]; rfl)
      hInit'
  refine ⟨_,hPhysical,hXinit,?_,?_,MJ,hJm,?_,hJM⟩
  · simpa only [← degenerateUnequalLink_eq_actual a b n, Measure.dirac_bind (degenerateUnequalLink a b n).measurable] using hJinit
  · apply hasMarkovLaw_of_naturalMarkov P _ hXm (degeneratePrimalSemigroup R hE (n+1))
    intro s t hst f hf C hC
    have he := hXM s t hst f hf C hC
    rw [hXK s t, fellerDoobEigenvalue_zero_rate, degenerate_unequal_normalizer R] at he
    exact he
  · intro s t
    simpa only [degenerateUnequalPairKernel, actualUnequalFellerYDoobKernel, fellerDoobEigenvalue_zero_rate] using hJK s t

/-- Proposition 5.5 on the supplied original space, at a fixed upper start. -/
theorem degenerateEqual_supplied_fixedUpper
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
    {n : ℕ} {B : Fin (n+1) → Time → Ω → ℝ}
    {hB : ∀ i, IsBrownianReal (B i) P} {F : Filtration Time ‹MeasurableSpace Ω›}
    {hBa : ∀ i, StronglyAdapted F (B i)}
    {hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (F s) P}
    (x : interiorStrictChamber (Ioi 0) (n+1))
    (U : SuppliedTransformedSystem P B hB F hBa hind a (fun z => deriv a z-b z) (Ioi 0)
      (InterlacingWallIndices.equal (n+1)) x.val)
    (hLower : HasMarkovLaw P U.lower (degeneratePrimalSemigroup R hE n))
    (hInit : P.map (U.lower 0) = ((degenerateEqualLink a b n) x).map liveYProjection) :
    ∃ z : DegenerateEqualPair n,
      let X (t : Time) (ω : Ω) := observationIn x Prod.fst (U.observation t ω)
      let J (t : Time) (ω : Ω) := observationIn z id (U.observation t ω)
      (∀ᵐ ω ∂P, ∀ t, U.upper t ω ∈ interiorStrictChamber (Ioi 0) (n+1) ∧
        (X t ω).val = U.upper t ω ∧ (J t ω).val = U.observation t ω) ∧
      P.map (X 0) = Measure.dirac x ∧ P.map (J 0) = degenerateEqualLink a b n x ∧
      HasMarkovLaw P X (degenerateDualSemigroup R hE n) ∧
      ∃ (MJ : MarkovTransitionFamily (DegenerateEqualPair n)) (hJ : ∀ t, StronglyMeasurable (J t)),
        (∀ s t, MJ.kernel s t = degenerateEqualPairKernel R hE n (t-s)) ∧
        HasNaturalMarkovProperty P J hJ MJ := by
  obtain ⟨ρ,Lb,_,_,hρ,hb,hNoise⟩ := hYW.pinnedCompatibility
  obtain ⟨ρd,Ly,_,_,hρd,hyb,hNoiseD⟩ := hYWD.pinnedCompatibility
  have hDouble : LipschitzOnWith Lb (fun z => deriv a z-(deriv a z-b z)) (Ioi 0) := by
    rw [← degenerate_doubleDual]
    exact hb
  have hbnd := hE.interlacing_nonregular_bounds R
  have hNorm : ∀ x', 0 < kernelNormalizer
      (physicalWeightedFibreKernel R.dual.isOpen (isClosed_equalInterlacing (n+1))
        (actualPhysicalDualSpeed (Ioi 0) a (fun z => deriv a z-b z) 1 (1/(a 1*1))))
      (degeneratePrimalWeight a b n ∘ liveYProjection) x' ∧
      kernelNormalizer (physicalWeightedFibreKernel R.dual.isOpen (isClosed_equalInterlacing (n+1))
        (actualPhysicalDualSpeed (Ioi 0) a (fun z => deriv a z-b z) 1 (1/(a 1*1))))
        (degeneratePrimalWeight a b n ∘ liveYProjection) x' < ∞ := by
    rw [degenerate_equal_normalizer R]
    exact degenerateDualWeight_pos_finite R hE n
  have hInit' : P.map (U.lower 0) = Measure.map liveYProjection
      (normalizedLink (physicalWeightedFibreKernel R.dual.isOpen (isClosed_equalInterlacing (n+1))
        (actualPhysicalDualSpeed (Ioi 0) a (fun z => deriv a z-b z) 1 (1/(a 1*1))))
        (degeneratePrimalWeight a b n ∘ liveYProjection) ∘ₘ Measure.dirac x) := by
    rw [← degenerateEqualLink_eq_actual R n, Measure.dirac_bind (degenerateEqualLink a b n).measurable]
    exact hInit
  obtain ⟨z,hPhysical,hXinit,hJinit,⟨MX,hXm,hXK,hXM⟩,⟨MJ,hJm,hJK,hJM⟩⟩ :=
    suppliedEqualDoob_markov_of_nonregular_BC
      (degenerateDualFamily R) (degeneratePrimalAsDualFamily R) R.dual
      constructedScalarFiltration_null_initial (by norm_num) (degenerate_dualScale_pos R) x 0
      (degeneratePrimalWeight a b n) (by norm_num) hbnd.2.2.1 hbnd.2.2.2
      Ly Lb 2 hyb hDouble hρ (fun s hs r hr _ => hNoise s hs r hr)
      (measurable_degeneratePrimalWeight a b n) (degeneratePrimalWeight_pos_finite R hE n)
      (degenerate_equal_lower_eigen R hE n) hNorm U
      (degeneratePrimalSemigroup R hE n).transitionFamily
      (fun t => ((U.lower_adapted t).mono (F.le t)))
      (fun s t hst f hf C hC => hLower.condExp_bounded f hf C hC hst)
      (fun _ _ _ => by dsimp only; rw [fellerDoobEigenvalue_zero_rate, degenerate_primalAsDualDoob_eq]; rfl)
      hInit'
  refine ⟨z,hPhysical,hXinit,?_,?_,MJ,hJm,?_,hJM⟩
  · simpa only [← degenerateEqualLink_eq_actual R n, Measure.dirac_bind (degenerateEqualLink a b n).measurable] using hJinit
  · apply hasMarkovLaw_of_naturalMarkov P _ hXm (degenerateDualSemigroup R hE n)
    intro s t hst f hf C hC
    have he := hXM s t hst f hf C hC
    rw [hXK s t, fellerDoobEigenvalue_zero_rate, degenerate_equal_normalizer R] at he
    exact he
  · intro s t
    simpa only [degenerateEqualPairKernel, actualEqualFellerYDoobKernel, fellerDoobEigenvalue_zero_rate] using hJK s t

end MatrixBMDrift
