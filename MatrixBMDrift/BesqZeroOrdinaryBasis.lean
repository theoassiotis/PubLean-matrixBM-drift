module

public import MatrixBMDrift.BesqZeroOrdinary
public import MatrixBMDrift.BesqCanonicalPath
public import InfiniteDyson.CountableBrownianBasis
public import InterlacingDiffusions.Stochastic.ConstructedBrownian
import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions.Stochastic

namespace MatrixBMDrift

/-- An actual scalar Wiener probability on continuous paths, obtained from
production's constructed Gaussian/Schauder Brownian motion. -/
theorem exists_besqZeroOrdinary_wiener :
    ∃ μ : Measure InfiniteDyson.CountableBrownianBasis.ScalarPath,
      IsProbabilityMeasure μ ∧ IsBrownianReal (fun t (w : InfiniteDyson.CountableBrownianBasis.ScalarPath) => w t) μ := by
  let := gaussianSequenceMeasure_probability
  obtain ⟨V,hm,heq⟩ := exists_measurable_realPath_version gaussianSequenceMeasure constructedBrownian
    measurable_constructedBrownian constructedBrownian_continuous 0
  let C : GaussianSequenceSample → C(ℝ≥0,ℝ) := fun ω => ⟨(V ω).val,(V ω).property⟩
  have hCm : Measurable C := ContinuousMap.measurable_iff_eval.mpr fun t =>
    ((measurable_pi_apply t).comp measurable_subtype_coe).comp hm
  refine ⟨gaussianSequenceMeasure.map C,inferInstance,?_⟩
  refine ⟨⟨fun I => ?_⟩,ae_of_all _ fun w => w.continuous⟩
  have hfin : Measurable (fun w : C(ℝ≥0,ℝ) => I.restrict (fun t => w t)) :=
    Measurable.of_eval fun t => ContinuousMap.measurable_eval (t : ℝ≥0)
  refine ⟨hfin.aemeasurable,?_⟩
  rw [Measure.map_map hfin hCm]
  have hLaw := (constructedBrownian_isBrownianReal.hasLaw I).congr (Y := fun ω => I.restrict (fun t => C ω t)) ?_
  · exact hLaw.map_eq
  · filter_upwards [heq] with ω hh
    funext t
    exact hh t

/-- A concrete countable Brownian family satisfying every source-facing
Bessel construction hypothesis; scalar Wiener existence is discharged. -/
theorem exists_besqZeroOrdinary_brownianFamily :
    ∃ μ : Measure InfiniteDyson.CountableBrownianBasis.ScalarPath,
      IsProbabilityMeasure μ ∧
      InfiniteDyson.BrownianFamily (InfiniteDyson.CountableBrownianBasis.productMeasure μ)
        InfiniteDyson.CountableBrownianBasis.jointFiltration
        InfiniteDyson.CountableBrownianBasis.coordinate := by
  obtain ⟨μ,hμ,hB⟩ := exists_besqZeroOrdinary_wiener
  let := hμ
  exact ⟨μ,hμ,InfiniteDyson.CountableBrownianBasis.brownianFamily μ hB⟩

end MatrixBMDrift
