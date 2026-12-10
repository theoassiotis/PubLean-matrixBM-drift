module

public import InfiniteDyson.RestartSymmetricDensityRegularity
public import InfiniteDyson.RestartCountConcentrationEvents
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Bounded-interval convergence of the actual closed-truncation density means.
No symmetry or concentration premise is used. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace InfiniteDyson
noncomputable section

/-- Actual diagonal densities converge locally uniformly in the original
closed-truncation index. -/
theorem RestartClosedFamily.tendstoLocallyUniformly_density
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (F : RestartClosedFamily ξ v) {t : ℝ} (ht : 0 < t) :
    TendstoLocallyUniformly (fun n => restartLawDensity F.kernels t (some n))
      (restartLawDensity F.kernels t none) atTop := by
  have htV : t ∈ v.times := hv.times_eq_positive ▸ ht
  have hloc := tendstoLocallyUniformly_extendedKernel hv.1.1 F.converges
    (s := t) (t := t) htV htV
  have hd := hloc.comp (fun x : ℝ => (x,x)) (continuous_id.prodMk continuous_id)
  exact Complex.uniformContinuous_re.comp_tendstoLocallyUniformly hd

/-- Both one-sided deterministic count means converge at every fixed radius,
as required for the Fatou passage in Remark 6.12. -/
theorem RestartClosedFamily.tendsto_oneSidedMean
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (F : RestartClosedFamily ξ v) {t : ℝ} (ht : 0 < t) (s : Bool) (L : ℝ) :
    Tendsto (fun n => restartOneSidedMean (restartLawDensity F.kernels t (some n)) s L)
      atTop (𝓝 (restartOneSidedMean (restartLawDensity F.kernels t none) s L)) := by
  have hc (n : ℕ) : Continuous (restartLawDensity F.kernels t (some n)) :=
    (F.parameter n).continuous_diagonal_re hv.1.1
      (by rw [(F.natural n).times_eq_positive]; exact ht)
  have hi (a c : ℝ) : Tendsto
      (fun n => ∫ x in a..c, restartLawDensity F.kernels t (some n) x) atTop
      (𝓝 (∫ x in a..c, restartLawDensity F.kernels t none x)) := by
    apply TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
      (Eventually.of_forall fun n => (hc n).continuousOn)
    exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_uIcc).mp
      ((F.tendstoLocallyUniformly_density hv ht).tendstoLocallyUniformlyOn)
  cases s <;> simp only [restartOneSidedMean, Bool.false_eq_true, ↓reduceIte]
  · exact hi (-L) 0
  · exact hi 0 L

end
end InfiniteDyson
