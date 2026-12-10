module

public import InfiniteDyson.RestartSymmetricDensityDenseCutoff
public import InfiniteDyson.RestartCountConcentrationClosedFamily

/-! Actual dense-class restart from the explicit remaining density estimates.
Finite coordinate concentration and its limiting count-event passage are
checked dependencies, not hypotheses. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace InfiniteDyson
noncomputable section

/-- The two density estimates used in §5: the native-law expected interval
count consequence of the external Gaussian-perturbation bound, and the
interior contour estimate. Ranks and edges are the checked literal cutoffs. -/
def RestartDenseRegionEstimates
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (F : RestartClosedFamily ξ v)
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) (origin : Bool) (q t : ℝ) : Prop :=
  ∃ C D R : ℝ, 0 < C ∧ 0 < D ∧ 1 ≤ R ∧
    (∀ n l r, l < r → (∫⁻ z, (z t).mass (Ioc l r) ∂F.law n) ≤
      ENNReal.ofReal ((C*Real.sqrt (F.denseSize ha origin n))*(r-l))) ∧
    (∀ n x, R ≤ |x| → 16*|x| ≤ F.denseEdge ha origin n →
      restartLawDensity F.kernels t (some n) x ≤ D*(1+|x|^(q-1)))

/-- Dense density estimates supply the entire restart control, with no
count concentration premise and no supplied coupling or natural encodings. -/
theorem RestartClosedFamily.densityCountControl_of_dense_region_estimates
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (F : RestartClosedFamily ξ v) {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    (origin : Bool) (hξ : ξ.mass = symmetricRootMeasure origin a)
    {t q U : ℝ} (ht : 0 < t) (hq : 1 ≤ q) (hq2 : q < 2) (hU : 0 < U)
    (hUpper : ∀ u s : ℝ, 0 ≤ u → 0 < s → (ξ.mass (Icc (u-s) (u+s))).toReal ≤
      U*(1+s*(1+u)^(q-1)+s^q))
    (hEst : RestartDenseRegionEstimates F ha origin q t) :
    RestartDensityCountControl (F.laws (Xi.withInitial b v)) F.kernels t := by
  obtain ⟨C,D,R,hC,hD,hR,hWegner,hInterior⟩ := hEst
  obtain ⟨B,hB,hbound⟩ := F.exists_dense_global_density_bound hv ha origin hξ ht hq hq2
    hU hC hD hR hUpper hWegner hInterior
  have hs := Configuration.simple_of_symmetric_positive_roots ha hξ
  have hSym : ξ.mass.map (fun x : ℝ => -x) = ξ.mass := by
    rw [hξ, symmetricRootMeasure_map_neg]
  exact F.densityCountControl_of_symmetric_density_bound hXi hv hs hSym ht
    (α := q/2) (δ := (q+2)/4) (by linarith) (by linarith) (by linarith) hB hbound

/-- The exact fixed-initial restart property for dense symmetric original
data, conditional only on UC and the two displayed density estimates. -/
theorem TheoremAConstruction.restartProperty_of_dense_region_estimates
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) (origin : Bool)
    (hξ : ξ.mass = symmetricRootMeasure origin a) {q U : ℝ}
    (hq : 1 ≤ q) (hq2 : q < 2) (hU : 0 < U)
    (hUpper : ∀ u s : ℝ, 0 ≤ u → 0 < s → (ξ.mass (Icc (u-s) (u+s))).toReal ≤
      U*(1+s*(1+u)^(q-1)+s^q))
    (hEst : ∀ t : ℝ, 0 < t →
      RestartDenseRegionEstimates (restartClosedFamily hv) ha origin q t) :
    RestartProperty Xi.withInitial (Xi.withInitial b v) ξ := by
  apply hXi.restartProperty_of_density_count_controls hv
    (Configuration.simple_of_symmetric_positive_roots ha hξ)
  intro t ht
  exact (restartClosedFamily hv).densityCountControl_of_dense_region_estimates hXi hv
    ha origin hξ ht hq hq2 hU hUpper (hEst t ht)

end
end InfiniteDyson
