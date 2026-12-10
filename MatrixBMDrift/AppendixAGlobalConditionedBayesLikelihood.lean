module
public import MatrixBMDrift.AppendixAGlobalConditionedBayesApproximation

/-! # Bounded physical likelihoods and their continuity through compact exits -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

theorem DiffusionFamily.IsAdmissible.appendixPhysicalSurvivalLikelihood_bound
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x : Row n) (hx : x ∈ orderedIn D.interval n) :
    ∃ B : ℝ, ∀ t w, ‖appendixPhysicalSurvivalLikelihood D rate x t w‖ ≤ B := by
  obtain ⟨Q,hQ,_⟩ := section3 n D rate hD hAO horder hr
  have hp : 0 < survivalQuotient D rate x := div_pos (hQ x hx).1
    (Finset.prod_pos (fun i _ => (hD.2 _ (hr i)).2.2.1 _ (hx.1 i)))
  have hle (y : Row n) (hy : y ∈ orderedIn D.interval n) : survivalQuotient D rate y ≤ 1 := by
    apply ENNReal.ofReal_le_one.mp
    change ENNReal.ofReal (determinantH D.eigenfunction rate y / ∏ i, D.eigenfunction (rate i) (y i)) ≤ 1
    rw [← (hQ y hy).2.1]
    let := independentLaw_isProbabilityMeasure hD hr hy.1
    exact prob_le_one
  refine ⟨1 / survivalQuotient D rate x,fun t w => ?_⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (hD.appendixPhysicalSurvivalLikelihood_nonneg hAO rate horder hr x hx t w)]
  classical
  by_cases hw : w ∈ chamberSurvival D.interval t
  · simp only [appendixPhysicalSurvivalLikelihood,indicator_of_mem hw]
    exact div_le_div_of_nonneg_right (hle _ (hw t le_rfl)) hp.le
  · simp only [appendixPhysicalSurvivalLikelihood,indicator_of_notMem hw]
    exact div_nonneg zero_le_one hp.le

/-- A chamber prefix through a finite time extends to every sufficiently close
horizon, by continuity and openness at its terminal point. -/
theorem eventually_chamberSurvival_of_prefix {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    (w : EnsemblePath n) (t : Time) (hstay : ∀ s ≤ t, observe s w ∈ orderedIn I n) :
    ∀ᶠ s in 𝓝 t, w ∈ chamberSurvival I s := by
  have hc : Continuous (fun s => observe s w) := continuous_pi (fun i => (w i).property)
  have hn : {s : Time | observe s w ∈ orderedIn I n} ∈ 𝓝 t :=
    hc.continuousAt (isOpen_orderedIn hI |>.mem_nhds (hstay t le_rfl))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hn
  filter_upwards [Metric.ball_mem_nhds t hε] with s hs
  intro r hrs
  by_cases hrt : r ≤ t
  · exact hstay r hrt
  · apply hball
    rw [Metric.mem_ball] at hs ⊢
    have htr : (t : ℝ) < r := by exact_mod_cast lt_of_not_ge hrt
    have hrs' : (r : ℝ) ≤ s := by exact_mod_cast hrs
    change |(s : ℝ)-(t : ℝ)| < ε at hs
    change |(r : ℝ)-(t : ℝ)| < ε
    rw [abs_of_pos (sub_pos.mpr htr)]
    rw [abs_of_nonneg (by linarith : 0 ≤ (s : ℝ)-(t : ℝ))] at hs
    linarith

/-- The physical likelihood is continuous at every time whose entire prefix
lies in the chamber. This local fact is enough for closed-exit approximation;
no global continuity of the collision indicator is assumed. -/
theorem DiffusionFamily.IsAdmissible.appendixPhysicalSurvivalLikelihood_continuousAt_prefix
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ}
    (rate x : Row n) (hr : ∀ i, 0 ≤ rate i) (w : EnsemblePath n) (t : Time)
    (hstay : ∀ s ≤ t, observe s w ∈ orderedIn D.interval n) :
    ContinuousAt (fun s => appendixPhysicalSurvivalLikelihood D rate x s w) t := by
  let y := observe t w
  have hy : ∀ i, y i ∈ D.interval := (hstay t le_rfl).1
  have hW : appendixProductWeight D.eigenfunction rate y ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => ((hD.2 _ (hr i)).2.2.1 _ (hy i)).ne')
  have hq : ContinuousAt (survivalQuotient D rate) y :=
    ((determinantH_contDiffAt D.eigenfunction rate y (fun i j =>
      ((hD.2 _ (hr i)).eigenfunction_contDiffOn (hr i)).contDiffAt
        (D.isOpen_interval.mem_nhds (hy j)))).continuousAt).div
      (hD.appendix_product_contDiffAt rate y hr hy).continuousAt hW
  have hc : Continuous (fun s => observe s w) := continuous_pi (fun i => (w i).property)
  apply ((hq.comp hc.continuousAt).div_const (survivalQuotient D rate x)).congr_of_eventuallyEq
  filter_upwards [eventually_chamberSurvival_of_prefix D.isOpen_interval w t hstay] with s hs
  exact indicator_of_mem hs _

end MatrixBMDrift
