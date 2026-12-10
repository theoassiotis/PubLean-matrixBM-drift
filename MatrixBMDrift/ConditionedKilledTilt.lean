module

public import MatrixBMDrift.ConditionedPermutation
public import MatrixBMDrift.ConditionedLimit
public import MatrixBMDrift.DiffusionDoobTilt

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace MatrixBMDrift

/-- The base Karlin–McGregor determinant transfers to the independent tilted
diffusions by the actual finite-horizon Doob likelihood, as in Proposition 3.1. -/
theorem tiltedKilledDensity_of_base_killed_density {n : ℕ} {D : DiffusionFamily}
    {rate x : Row n} (hD : D.IsAdmissible) (hr : ∀ i, 0 ≤ rate i)
    (hx : x ∈ orderedIn D.interval n) {t : Time}
    (hbase : HasDensityOn
      (((independentLaw (fun _ => D.paths 0) x).restrict
        (chamberSurvival D.interval t)).map (observe t)) volume (orderedIn D.interval n)
      (fun y => (Matrix.of fun i j => D.p t (x i) (y j)).det)) :
    HasDensityOn
      (((independentLaw (fun i => D.paths (rate i)) x).restrict
        (chamberSurvival D.interval t)).map (observe t)) volume (orderedIn D.interval n)
      (tiltedKilledDensity D rate t x) := by
  classical
  let C := orderedIn D.interval n
  let A := chamberSurvival (n := n) D.interval t
  let P₀ := independentLaw (fun _ => D.paths 0) x
  let P₁ := independentLaw (fun i => D.paths (rate i)) x
  let g := fun y : Row n => Real.exp (-(∑ i, rate i) * (t : ℝ)) *
    ∏ i, extendedEigenfunction D (rate i) (y i) / D.eigenfunction (rate i) (x i)
  let W := fun y => ENNReal.ofReal (g y)
  have hψ i := (hD.2 (rate i) (hr i)).2.2.1 (x i) (hx.1 i)
  have hg : Measurable g := by
    refine Measurable.const_mul ?_ _
    exact Finset.measurable_prod _ (fun i _ =>
      (((hD.2 _ (hr i)).measurable_extendedEigenfunction (hr i)).comp
        (measurable_pi_apply i)).div_const _)
  have hgpos (y : Row n) : 0 ≤ g y :=
    mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun i _ =>
      div_nonneg ((hD.2 _ (hr i)).extendedEigenfunction_pos (y i)).le (hψ i).le)
  have hW : Measurable W := hg.ennreal_ofReal
  have hC : MeasurableSet C := (isOpen_orderedIn D.isOpen_interval).measurableSet
  have hA : MeasurableSet A := measurableSet_chamberSurvival D.isOpen_interval t
  have hAf : MeasurableSet[naturalPast observe t] A :=
    measurableSet_chamberSurvival_naturalPast D.isOpen_interval t
  have heq : (fun w : EnsemblePath n => ENNReal.ofReal
      (Real.exp (-(∑ i, rate i) * (t : ℝ)) *
        ∏ i, D.eigenfunction (rate i) ((w i).val t) / D.eigenfunction (rate i) (x i)))
      =ᵐ[P₀] (fun w => W (observe t w)) := by
    have hsupport := independentLaw_ae_mem_interval hD (rate := fun _ : Fin n => 0)
      (fun _ => le_rfl) hx.1
    filter_upwards [hsupport] with w hw
    have hwi (i : Fin n) : (w i).val t ∈ D.interval := hw i t
    simp [W, g, observe, extendedEigenfunction, hwi]
  have htilt : (P₁.restrict A).map (observe t) =
      ((P₀.restrict A).map (observe t)).withDensity W := by
    calc
      _ = ((P₀.withDensity (fun w => W (observe t w))).restrict A).map (observe t) := by
        ext B hB
        simp only [Measure.map_apply (measurable_observe t) hB,
          Measure.restrict_apply ((measurable_observe t) hB)]
        rw [← withDensity_congr_ae heq]
        exact independentLaw_path_likelihood_event (hD.2 0 le_rfl) rate x
          (fun i => hD.2 _ (hr i)) hr hx.1 t _
          (((measurable_naturalPast observe (le_rfl : t ≤ t)) hB).inter hAf)
      _ = _ := by
        rw [restrict_withDensity hA, map_withDensity_comp _ _ (measurable_observe t) W hW]
  change HasDensityOn ((P₁.restrict A).map (observe t)) volume C _
  rw [htilt]
  apply (hbase.withDensity_mul hg hgpos).congr_ae
  filter_upwards [ae_restrict_mem hC] with y hy
  have hyy : ∀ i, y i ∈ D.interval := hy.1
  simp only [g, tiltedKilledDensity, extendedEigenfunction,
    Set.piecewise_eq_of_mem _ _ _ (hyy _), mul_comm]

end MatrixBMDrift
