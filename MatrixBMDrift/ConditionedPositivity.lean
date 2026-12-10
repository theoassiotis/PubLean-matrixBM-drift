module

public import MatrixBMDrift.ConditionedSpectral
public import MatrixBMDrift.ConditionedSurvival
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace MatrixBMDrift

private theorem continuousAt_determinantH {n : ℕ} {D : DiffusionFamily}
    {rate x : Row n} (hr : ∀ i, 0 ≤ rate i)
    (hD : D.IsAdmissible) (hx : x ∈ orderedIn D.interval n) :
    ContinuousAt (determinantH D.eigenfunction rate) x := by
  have hc (i j : Fin n) : ContinuousAt (fun y : Row n => D.eigenfunction (rate i) (y j)) x := by
    have hψ := ((hD.2 _ (hr i)).eigenfunction_smooth_generator_on (hr i)
      D.isOpen_interval Subset.rfl).1.continuousOn
    exact (hψ.continuousAt (D.isOpen_interval.mem_nhds (hx.1 j))).comp'
      (f := fun y : Row n => y j)
      (continuous_apply j).continuousAt
  have hm : ContinuousAt (fun y : Row n =>
      Matrix.of fun (i j : Fin n) => D.eigenfunction (rate i) (y j)) x := by
    apply continuousAt_pi.2
    intro i
    apply continuousAt_pi.2
    exact hc i
  exact continuous_id.matrix_det.continuousAt.comp hm

/-- Lemma 3.3. The nonzero determinant is positive together with the
collision-killed density on a positive-volume neighborhood. The exact
remaining diffusion input is positivity of that killed kernel in the chamber. -/
theorem determinantH_pos_of_noCollision_and_killedKernel {n : ℕ}
    {D : DiffusionFamily} {rate : Row n} (hD : D.IsAdmissible)
    (hstrict : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hsurv : ∀ x ∈ orderedIn D.interval n,
      ((independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)).toReal =
        determinantH D.eigenfunction rate x / ∏ i, D.eigenfunction (rate i) (x i))
    {x : Row n} (hx : x ∈ orderedIn D.interval n)
    {t : Time} (ht : 0 < t)
    (hK : ∀ᵐ y ∂(volume.restrict (orderedIn D.interval n)),
      0 < (Matrix.of fun i j => D.p t (x i) (y j)).det) :
    0 < determinantH D.eigenfunction rate x := by
  let C := orderedIn D.interval n
  let H := determinantH D.eigenfunction rate
  let f (y : Row n) := (Matrix.of fun i j => D.p t (x i) (y j)).det * H y
  have hC : IsOpen C := isOpen_orderedIn D.isOpen_interval
  have hH_nonneg (y : Row n) (hy : y ∈ C) : 0 ≤ H y := by
    have hp : 0 < ∏ i, D.eigenfunction (rate i) (y i) :=
      Finset.prod_pos fun i _ => (hD.2 _ (hr i)).2.2.1 _ (hy.1 i)
    have hq : 0 ≤ H y / ∏ i, D.eigenfunction (rate i) (y i) :=
      hsurv y hy ▸ ENNReal.toReal_nonneg
    simpa only [div_mul_cancel₀ _ hp.ne'] using mul_nonneg hq hp.le
  obtain ⟨y, hyC, hy⟩ := hD.exists_ordered_determinantH_ne_zero rate hstrict.injective hr
  have hyH : 0 < H y := lt_of_le_of_ne (hH_nonneg y hyC) hy.symm
  have hn : C ∩ H ⁻¹' Ioi 0 ∈ 𝓝 y :=
    inter_mem (hC.mem_nhds hyC) ((continuousAt_determinantH hr hD hyC).preimage_mem_nhds
      (isOpen_Ioi.mem_nhds hyH))
  obtain ⟨U, hUC, hU, hyU⟩ := mem_nhds_iff.mp hn
  have hUC' : U ⊆ C := fun _ hz => (hUC hz).1
  have hUpos : 0 < (volume.restrict C) U := by
    rw [Measure.restrict_apply hU.measurableSet, inter_eq_left.mpr hUC']
    exact hU.measure_pos volume ⟨y, hyU⟩
  have hU_f : U ≤ᵐ[volume.restrict C] Function.support f := by
    filter_upwards [hK] with z hKz hz
    exact (mul_pos hKz (hUC hz).2).ne'
  have hf_nonneg : 0 ≤ᵐ[volume.restrict C] f := by
    filter_upwards [hK, ae_restrict_mem hC.measurableSet] with z hKz hz
    exact mul_nonneg hKz.le (hH_nonneg z hz)
  obtain ⟨hf, hI⟩ := hD.ordered_spectral_integral rate hr x hx.1 ht
  have hpos : 0 < ∫ y in C, f y :=
    (integral_pos_iff_support_of_nonneg_ae hf_nonneg hf).mpr
      (hUpos.trans_le (measure_mono_ae hU_f))
  rw [hI] at hpos
  exact pos_of_mul_pos_right hpos (Real.exp_nonneg _)

end MatrixBMDrift
