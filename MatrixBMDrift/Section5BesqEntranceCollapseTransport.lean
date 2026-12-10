module

public import MatrixBMDrift.Section5BesqEntranceCollapseWeak
public import MatrixBMDrift.Section5RightEdge
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- Every coordinate in an interlacing positive half-array is controlled
by the top row. This estimate survives the coalescing limit. -/
theorem norm_halfArray_le_norm_topRow {n : ℕ} (hn : 0 < n)
    {x : HalfArray n} (hx : InHalfArray x) : ‖x‖ ≤ ‖topRow hn x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro k
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have hEdge := section5RightEdge_mem_closedChamber hx
  have hk : k ≤ topLevel hn := by
    change k.val ≤ 2*n-2
    have := k.isLt
    omega
  have hi : i ≤ section5RightEdgeIndex k := by
    have := i.isLt
    have := section5RightEdgeIndex_last k
    change i.val ≤ (section5RightEdgeIndex k).val
    omega
  rw [Real.norm_eq_abs,abs_of_pos ((hx.1 k).1 i)]
  calc
    x k i ≤ section5RightEdge x k := (hx.1 k).2.monotone hi
    _ ≤ section5RightEdge x (topLevel hn) := hEdge.2 hk
    _ ≤ ‖topRow hn x‖ := by
      rw [section5RightEdge_top hn]
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using
        (norm_le_pi_norm (topRow hn x) ⟨n-1,by omega⟩))

/-- A probability law dominated in norm by a projected marginal
collapses whenever that marginal tends weakly to zero. -/
theorem tendsto_dirac_zero_of_norm_le_map
    {E F ι : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    {l : Filter ι} [l.IsCountablyGenerated]
    (νs : ι → ProbabilityMeasure E) (μs : ι → ProbabilityMeasure F)
    (r : E → F) (hr : Measurable r)
    (hmap : ∀ i, (νs i : Measure E).map r = (μs i : Measure F))
    (hbound : ∀ᶠ i in l, ∀ᵐ z ∂(νs i : Measure E), ‖z‖ ≤ ‖r z‖)
    (hμ : Tendsto μs l (𝓝 (⟨Measure.dirac (0 : F),inferInstance⟩ : ProbabilityMeasure F))) :
    Tendsto νs l (𝓝 (⟨Measure.dirac (0 : E),inferInstance⟩ : ProbabilityMeasure E)) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hfb hfl
  obtain ⟨C,hC⟩ := hfb
  obtain ⟨L,hL⟩ := hfl
  have hC0 : 0 ≤ C := by simpa using hC (0 : E) 0
  let Ff : BoundedContinuousFunction E ℝ :=
    ⟨⟨f,hL.continuous⟩,⟨C,hC⟩⟩
  let H : BoundedContinuousFunction F ℝ :=
    { toFun := fun y => min C ((L : ℝ) * ‖y‖)
      continuous_toFun := continuous_const.min (continuous_const.mul continuous_norm)
      map_bounded' := by
        refine ⟨C,fun x y => ?_⟩
        rw [Real.dist_eq,abs_le]
        have hx0 := le_min hC0 (mul_nonneg L.coe_nonneg (norm_nonneg x))
        have hy0 := le_min hC0 (mul_nonneg L.coe_nonneg (norm_nonneg y))
        have hx1 := min_le_left C ((L : ℝ)*‖x‖)
        have hy1 := min_le_left C ((L : ℝ)*‖y‖)
        constructor <;> linarith }
  have hH0 : H 0 = 0 := by simp [H,hC0]
  have hInt := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) H
  simp only [ProbabilityMeasure.coe_mk,integral_dirac,hH0] at hInt
  simp only [ProbabilityMeasure.coe_mk,integral_dirac]
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hInt
  filter_upwards [hbound] with i hi
  have hfi : Integrable f (νs i : Measure E) := Ff.integrable (μ := (νs i : Measure E))
  have hHri : Integrable (fun z => H (r z)) (νs i : Measure E) := by
    have hh := H.integrable (μ := (μs i : Measure F))
    rw [← hmap i] at hh
    exact hh.comp_aemeasurable hr.aemeasurable
  have heq : (∫ z, H (r z) ∂(νs i : Measure E)) = ∫ y, H y ∂(μs i : Measure F) := by
    rw [← hmap i,integral_map hr.aemeasurable H.continuous.aestronglyMeasurable]
  have hc : (∫ _ : E, f 0 ∂(νs i : Measure E)) = f 0 := by simp
  rw [Real.dist_eq,← hc,← integral_sub hfi (integrable_const _)]
  calc
    _ ≤ ∫ z, ‖f z-f 0‖ ∂(νs i : Measure E) := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm
        (μ := (νs i : Measure E)) (f := fun z => f z-f 0))
    _ ≤ ∫ z, H (r z) ∂(νs i : Measure E) := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hHri
      filter_upwards [hi] with z hz
      change ‖f z-f 0‖ ≤ min C ((L : ℝ)*‖r z‖)
      apply le_min
      · simpa only [Real.dist_eq,Real.norm_eq_abs] using hC z 0
      · have hh := hL.dist_le_mul z 0
        rw [dist_zero_right] at hh
        exact (show ‖f z-f 0‖ ≤ (L : ℝ)*‖z‖ by simpa only [Real.dist_eq,Real.norm_eq_abs] using hh).trans
          (mul_le_mul_of_nonneg_left hz L.coe_nonneg)
    _ = _ := heq

end MatrixBMDrift
