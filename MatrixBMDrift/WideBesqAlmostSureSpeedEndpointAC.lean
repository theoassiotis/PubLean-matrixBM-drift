module
public import MatrixBMDrift.WideBesqAlmostSureSpeedLawTransfer

/-! # Positive-time endpoint absolute continuity for the wide BESQ laws -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace MatrixBMDrift

/-- At every positive time, any two nonnegative initial states have
mutually absolutely continuous endpoint distributions. In particular this
compares the zero entrance to every interior start. -/
theorem wideBesq_speed_kernel_absolutelyContinuous {ν rate x y : ℝ}
    (hν : 0≤ν) (hr : 0≤rate) (hx : 0≤x) (hy : 0≤y) (t : Time) (ht : 0<t) :
    (wideBesqMarkovSemigroup ν rate hν hr).kernel t x ≪
      (wideBesqMarkovSemigroup ν rate hν hr).kernel t y := by
  rw [(wideBesqMarkovSemigroup_hasDensity hν hr hx t ht).2.2,
    (wideBesqMarkovSemigroup_hasDensity hν hr hy t ht).2.2]
  unfold densityOn
  apply (withDensity_absolutelyContinuous _ _).trans
  apply withDensity_absolutelyContinuous'
    ((continuous_wideBesqDensity hν rate t y).measurable.ennreal_ofReal.aemeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  exact (ENNReal.ofReal_pos.mpr (wideBesqDensity_pos hν hr hy hz t ht)).ne'

/-- The actual supplied laws have the same positive-time endpoint null
sets for every pair of nonnegative starts. -/
theorem IsWideBESQ.endpoint_absolutelyContinuous {δ rate x y : ℝ}
    {L : ℝ → Measure RealPath} (h : IsWideBESQ δ rate L) (hδ : 2≤δ)
    (hr : 0≤rate) (hx : 0≤x) (hy : 0≤y) (t : Time) (ht : 0<t) :
    (L x).map (fun w => w.val t) ≪ (L y).map (fun w => w.val t) := by
  rw [h.map_eval_eq_wideBesqMarkovSemigroup hδ hr hx t ht,
    h.map_eval_eq_wideBesqMarkovSemigroup hδ hr hy t ht]
  exact wideBesq_speed_kernel_absolutelyContinuous (by linarith) hr hx hy t ht

end MatrixBMDrift
