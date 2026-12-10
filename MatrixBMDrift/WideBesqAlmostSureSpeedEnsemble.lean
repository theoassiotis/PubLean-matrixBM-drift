module
public import MatrixBMDrift.WideBesqAlmostSureSpeed

/-! # Simultaneous actual-law speed and eventual pathwise ordering

The finite-product statement and its conditioned-law consumer use the actual
scalar path laws and absolute continuity of conditioning.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace MatrixBMDrift

/-- One full-measure event carries the continuous-time speed of every
coordinate under the actual finite independent path law. -/
theorem independentWideBesq_ae_quadratic_speed {n : ℕ} {δ : ℝ}
    (hδ : 2≤δ) (rate x : Row n) (hr : ∀ i, 0≤rate i) (hx : ∀ i, 0<x i)
    (laws : Fin n → ℝ → Measure RealPath) (hLaw : ∀ i, IsWideBESQ δ (rate i) (laws i)) :
    ∀ᵐ w ∂independentLaw laws x, ∀ i,
      Tendsto (fun t : Time => observe t w i/(t : ℝ)^2) atTop (𝓝 (2*rate i)) := by
  let (i : Fin n) : IsProbabilityMeasure (laws i (x i)) := (hLaw i).hasMarkovLaw_canonical hδ (hr i) (hx i).le |>.1
  apply ae_all_iff.mpr
  intro i
  exact (measurePreserving_eval (fun i => laws i (x i)) i).quasiMeasurePreserving.ae
    ((hLaw i).ae_tendsto_quadratic_speed hδ (hr i) (hx i))

/-- The same simultaneous pathwise speeds hold under eternal
noncollision conditioning, by its actual absolute continuity. -/
theorem conditionedWideBesq_ae_quadratic_speed {n : ℕ} {δ : ℝ}
    (hδ : 2≤δ) (rate x : Row n) (hr : ∀ i, 0≤rate i) (hx : ∀ i, 0<x i)
    (laws : Fin n → ℝ → Measure RealPath) (hLaw : ∀ i, IsWideBESQ δ (rate i) (laws i)) :
    ∀ᵐ w ∂ProbabilityTheory.cond (independentLaw laws x) (noCollision (Ioi 0)), ∀ i,
      Tendsto (fun t : Time => observe t w i/(t : ℝ)^2) atTop (𝓝 (2*rate i)) :=
  (independentWideBesq_ae_quadratic_speed hδ rate x hr hx laws hLaw).filter_mono
    ProbabilityTheory.cond_absolutelyContinuous.ae_le

/-- Distinct ordered rates give eventual ordering on one full-measure
event at every sufficiently large continuous time. This is stronger than
the deterministic-time asymptotic-ordering probability limit. -/
theorem independentWideBesq_ae_eventually_strictMono {n : ℕ} {δ : ℝ}
    (hδ : 2≤δ) (rate x : Row n) (horder : StrictMono rate)
    (hr : ∀ i, 0≤rate i) (hx : ∀ i, 0<x i)
    (laws : Fin n → ℝ → Measure RealPath) (hLaw : ∀ i, IsWideBESQ δ (rate i) (laws i)) :
    ∀ᵐ w ∂independentLaw laws x, ∀ᶠ t : Time in atTop, StrictMono (observe t w) := by
  filter_upwards [independentWideBesq_ae_quadratic_speed hδ rate x hr hx laws hLaw] with w hw
  have hij : ∀ i j : Fin n, ∀ᶠ t : Time in atTop, i<j → observe t w i<observe t w j := by
    intro i j
    by_cases h : i<j
    · have hlim := (hw j).sub (hw i)
      have hp : 0<2*rate j-2*rate i := by linarith [horder h]
      filter_upwards [hlim.eventually (Ioi_mem_nhds hp),eventually_ge_atTop (1 : Time)] with t ht ht1 _
      have hs : 0<(t : ℝ)^2 := sq_pos_of_pos (by exact_mod_cast (zero_lt_one.trans_le ht1))
      have hdiv : observe t w i/(t : ℝ)^2<observe t w j/(t : ℝ)^2 := by linarith
      exact (div_lt_div_iff_of_pos_right hs).mp hdiv
    · exact Filter.Eventually.of_forall fun _ hi => False.elim (h hi)
  filter_upwards [Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hij i))] with t ht
  exact fun i j hij => ht i j hij

end MatrixBMDrift
