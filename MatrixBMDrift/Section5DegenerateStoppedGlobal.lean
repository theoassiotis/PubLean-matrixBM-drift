module
public import MatrixBMDrift.Section5DegenerateStoppedClocks

/-! Stopped-to-global comparison for actual unperturbed-array competitors.
Concrete joint expanding-box clocks discharge cofinality. The competitor
may collide at its finite endpoint: strict ordering is imposed only on the
global reference and is then transferred by the proved comparison. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open LaguerreGeneral.Internal
namespace MatrixBMDrift

/-- Actual prefix equations on the explicit expanding-box clocks imply
comparison throughout every live prefix. There is no assumed prefix
agreement or cofinal clock premise. -/
theorem degenerateStrong_compare_live_competitor
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X W L U Y LP UP : Time → Ω → HalfArray n} {a b : ℝ → ℝ}
    (h : IsReflectedHalfArray P X W L U a (degenerateArrayDrift a b))
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    (hYa : StronglyAdapted (degenerateStoppedOriginalFiltration h)
      (fun t (ω : NullMeasurableSpace Ω P) => Y t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (q : Time → Ω → ℝ)
    (hqa : StronglyAdapted (degenerateStoppedOriginalFiltration h)
      (fun t (ω : NullMeasurableSpace Ω P) => q t ω))
    (hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω))
    (hq0 : ∀ᵐ ω ∂P, 0≤q 0 ω)
    (S : ∀ k : ℕ, DegenerateStoppedCompetitor h
      (fun ω => -(degenerateStoppedRadius X Y k ω+1))
      (fun ω => degenerateStoppedRadius X Y k ω+1)
      (boundedClosedExitTime (degenerateStoppedBoxSensor X Y q k) (k+1)) Y LP UP)
    (lifetime : Ω → WithTop Time)
    (hLive : ∀ᵐ ω ∂P, ∀ t : Time, (t : WithTop Time)<lifetime ω → ∀ s≤t, 0<q s ω)
    (h0 : X 0 =ᵐ[P] Y 0) :
    ∀ᵐ ω ∂P, ∀ t : Time, (t : WithTop Time)<lifetime ω →
      X t ω=Y t ω ∧ L t ω=LP t ω ∧ U t ω=UP t ω := by
  have hXc := h.2.2.2.2.2.2.2.1.mono fun _ hg => hg.2.1
  have hBounds (k : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤
      boundedClosedExitTime (degenerateStoppedBoxSensor X Y q k) (k+1) ω,
      ∀ j : Particle n, -(degenerateStoppedRadius X Y k ω+1)<X t ω j.1 j.2 ∧
        X t ω j.1 j.2<degenerateStoppedRadius X Y k ω+1 := by
    filter_upwards [hXc,hYc,hqc,hq0] with ω hx hy hq h0 t ht j
    exact (degenerateStoppedBoxSensor_bounds k (k+1) ω hx hy hq h0 t ht j).1
  have hCovers : ∀ᵐ ω ∂P, ∀ t : Time, (t : WithTop Time)<lifetime ω →
      ∃ k, t ≤ boundedClosedExitTime (degenerateStoppedBoxSensor X Y q k) (k+1) ω := by
    filter_upwards [hXc,hYc,hLive] with ω hx hy hl t ht
    exact degenerateStoppedBoxSensor_covers ω t hx hy (hl t ht)
  apply degenerateStrong_compare_localized_competitor h R hYW hYWD
    (fun k ω => -(degenerateStoppedRadius X Y k ω+1))
    (fun k ω => degenerateStoppedRadius X Y k ω+1)
    (fun k ω => by linarith [degenerateStoppedRadius_positive X Y k ω])
    (degenerateStoppedBoxSensor X Y q) (fun k => k+1)
  · intro k
    exact degenerateStoppedBoxSensor_adapted h.degenerateStopped_positions_adapted hYa hqa k
  · intro k
    filter_upwards [hXc,hYc,hqc] with ω hx hy hq
    exact degenerateStoppedBoxSensor_continuous k ω hx hy hq
  · exact hBounds
  · exact S
  · exact hCovers
  · exact h0

/-- A maximal collision competitor is global and indistinguishable from
the supplied Proposition5.6 array, including its two separate pushes.
The only endpoint premise is the actual same-level collision defining
its finite lifetime; no endpoint agreement or endpoint strictness is assumed. -/
theorem degenerateStrong_stopped_collision_competitor_global
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X W L U Y LP UP : Time → Ω → HalfArray n} {a b : ℝ → ℝ}
    (h : IsReflectedHalfArray P X W L U a (degenerateArrayDrift a b))
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    (hYa : StronglyAdapted (degenerateStoppedOriginalFiltration h)
      (fun t (ω : NullMeasurableSpace Ω P) => Y t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (q : Time → Ω → ℝ)
    (hqa : StronglyAdapted (degenerateStoppedOriginalFiltration h)
      (fun t (ω : NullMeasurableSpace Ω P) => q t ω))
    (hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω))
    (hq0 : ∀ᵐ ω ∂P, 0≤q 0 ω)
    (S : ∀ k : ℕ, DegenerateStoppedCompetitor h
      (fun ω => -(degenerateStoppedRadius X Y k ω+1))
      (fun ω => degenerateStoppedRadius X Y k ω+1)
      (boundedClosedExitTime (degenerateStoppedBoxSensor X Y q k) (k+1)) Y LP UP)
    (lifetime : Ω → WithTop Time)
    (hLive : ∀ᵐ ω ∂P, ∀ t : Time, (t : WithTop Time)<lifetime ω → ∀ s≤t, 0<q s ω)
    (hCollision : ∀ᵐ ω ∂P, ∀ r : Time, lifetime ω=(r : WithTop Time) →
      DegenerateArraySameLevelCollision (Y r ω))
    (h0 : X 0 =ᵐ[P] Y 0) :
    (∀ᵐ ω ∂P, lifetime ω=⊤) ∧
      (∀ᵐ ω ∂P, ∀ t, X t ω=Y t ω ∧ L t ω=LP t ω ∧ U t ω=UP t ω) := by
  have hAgree := degenerateStrong_compare_live_competitor h R hYW hYWD hYa hYc q hqa hqc hq0 S lifetime hLive h0
  have hLife := degenerateStopped_lifetime_eq_top_of_comparison lifetime
    (h.2.2.2.2.2.2.2.1.mono fun _ hg => ⟨hg.2.1,hg.1⟩) hYc h0
    (hAgree.mono fun _ hh t ht => (hh t ht).1) hCollision
  exact ⟨hLife,degenerateStopped_allTime_agreement_of_lifetime_top hLife hAgree⟩

end MatrixBMDrift
