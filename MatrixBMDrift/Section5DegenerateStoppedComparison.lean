module
public import MatrixBMDrift.Section5DegenerateStoppedSupplied

/-! Comparison with a genuinely stopped competitor of Proposition5.6.
The reference is the actual global supplied solution; the competitor only
supplies equations on the displayed stopped prefix. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open LaguerreGeneral.Internal
namespace MatrixBMDrift

/-- A stopped competitor on the completed original Brownian basis.
This certificate imposes no equation after `cutoff`. -/
abbrev DegenerateStoppedCompetitor
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X W L U : Time → Ω → HalfArray n} {a b : ℝ → ℝ}
    (h : IsReflectedHalfArray P X W L U a (degenerateArrayDrift a b))
    (l u : Ω → ℝ) (cutoff : Ω → Time) (Y LP UP : Time → Ω → HalfArray n) :=
  letI : IsProbabilityMeasure P.completion := completion_probability P
  DegenerateStoppedArrayPrefix P.completion (fun t (ω : NullMeasurableSpace Ω P) => W t ω)
    h.degenerateStopped_brownian (degenerateStoppedOriginalFiltration h)
    h.degenerateStopped_driver_adapted h.degenerateStopped_driver_independent
    a b l u cutoff (fun t (ω : NullMeasurableSpace Ω P) => Y t ω)
    (fun t (ω : NullMeasurableSpace Ω P) => LP t ω) (fun t (ω : NullMeasurableSpace Ω P) => UP t ω)

/-- Every actual stopped competitor agrees with the constructed/supplied
global array, through its compact raw closed-exit prefix. Original sample
points and Brownian paths are retained; both actual pushes are compared. -/
theorem degenerateStrong_compare_stopped_competitor
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X W L U Y LP UP : Time → Ω → HalfArray n} {a b : ℝ → ℝ}
    (h : IsReflectedHalfArray P X W L U a (degenerateArrayDrift a b))
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    {l u : Ω → ℝ} (hlu : ∀ ω, l ω<u ω) (q : Time → Ω → ℝ) (T : Time)
    (hqa : StronglyAdapted (degenerateStoppedOriginalFiltration h)
      (fun t (ω : NullMeasurableSpace Ω P) => q t ω))
    (hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω))
    (hBound : ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime q T ω, ∀ j : Particle n,
      l ω<X t ω j.1 j.2 ∧ X t ω j.1 j.2<u ω)
    (S : DegenerateStoppedCompetitor h l u (boundedClosedExitTime q T) Y LP UP)
    (h0 : X 0 =ᵐ[P] Y 0) :
    ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime q T ω,
      X t ω=Y t ω ∧ L t ω=LP t ω ∧ U t ω=UP t ω := by
  letI : IsProbabilityMeasure P.completion := completion_probability P
  obtain ⟨A⟩ := h.exists_degenerateStoppedPrefix R l u (boundedClosedExitTime q T) hBound
  have hh := degenerateStoppedArrayPrefix_path_push_unique
    (Ω := NullMeasurableSpace Ω P) (P := P.completion) hYW hYWD hlu hqa hqc A S
      (h.2.2.2.2.2.2.2.1.mono fun _ hg t _ => hg.1 t) h0
  exact hh

/-- An explicit cofinal family of actual compact prefix certificates gives
comparison throughout an arbitrary lifetime. The cofinal clock premise is
visible: this theorem does not silently treat an arbitrary stopping time
as the closed exit of a continuous adapted sensor. -/
theorem degenerateStrong_compare_localized_competitor
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X W L U Y LP UP : Time → Ω → HalfArray n} {a b : ℝ → ℝ}
    (h : IsReflectedHalfArray P X W L U a (degenerateArrayDrift a b))
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    (l u : ℕ → Ω → ℝ) (hlu : ∀ k ω, l k ω<u k ω) (q : ℕ → Time → Ω → ℝ) (T : ℕ → Time)
    (hqa : ∀ k, StronglyAdapted (degenerateStoppedOriginalFiltration h)
      (fun t (ω : NullMeasurableSpace Ω P) => q k t ω))
    (hqc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => q k t ω))
    (hBound : ∀ k, ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime (q k) (T k) ω, ∀ j : Particle n,
      l k ω<X t ω j.1 j.2 ∧ X t ω j.1 j.2<u k ω)
    (S : ∀ k, DegenerateStoppedCompetitor h (l k) (u k) (boundedClosedExitTime (q k) (T k)) Y LP UP)
    (lifetime : Ω → WithTop Time)
    (hCover : ∀ᵐ ω ∂P, ∀ t : Time, (t : WithTop Time)<lifetime ω →
      ∃ k, t ≤ boundedClosedExitTime (q k) (T k) ω)
    (h0 : X 0 =ᵐ[P] Y 0) :
    ∀ᵐ ω ∂P, ∀ t : Time, (t : WithTop Time)<lifetime ω →
      X t ω=Y t ω ∧ L t ω=LP t ω ∧ U t ω=UP t ω := by
  have hk (k : ℕ) := degenerateStrong_compare_stopped_competitor h R hYW hYWD
    (hlu k) (q k) (T k) (hqa k) (hqc k) (hBound k) (S k) h0
  filter_upwards [ae_all_iff.mpr hk,hCover] with ω hh hc t ht
  obtain ⟨k,hk⟩ := hc t ht
  exact hh k t hk

end MatrixBMDrift
