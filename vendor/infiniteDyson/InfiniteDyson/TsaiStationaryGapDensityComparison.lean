module

public import InfiniteDyson.TsaiForcedGapComparison
public import InfiniteDyson.TsaiDensityPropagationDrift

/-! The Bessel control needed by Tsai's stationary compact-time density
argument, derived directly from a positive forced reciprocal equation. -/

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory
open scoped BigOperators NNReal Topology
namespace InfiniteDyson

/-- A positive forced gap with continuous nonnegative evaluated compression
has the short-window forward displacement bound, at every earlier time
in the interval, against the actual same-driver Bessel prefix. -/
theorem tsaiForcedGapEquation_elapsed_bessel_control
    {β a : ℝ} (hβ : 0 ≤ β) {W X : Time → ℝ} {C : ℝ → Time → ℝ}
    (hXc : Continuous X) (hXp : ∀ t, 0<X t)
    (hCc : Continuous (fun t => C (X t) t)) (hCn : ∀ t, 0≤C (X t) t)
    (hXe : TsaiForcedGapEquation β a W X C)
    (s T h : Time) (hsT : s≤T) (hTh : T-s≤h)
    {Q : Time → ℝ}
    (hQ : NonnegativeReciprocalPath β (fun t => W (s+t)-W s) Q)
    (hQp : ∀ t, 0<t → 0<Q t) :
    ∀ u ∈ Icc s T, X T-X u ≤ besselPrefixSup Q 0 h := by
  obtain ⟨hcont,hnonneg,hpos,hQi,hQe⟩ := hQ.physical_clock s hQp T hsT
  let f : Time → ℝ := fun t => (X t)⁻¹-C (X t) t
  have hfc : Continuous f := (hXc.inv₀ (fun t => (hXp t).ne')).sub hCc
  have hfi (u v : ℝ) : IntervalIntegrable (fun r : ℝ => f r.toNNReal) volume u v :=
    (hfc.comp continuous_real_toNNReal).intervalIntegrable u v
  have hLe (v : Time) (_ : v ∈ Icc s T) :
      X v = X s+(W v-W s)+∫ r in (s:ℝ)..(v:ℝ), β*f r.toNNReal := by
    rw [intervalIntegral.integral_const_mul]
    have hv := hXe v
    have hs := hXe s
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hfi 0 (s:ℝ)) (hfi (s:ℝ) (v:ℝ))
    change (∫ r in (0:ℝ)..(s:ℝ), f r.toNNReal)+
      (∫ r in (s:ℝ)..(v:ℝ), f r.toNNReal) = ∫ r in (0:ℝ)..(v:ℝ), f r.toNNReal at hadd
    change X v = a+W v+β*∫ r in (0:ℝ)..(v:ℝ), f r.toNNReal at hv
    change X s = a+W s+β*∫ r in (0:ℝ)..(s:ℝ), f r.toNNReal at hs
    nlinarith
  have hD (v : Time) (_ : v ∈ Icc s T) : β*f v ≤ β/X v := by
    dsimp [f]
    have hn := mul_nonneg hβ (hCn v)
    simp only [div_eq_mul_inv]
    nlinarith
  have hcomp := gap_displacement_le_bessel_of_drift_upper X (physicalBesselPath s Q)
    (fun t => β*f t) W hβ hXc hcont hXp hnonneg hpos hD
      (fun u v => (hfi u v).const_mul β) hQi hLe hQe
  intro u hu
  apply (hcomp u hu T ⟨hu.2,le_rfl⟩).trans
  exact le_csSup ((isCompact_Icc.image hQ.1).bddAbove)
    (mem_image_of_mem Q (show T-s ∈ Icc 0 h from ⟨zero_le,hTh⟩))

/-- Almost-sure field version for the actual adjacent Brownian difference.
This supplies exactly the comparison premise of the compact-time upgrade. -/
theorem ae_tsaiForcedGapEquation_elapsed_bessel_control
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {β : ℝ} (hβ : 0≤β) {B Z : Particles Ω}
    {a : ℤ → ℝ} {C : ℤ → Ω → ℝ → Time → ℝ}
    (hZ : ∀ᵐ ω ∂P, ∀ i,
      Continuous (fun t => Z i t ω) ∧ (∀ t,0<Z i t ω) ∧
      Continuous (fun t => C i ω (Z i t ω) t) ∧ (∀ t,0≤C i ω (Z i t ω) t) ∧
      TsaiForcedGapEquation β (a i) (fun t => B (i+1) t ω-B i t ω)
        (fun t => Z i t ω) (C i ω))
    (s T h : Time) (hsT : s≤T) (hTh : T-s≤h)
    (Q : ℤ → Time → Ω → ℝ)
    (hQ : ∀ i, ∀ᵐ ω ∂P, NonnegativeReciprocalPath β
      (fun t => brownianShift B s (i+1) t ω-brownianShift B s i t ω)
      (fun t => Q i t ω) ∧ ∀ t,0<t → 0<Q i t ω) :
    ∀ᵐ ω ∂P, ∀ u ∈ Icc s T, ∀ i,
      Z i T ω-Z i u ω ≤ besselPrefixSup (fun t => Q i t ω) 0 h := by
  filter_upwards [hZ,ae_all_iff.mpr hQ] with ω hZ hQ
  intro u hu i
  have he : (fun t => brownianShift B s (i+1) t ω-brownianShift B s i t ω) =
      (fun t => (B (i+1) (s+t) ω-B i (s+t) ω)-(B (i+1) s ω-B i s ω)) := by
    funext t
    dsimp [brownianShift]
    ring
  have hq := hQ i
  rw [he] at hq
  exact tsaiForcedGapEquation_elapsed_bessel_control hβ (hZ i).1 (hZ i).2.1
    (hZ i).2.2.1 (hZ i).2.2.2.1 (hZ i).2.2.2.2 s T h hsT hTh hq.1 hq.2 u hu

end InfiniteDyson
