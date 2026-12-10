module

public import MatrixBMDrift.BesqVandermondeSource

/-! Observable-state receivers for the central spectral process. These apply
directly to a closed-chamber Markov process through its row-valued inclusion. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace MatrixBMDrift

/-- A fixed-time chamber readout of a Markov observable inherits the actual
chamber transition, without assuming simultaneous pathwise interior support. -/
theorem HasMarkovLaw.map_chamberReadout_observable {Ξ E : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace E] {n : ℕ}
    {P : Measure Ξ} {X : Time → Ξ → E} {Q : MarkovSemigroup E}
    (h : HasMarkovLaw P X Q) (e : E → Row n) (he : Measurable e)
    (fallback : Chamber n) (R : MarkovSemigroup (Chamber n))
    (hStay : ∀ t, ∀ᵐ ω ∂P, e (X t ω) ∈ positiveChamber n)
    (hKernel : ∀ t z, e z ∈ positiveChamber n →
      (Q.kernel t z).map (chamberReadout fallback ∘ e) = R.kernel t (chamberReadout fallback (e z))) :
    HasMarkovLaw P (fun t ω => chamberReadout fallback (e (X t ω))) R := by
  have hm := (measurable_chamberReadout fallback).comp he
  refine ⟨h.1, fun t => hm.comp (h.2.1 t), ?_⟩
  intro s t A B hA hB
  have hsub : naturalPast (fun t ω => chamberReadout fallback (e (X t ω))) s ≤ naturalPast X s := by
    apply iSup_le
    intro u
    exact (MeasurableSpace.comap_le_comap_of_eq_comp _ hm rfl).trans
      (le_iSup (fun v : Iic s => MeasurableSpace.comap (X v) inferInstance) u)
  change P (A ∩ X (s+t) ⁻¹' ((chamberReadout fallback ∘ e) ⁻¹' B)) = _
  rw [h.2.2 s t A ((chamberReadout fallback ∘ e) ⁻¹' B) (hsub _ hA) (hm hB)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (hStay s)] with ω hω
  have hk := congrArg (fun μ : Measure (Chamber n) => μ B) (hKernel t (X s ω) hω)
  rw [Measure.map_apply hm hB] at hk
  exact hk

/-- The exact central density identity identifies the observable readout
with the canonical BESQ Vandermonde transform at every interior state. -/
theorem BesqKilledRandomPathSource.observable_kernel {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {n : ℕ} {ν : ℝ} {fallback : Chamber n}
    (S : BesqKilledRandomPathSource (Ω := Ω) n ν fallback) (hν : 0 ≤ ν)
    (Q : MarkovSemigroup E) (e : E → Row n) (he : Measurable e)
    (hDensity : ∀ t : Time, 0 < t → ∀ z : E, e z ∈ positiveChamber n →
      HasDensityOn ((Q.kernel t z).map e) volume (positiveChamber n) (centralSpectralDensity ν t (e z)))
    (t : Time) (z : E) (hz : e z ∈ positiveChamber n) :
    (Q.kernel t z).map (chamberReadout fallback ∘ e) =
      (S.doobSemigroup hν).kernel t (chamberReadout fallback (e z)) := by
  by_cases ht : t = 0
  · subst t
    rw [Q.zero, (S.doobSemigroup hν).zero, Kernel.id_apply, Kernel.id_apply,
      Measure.map_dirac' ((measurable_chamberReadout fallback).comp he)]
    rfl
  · have htpos : 0 < t := lt_of_le_of_ne bot_le (Ne.symm ht)
    let y : Chamber n := ⟨e z,hz⟩
    have hy : chamberReadout fallback (e z) = y := by
      apply Subtype.ext
      exact chamberReadout_coe_of_mem fallback hz
    have hd := (hDensity t htpos z hz).2.2.trans
      (besqVandermondeKernel_map_hasDensityOn hν t htpos y).2.2.symm
    rw [← Measure.map_map (measurable_chamberReadout fallback) he, hd,
      Measure.map_map (measurable_chamberReadout fallback) measurable_subtype_coe]
    have hid : chamberReadout fallback ∘ (Subtype.val : Chamber n → Row n) = id := by
      funext v
      exact chamberReadout_coe fallback v
    rw [hid, Measure.map_id, hy, S.doobSemigroup_kernel_pos hν t htpos]

/-- Arbitrary ambient states, including the closed spectral chamber: the
identified central kernel and fixed-time interior support imply simultaneous
collision and zero avoidance at every positive time. The canonical killed
BESQ paths and all random-start mixtures are constructed in the proof. -/
theorem ae_positive_time_chamber_of_central_observable {Ξ E : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace E] {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (fallback : Chamber n) (e : E → Row n) (he : Measurable e)
    {P : Measure Ξ} {X : Time → Ξ → E} {Q : MarkovSemigroup E}
    (hLaw : HasMarkovLaw P X Q)
    (hFixed : ∀ s : Time, 0 < s → ∀ᵐ ω ∂P, e (X s ω) ∈ positiveChamber n)
    (hDensity : ∀ t : Time, 0 < t → ∀ z : E, e z ∈ positiveChamber n →
      HasDensityOn ((Q.kernel t z).map e) volume (positiveChamber n) (centralSpectralDensity ν t (e z)))
    (hCont : ∀ᵐ ω ∂P, Continuous (fun t => e (X t ω))) :
    ∀ᵐ ω ∂P, ∀ t : Time, 0 < t → e (X t ω) ∈ positiveChamber n := by
  let := hLaw.1
  obtain ⟨R⟩ := BesqRestartReference.exists_reference n ν hν
  have hs (k : ℕ) : ∀ᵐ ω ∂P, ∀ u : Time,
      e (X (chamberRestartTime k + u) ω) ∈ positiveChamber n := by
    let s := chamberRestartTime k
    let ρ := P.map (fun ω => chamberReadout fallback (e (X s ω)))
    let : IsProbabilityMeasure ρ := by dsimp [ρ]; infer_instance
    let S := R.randomSourceForLaw hν fallback ρ
    have hStay (u : Time) : ∀ᵐ ω ∂P, e (X (s+u) ω) ∈ positiveChamber n := by
      apply hFixed
      exact lt_of_lt_of_le (chamberRestartTime_pos k) (le_add_of_nonneg_right bot_le)
    have hTyped := (hLaw.shift s).map_chamberReadout_observable e he fallback
      (S.doobSemigroup hν) hStay (S.observable_kernel hν Q e he hDensity)
    refine S.ae_chamber_of_markov hν P
      (fun u ω => chamberReadout fallback (e (X (s+u) ω))) hTyped ?_
      (fun u ω => e (X (s+u) ω)) (fun u => he.comp (hLaw.2.1 _)) ?_ ?_
    · simpa only [add_zero] using (R.randomSourceForLaw_initial hν fallback ρ).symm
    · intro u
      exact (hStay u).mono fun _ hu => (chamberReadout_coe_of_mem fallback hu).symm
    · exact hCont.mono fun _ hc => hc.comp (continuous_const.add continuous_id)
  filter_upwards [ae_all_iff.mpr hs] with ω hω t ht
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt ht'
  have hkt : chamberRestartTime k ≤ t := by
    apply le_of_lt
    unfold chamberRestartTime
    exact_mod_cast (show ((k : ℝ) + 1)⁻¹ < (t : ℝ) by simpa only [one_div] using hk)
  simpa only [add_tsub_cancel_of_le hkt] using hω k (t - chamberRestartTime k)

end MatrixBMDrift
