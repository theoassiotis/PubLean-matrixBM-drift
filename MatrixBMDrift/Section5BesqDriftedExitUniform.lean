module

public import MatrixBMDrift.Section5BesqDriftedExitComparison

/-! Uniform drifted upper-exit control from genuine central chamber path
laws. All gauge bounds, normalization and change-of-path-law are proved. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open PositiveTimePathLaw
namespace MatrixBMDrift

/-- The exact normalized drift tilt has uniform short-time exits whenever
the reference is an actual central chamber law with the specified source. -/
theorem exists_besqDriftHorizon_uniform_small_exit {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (hn : 0 < n) {ν ε δ : ℝ} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∃ T : Time, 0 < T ∧
      ∀ (x : Chamber n) (S : BesqKilledPathSource (Ω := Ω) n ν x)
        (P : Measure C(Time,Chamber n)), ‖x.val‖ < r →
        HasMarkovLaw P (fun t p => p t) (S.doobSemigroup hν) →
        (∀ᵐ p ∂P, p 0 = x) →
        besqDriftHorizonMeasure P ν μ.val T
          (elapsedExit (⟨Subtype.val,continuous_subtype_val⟩ : C(Chamber n,Row n)) 0 ε T)
            ≤ ENNReal.ofReal δ := by
  let η := min (δ/8) (1/2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη₁ : η ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hηδ : η ≤ δ/8 := min_le_left _ _
  obtain ⟨a,ha,T₀,hT₀,hRatio⟩ := exists_besqDrift_ratio_near_one hν μ hμ hη
  obtain ⟨b,hb,T₁,hT₁,hCentral⟩ := exists_besqVandermonde_uniform_small_exit
    (Ω := Ω) hn hν (lt_min hε ha) (show 0 < δ/8 by positivity)
  let T := min T₁ (T₀/2)
  have hT : 0 < T := lt_min hT₁ (div_pos hT₀ (by norm_num))
  have hTT₁ : T ≤ T₁ := min_le_left _ _
  have hTT₀ : T < T₀ := (min_le_right T₁ (T₀/2)).trans_lt (by
    exact (div_lt_self hT₀ (by norm_num)))
  refine ⟨min a b,lt_min ha hb,T,hT,?_⟩
  intro x S P hx hP hs
  have hc := hCentral x S P (hx.trans_le (min_le_right _ _)) hP hs
  have hBound (y : ℝ) (hy : min ε a ≤ y) :
      P (elapsedExit (⟨Subtype.val,continuous_subtype_val⟩ : C(Chamber n,Row n)) 0 y T)
        ≤ ENNReal.ofReal (δ/8) := by
    apply (measure_mono ?_).trans hc
    rintro p ⟨t,ht,hv⟩
    exact ⟨t,ht.trans hTT₁,hy.trans hv⟩
  have he := besqDriftHorizon_exit_le hν μ hμ S P hP hs
    (hx.trans_le (min_le_left _ _)) hη.le hη₁ T (fun u v hu hv => hRatio T u v hTT₀ hu hv)
    (show 0 ≤ δ/8 by positivity) (hBound ε (min_le_left _ _)) (hBound a (min_le_right _ _))
  apply he.trans (ENNReal.ofReal_le_ofReal ?_)
  have hprod := mul_le_mul_of_nonneg_right hη₁ (show 0 ≤ δ/8 by positivity)
  nlinarith

private theorem clampRow_exit_preimage {n : ℕ} (ε : ℝ) (T : Time) :
    besqDriftClampRow (n := n) T ⁻¹' elapsedExit (ContinuousMap.id (Row n)) 0 ε T =
      elapsedExit (ContinuousMap.id (Row n)) 0 ε T := by
  ext p
  constructor <;> rintro ⟨t,ht,hv⟩ <;> refine ⟨t,ht,?_⟩
  · simpa only [besqDriftClampRow,ContinuousMap.coe_mk,ContinuousMap.id_apply,min_eq_left ht] using hv
  · simpa only [besqDriftClampRow,ContinuousMap.coe_mk,ContinuousMap.id_apply,min_eq_left ht] using hv

private theorem clampChamber_exit_preimage {n : ℕ} (ε : ℝ) (T : Time) :
    besqDriftClampChamber (n := n) T ⁻¹' elapsedExit (ContinuousMap.id (Row n)) 0 ε T =
      elapsedExit (⟨Subtype.val,continuous_subtype_val⟩ : C(Chamber n,Row n)) 0 ε T := by
  ext p
  constructor <;> rintro ⟨t,ht,hv⟩ <;> refine ⟨t,ht,?_⟩
  · simpa only [besqDriftClampChamber,ContinuousMap.coe_mk,ContinuousMap.id_apply,min_eq_left ht] using hv
  · simpa only [besqDriftClampChamber,ContinuousMap.coe_mk,ContinuousMap.id_apply,min_eq_left ht] using hv

/-- Uniform short-time upper exits for every actual supported drifted law,
relative to any genuine central reference law with the same strict start.
No drifted/central path comparison, gauge regularity, or exit estimate is an
input; the reference law and its actual killed BESQ source are retained. -/
theorem exists_besqDrift_uniform_small_exit_of_central_laws {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (hn : 0 < n) {ν ε δ : ℝ} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∃ T : Time, 0 < T ∧
      ∀ (x : Chamber n) (S : BesqKilledPathSource (Ω := Ω) n ν x)
        (P : Measure C(Time,Chamber n)) (D : Measure C(Time,Row n))
        (Q : MarkovSemigroup (Row n)), ‖x.val‖ < r →
        HasMarkovLaw P (fun t p => p t) (S.doobSemigroup hν) →
        (∀ᵐ p ∂P, p 0 = x) →
        HasInteriorDensity Q (driftSpectralDensity ν μ.val) →
        HasMarkovLaw D (fun t p => p t) Q →
        (∀ᵐ p ∂D, p 0 = x.val) →
        (∀ t, ∀ᵐ p ∂D, p t ∈ positiveChamber n) →
        D (elapsedExit (ContinuousMap.id (Row n)) 0 ε T) ≤ ENNReal.ofReal δ := by
  obtain ⟨r,hr,T,hT,hBound⟩ := exists_besqDriftHorizon_uniform_small_exit (Ω := Ω) hn hν μ hμ hε hδ
  refine ⟨r,hr,T,hT,?_⟩
  intro x S P D Q hx hP hPs hQ hD hDs hSupp
  have hPrefix := besqDrift_path_prefix_eq_horizonMeasure hν μ hμ S P hP hPs Q hQ D hD hDs hSupp T
  have he := congrArg (fun M : Measure C(Time,Row n) =>
    M (elapsedExit (ContinuousMap.id (Row n)) 0 ε T)) hPrefix
  rw [Measure.map_apply (measurable_besqDriftClampRow T) (measurableSet_elapsedExit _ _ _ _),
    Measure.map_apply (measurable_besqDriftClampChamber T) (measurableSet_elapsedExit _ _ _ _),
    clampRow_exit_preimage,clampChamber_exit_preimage] at he
  rw [he]
  exact hBound x S P hx hP hPs

end MatrixBMDrift
