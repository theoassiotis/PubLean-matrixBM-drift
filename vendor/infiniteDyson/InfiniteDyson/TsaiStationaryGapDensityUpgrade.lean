module

public import InfiniteDyson.TsaiStationaryGapDensityCompact
public import InfiniteDyson.TsaiStationaryGapDensityBessel
public import InfiniteDyson.TsaiCommonBlockEvent

/-! The compact-time upgrade in Tsai, arXiv:1405.6692v3, Lemmas 5.3–5.4.
The only process-specific comparison is its actual same-driver forward
Bessel control; the stationary endpoint densities and Bessel probabilities
are combined here on a countable common event. -/

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω}

/-- An arbitrary field with fixed-time lower densities and
same-driver Bessel displacement bounds has the source compact-time lower
density. No continuity of the field is used. -/
theorem ae_compact_gap_lower_density_of_bessel_controls
    (hB : BrownianFamily P F B) {β γ : ℝ} (hβ : 1 ≤ β)
    (Z : Time → ℤ → Ω → ℝ)
    (hfixed : ∀ t : Time, ∀ᵐ ω ∂P, TsaiFixedGapLowerDensity γ (fun i => Z t i ω))
    (hforward : ∀ (s T h : Time), s ≤ T → T-s ≤ h →
      ∀ Q : ℤ → Time → Ω → ℝ,
        (∀ i, ∀ᵐ ω ∂P, NonnegativeReciprocalPath β
          (fun t => brownianShift B s (i+1) t ω-brownianShift B s i t ω)
          (fun t => Q i t ω) ∧ ∀ t, 0<t → 0<Q i t ω) →
        ∀ᵐ ω ∂P, ∀ t ∈ Icc s T, ∀ i,
          Z T i ω-Z t i ω ≤ besselPrefixSup (fun t => Q i t ω) 0 h)
    (T : Time) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∃ M : ℕ, ∀ m : ℤ, M ≤ m.natAbs → m ≠ 0 →
      ∀ t ≤ T, γ-ε ≤ gapAverage (fun i => Z t i ω) 1 m := by
  have hβ0 : 0 ≤ β := by linarith
  obtain ⟨δ,hδ,hsmall⟩ := exists_small_bessel_prefix_horizon β (show 0<ε/2 by positivity)
  obtain ⟨n,hn,hwidth⟩ := exists_tsai_time_grid_fine T hδ
  obtain ⟨Q,hQa,hQ,_⟩ := hB.exists_countable_shifted_bessel_gaps β hβ (tsaiTimeGrid T n)
  have hQr (j : Fin (n+1)) (i : ℤ) : ∀ᵐ ω ∂P,
      NonnegativeReciprocalPath β
        (fun t => brownianShift B (tsaiTimeGrid T n j) (i+1) t ω-
          brownianShift B (tsaiTimeGrid T n j) i t ω) (fun t => Q j i t ω) ∧
          ∀ t, 0<t → 0<Q j i t ω := by
    simpa only [brownianShift] using hQ.mono (fun ω hω => hω j i)
  have hgrid (j : Fin n) : tsaiTimeGrid T n j.castSucc ≤ tsaiTimeGrid T n j.succ := by
    dsimp [tsaiTimeGrid]
    apply mul_le_mul_of_nonneg_right _ zero_le
    exact_mod_cast (Nat.le_succ j.val)
  have hstep (j : Fin n) := hforward (tsaiTimeGrid T n j.castSucc)
    (tsaiTimeGrid T n j.succ) (T/(n:Time)) (hgrid j)
    (by rw [tsaiTimeGrid_elapsed T hn j]) (Q j.castSucc) (hQr j.castSucc)
  have hcaps (j : Fin n) := (hB.deterministicShift (tsaiTimeGrid T n j.castSucc)).ae_eventually_signed_besselPrefix_average_le hβ0 (Q j.castSucc) (hQa j.castSucc)
      (hQr j.castSucc) (T/(n:Time)) (hsmall _ hwidth)
  filter_upwards [ae_all_iff.mpr hstep, ae_all_iff.mpr hcaps,
    ae_all_iff.mpr (fun j : Fin n => hfixed (tsaiTimeGrid T n j.succ))] with ω hs hc hd
  apply tsai_fixed_density_finite_cover hε T (fun t i => Z t i ω)
    (fun j : Fin n => tsaiTimeGrid T n j.succ)
    (fun j i => besselPrefixSup (fun t => Q j.castSucc i t ω) 0 (T/(n:Time)))
  · intro t ht
    obtain ⟨j,hj⟩ := exists_tsai_time_grid_interval T hn ht
    exact ⟨j, hs j t hj⟩
  · exact hd
  · exact hc

/-- Countably many deterministic horizons and positive error tolerances
produce one common event for the full compact-time lower-density class. -/
theorem ae_uniformGapLowerDensity_of_fixed_density_bessel_controls
    (hB : BrownianFamily P F B) {β γ : ℝ} (hβ : 1 ≤ β)
    (Z : Time → ℤ → Ω → ℝ)
    (hfixed : ∀ t : Time, ∀ᵐ ω ∂P, TsaiFixedGapLowerDensity γ (fun i => Z t i ω))
    (hforward : ∀ (s T h : Time), s ≤ T → T-s ≤ h →
      ∀ Q : ℤ → Time → Ω → ℝ,
        (∀ i, ∀ᵐ ω ∂P, NonnegativeReciprocalPath β
          (fun t => brownianShift B s (i+1) t ω-brownianShift B s i t ω)
          (fun t => Q i t ω) ∧ ∀ t, 0<t → 0<Q i t ω) →
        ∀ᵐ ω ∂P, ∀ t ∈ Icc s T, ∀ i,
          Z T i ω-Z t i ω ≤ besselPrefixSup (fun t => Q i t ω) 0 h) :
    ∀ᵐ ω ∂P, UniformGapLowerDensity γ (fun t i => Z t i ω) := by
  have h (N k : ℕ) := ae_compact_gap_lower_density_of_bessel_controls hB hβ Z hfixed hforward
    ((N+1:ℕ):Time) (ε := 1/((k:ℝ)+1)) (by positivity)
  filter_upwards [ae_all_iff.mpr (fun N => ae_all_iff.mpr (h N))] with ω hω
  intro T ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (T:ℝ)
  have hT : T ≤ ((N+1:ℕ):Time) := by
    change (T:ℝ) ≤ ((N+1:ℕ):ℝ)
    exact hN.le.trans (by simp only [Nat.cast_add, Nat.cast_one]; linarith)
  obtain ⟨k,hk⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds hε)).exists
  obtain ⟨M,hM⟩ := hω N k
  refine ⟨M, ?_⟩
  intro m hm hm0 t ht
  exact (by linarith : γ-ε ≤ γ-1/((k:ℝ)+1)).trans (hM m hm hm0 t (ht.trans hT))

end InfiniteDyson
