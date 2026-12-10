module

public import InfiniteDyson.TsaiPaddedLimitPositivityBrownian
public import InfiniteDyson.TsaiPaddedBackwardBessel

/-! Compact-time positivity for a decreasing array of actual lower-density
gap solutions, the unlagged case of Tsai Proposition 5.6. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- A deterministic short time makes the actual Bessel cap mean smaller
than any prescribed positive number. -/
theorem exists_tsai_small_bessel_horizon (β a : ℝ) (ha : 0 < a) :
    ∃ h : Time, 0 < h ∧
      4 * brownianPrefixMeanConstant * Real.sqrt (h:ℝ) + Real.sqrt (2*β*(h:ℝ)) < a := by
  have ht : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hs := ((Real.continuous_sqrt.tendsto 0).comp ht).const_mul (4*brownianPrefixMeanConstant)
  have htβ : Tendsto (fun n : ℕ => 2*β*(((n+1:ℕ):ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa using ht.const_mul (2*β)
  have hb := (Real.continuous_sqrt.tendsto 0).comp htβ
  have hh : Tendsto (fun n : ℕ => 4*brownianPrefixMeanConstant*Real.sqrt (((n+1:ℕ):ℝ)⁻¹) +
      Real.sqrt (2*β*(((n+1:ℕ):ℝ)⁻¹))) atTop (𝓝 0) := by simpa using hs.add hb
  obtain ⟨n,hn⟩ := (hh.eventually_lt_const ha).exists
  refine ⟨⟨((n+1:ℕ):ℝ)⁻¹,by positivity⟩, ?_, hn⟩
  change (0:ℝ) < ((n+1:ℕ):ℝ)⁻¹
  positivity

/-- Actual stochastic Proposition 5.6 for an unlagged monotone array.
Only the source lower-density and positive initial-limit assumptions remain;
compact-time positivity is a conclusion. -/
theorem ae_tsaiGapArrayLimit_compact_lower_of_solutions
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {B : Particles Ω} (hB : BrownianFamily P F B)
    {β ρ : ℝ} (hβ : 1 ≤ β) (hρ : 0 < ρ)
    {ρn : ℕ → ℝ} {x : ℕ → ℤ → ℝ} {Q : ℕ → Particles Ω}
    (hQ : ∀ n, LowerDensityGapSolution P F B (Q n) β (ρn n) (x n))
    (hanti : ∀ᵐ ω ∂P, ∀ i t, Antitone (fun n => Q n i t ω))
    (hD : ∀ᵐ ω ∂P, UniformGapLowerDensity ρ
      (fun t i => tsaiGapArrayLimit (fun n j v => Q n j v ω) i t))
    (hinit : ∀ᵐ ω ∂P, ∀ i, 0 < tsaiGapArrayLimit (fun n j v => Q n j v ω) i 0) :
    ∀ᵐ ω ∂P, ∀ i T, ∃ ε : ℝ, 0 < ε ∧ ∀ t ≤ T,
      ε ≤ tsaiGapArrayLimit (fun n j v => Q n j v ω) i t := by
  obtain ⟨h,hh,hsmall⟩ := exists_tsai_small_bessel_horizon β (ρ/4) (by positivity)
  let grid : ℕ → Time := fun n => (n:Time)*h
  have hgrid0 : grid 0 = 0 := by simp [grid]
  have hgridmono : Monotone grid := fun n m hnm =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnm) (zero_le : (0:Time) ≤ h)
  have hnext (n : ℕ) : grid (n+1) = grid n+h := by simp [grid,add_mul]
  have hcover (T : Time) : ∃ n, T ≤ grid (n+1) := by
    obtain ⟨n,hn⟩ := exists_nat_ge (T/h)
    refine ⟨n,?_⟩
    change T ≤ ((n+1:ℕ):Time)*h
    apply (div_le_iff₀ hh).mp
    exact hn.trans (by exact_mod_cast Nat.le_succ n)
  have hCap (n : ℕ) := ae_lowerDensityGapSolutions_small_bessel_control hB hβ hQ
    (grid n) (grid (n+1)) h (hgridmono (Nat.le_succ n))
    (by rw [hnext,add_tsub_cancel_left]) hsmall
  have hFinite (n : ℕ) := hB.ae_tsaiFiniteDampedBarrierFamily_after hβ (grid n)
  filter_upwards [ae_all_iff.mpr (fun n => (hQ n).2),
    ae_all_iff.mpr (fun n => (hQ n).ae_tsaiForcedGapEquation), hanti, hD, hinit,
    ae_all_iff.mpr hCap, ae_all_iff.mpr hFinite] with ω hS hEq hAnti hDen hInit hCapω hFin
  let L := tsaiGapArrayLimit (fun n j v => Q n j v ω)
  have hLQ (n : ℕ) (i : ℤ) (t : Time) : L i t ≤ Q n i t ω := by
    apply ciInf_le
    exact ⟨0,by rintro y ⟨k,rfl⟩; exact ((hS k).2.1 i t).le⟩
  have hRowD (n : ℕ) : UniformGapLowerDensity ρ (fun t i => Q n i t ω) :=
    hDen.mono (fun t i => hLQ n i t)
  apply tsai_compact_lower_of_restart_steps hgrid0 hgridmono hcover hInit
  intro k hPos
  obtain ⟨A,_hA,hback,hmean⟩ := hCapω k
  let R := fun n i t => Q n i (grid k+t) ω
  let W := fun i t => (B (i+1) (grid k+t) ω-B i (grid k+t) ω) -
    (B (i+1) (grid k) ω-B i (grid k) ω)
  have hRc (n : ℕ) (i : ℤ) : Continuous (R n i) :=
    ((hS n).1 i).comp (continuous_const.add continuous_id)
  have hRp (n : ℕ) (i : ℤ) (t : Time) : 0 < R n i t := (hS n).2.1 i _
  have hRD (n : ℕ) : UniformGapLowerDensity ρ (fun t i => R n i t) :=
    (hRowD n).shift (grid k)
  have hREq (n : ℕ) (i : ℤ) (t : Time) : R n i t = R n i 0 + W i t-W i 0 +
      β * ∫ r in (0:ℝ)..(t:ℝ), (R n i r.toNNReal)⁻¹ -
        tsaiGapCompression i (R n i r.toNNReal) (fun j => R n j r.toNNReal) := by
    have hc : Continuous (fun t => (Q n i t ω)⁻¹ -
        tsaiGapCompression i (Q n i t ω) (fun j => Q n j t ω)) :=
      (((hS n).1 i).inv₀ (fun t => ((hS n).2.1 i t).ne')).sub
        ((hRowD n).continuous_tsaiGapCompression hρ (fun t i => (hS n).2.1 i t)
          (hS n).1 (fun t => ((hS n).2.1 i t).le) ((hS n).1 i) i)
    exact ((hEq n i).shift hc (grid k)).normalized t
  have hEnd : ∃ M : ℕ, ∀ m : ℤ, M ≤ m.natAbs → m ≠ 0 →
      ρ/2 ≤ gapAverage (fun i => tsaiGapArrayLimit R i h) 1 m := by
    obtain ⟨M,hM⟩ := hDen (grid (k+1)) (ρ/2) (by positivity)
    refine ⟨M,fun m hm hm0 => ?_⟩
    have he := hM m hm hm0 (grid (k+1)) le_rfl
    rw [hnext] at he
    change ρ-ρ/2 ≤ gapAverage (fun i => tsaiGapArrayLimit R i h) 1 m at he
    linarith
  have hBack : ∀ n i t, t ≤ h → R n i h-R n i t ≤ A i := by
    intro n i t ht
    have he := hback n i (grid k+t) ⟨le_add_of_nonneg_right (zero_le : (0:Time) ≤ t),
      by rw [hnext]; exact add_le_add le_rfl ht⟩
    simpa only [hnext] using he
  have hPositive := tsaiGapArrayLimit_compact_lower_of_backward_cap
    (zero_le_one.trans hβ) hρ hρ (show ρ/4 < ρ/2 by linarith)
    hRc hRp hRc hRp hRD hRD (fun _ _ _ => le_rfl)
    (fun i t => hAnti i (grid k+t)) hREq (hFin k) h A hBack hEnd hmean
    (fun i => by
      change 0 < L i (grid k+0)
      simpa only [add_zero] using hPos i)
  intro i
  obtain ⟨ε,hε,hbound⟩ := hPositive i
  refine ⟨ε,hε,fun t ht => ?_⟩
  have hsub : t-grid k ≤ h := by rw [hnext] at ht; exact tsub_le_iff_right.mpr (by simpa only [add_comm] using ht.2)
  have hb := hbound (t-grid k) hsub
  change ε ≤ L i (grid k+(t-grid k)) at hb
  rw [add_tsub_cancel_of_le ht.1] at hb
  exact hb

end
end InfiniteDyson
