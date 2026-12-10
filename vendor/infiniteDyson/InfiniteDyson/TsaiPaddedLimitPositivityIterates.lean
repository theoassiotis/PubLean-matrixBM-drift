module

public import InfiniteDyson.TsaiPaddedLimitPositivitySolutions

/-! Lagged monotone-iteration case of Tsai Proposition 5.6. The free
zeroth row is removed using the checked invariance of the infimum under
finite row shifts. Initial gaps may vary arbitrarily with the label. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology
namespace InfiniteDyson
noncomputable section

theorem ae_tsaiGapArrayLimit_compact_lower_of_iterates
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {B : Particles Ω} (hB : BrownianFamily P F B)
    {β ρ : ℝ} (hβ : 1 ≤ β) (hρ : 0 < ρ)
    {a : ℤ → ℝ} (ha : ∀ i, 0 < a i) {Q : ℕ → Particles Ω}
    (hIter : ∀ᵐ ω ∂P, TsaiGapIterates β a
      (fun i t => B (i+1) t ω-B i t ω) (fun n i t => Q n i t ω))
    (hanti : ∀ᵐ ω ∂P, ∀ i t, Antitone (fun n => Q n i t ω))
    (hD : ∀ᵐ ω ∂P, UniformGapLowerDensity ρ
      (fun t i => tsaiGapArrayLimit (fun n j v => Q n j v ω) i t))
 :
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
  have hData : ∀ᵐ ω ∂P,
      TsaiGapIterates β a (fun i t => B (i+1) t ω-B i t ω) (fun n i t => Q n i t ω) ∧
      ∀ n, UniformGapLowerDensity ρ (fun t i => Q n i t ω) := by
    filter_upwards [hIter,hD] with ω hi hd
    refine ⟨hi,fun n => hd.mono (fun t i => ?_)⟩
    exact ciInf_le ⟨0,by rintro y ⟨k,rfl⟩; exact (hi.positive k i t).le⟩ n
  have hCap (n : ℕ) := ae_tsaiGapIterates_small_bessel_control hB hβ hρ hData
    (grid n) (grid (n+1)) h (hgridmono (Nat.le_succ n))
    (by rw [hnext,add_tsub_cancel_left]) hsmall
  have hFinite (n : ℕ) := hB.ae_tsaiFiniteDampedBarrierFamily_after hβ (grid n)
  filter_upwards [hData, hanti, hD,
    ae_all_iff.mpr (fun i => (hB.1 i).1.toIsPreBrownianReal.eval_zero_ae_eq_zero),
    ae_all_iff.mpr hCap, ae_all_iff.mpr hFinite] with ω hDataω hAnti hDen hZero hCapω hFin
  let hI := hDataω.1
  let L := tsaiGapArrayLimit (fun n j v => Q n j v ω)
  have hLQ (n : ℕ) (i : ℤ) (t : Time) : L i t ≤ Q n i t ω := by
    apply ciInf_le
    exact ⟨0,by rintro y ⟨k,rfl⟩; exact (hI.positive k i t).le⟩
  have hRowD (n : ℕ) : UniformGapLowerDensity ρ (fun t i => Q n i t ω) :=
    hDen.mono (fun t i => hLQ n i t)
  have hInit (i : ℤ) : 0 < L i 0 := by
    have he (n : ℕ) : Q n i 0 ω = a i := by
      cases n with
      | zero =>
        have hz := hI.free i 0
        simpa only [NNReal.coe_zero,intervalIntegral.integral_same,mul_zero,add_zero,
          hZero i,hZero (i+1),sub_self] using hz
      | succ n =>
        have hz := hI.step n i 0
        simpa only [NNReal.coe_zero,intervalIntegral.integral_same,mul_zero,add_zero,
          hZero i,hZero (i+1),sub_self] using hz
    change 0 < ⨅ n, Q n i 0 ω
    simp only [he,ciInf_const]
    exact ha i
  apply tsai_compact_lower_of_restart_steps hgrid0 hgridmono hcover hInit
  intro k hPos
  obtain ⟨A,_hA,hback,hmean⟩ := hCapω k
  let R := fun n i t => Q (n+1) i (grid k+t) ω
  let S := fun n i t => Q n i (grid k+t) ω
  have hRL (i : ℤ) (t : Time) : tsaiGapArrayLimit R i t = L i (grid k+t) :=
    tsaiGapArrayLimit_nat_add hI.positive hAnti 1 i (grid k+t)
  let W := fun i t => (B (i+1) (grid k+t) ω-B i (grid k+t) ω) -
    (B (i+1) (grid k) ω-B i (grid k) ω)
  have hRc (n : ℕ) (i : ℤ) : Continuous (R n i) :=
    (hI.continuous (n+1) i).comp (continuous_const.add continuous_id)
  have hRp (n : ℕ) (i : ℤ) (t : Time) : 0 < R n i t := hI.positive (n+1) i _
  have hRD (n : ℕ) : UniformGapLowerDensity ρ (fun t i => R n i t) :=
    (hRowD (n+1)).shift (grid k)
  have hSc (n : ℕ) (i : ℤ) : Continuous (S n i) :=
    (hI.continuous n i).comp (continuous_const.add continuous_id)
  have hSp (n : ℕ) (i : ℤ) (t : Time) : 0 < S n i t := hI.positive n i _
  have hSD (n : ℕ) : UniformGapLowerDensity ρ (fun t i => S n i t) :=
    (hRowD n).shift (grid k)
  have hREq (n : ℕ) (i : ℤ) (t : Time) : R n i t = R n i 0 + W i t-W i 0 +
      β * ∫ r in (0:ℝ)..(t:ℝ), (R n i r.toNNReal)⁻¹ -
        tsaiGapCompression i (R n i r.toNNReal) (fun j => S n j r.toNNReal) := by
    have hc : Continuous (fun t => (Q (n+1) i t ω)⁻¹ -
        tsaiGapCompression i (Q (n+1) i t ω) (fun j => Q n j t ω)) :=
      ((hI.continuous (n+1) i).inv₀ (fun t => (hI.positive (n+1) i t).ne')).sub
        ((hRowD n).continuous_tsaiGapCompression hρ (fun t i => hI.positive n i t)
          (hI.continuous n) (fun t => (hI.positive (n+1) i t).le) (hI.continuous (n+1) i) i)
    exact ((hI.step n i).shift hc (grid k)).normalized t
  have hEnd : ∃ M : ℕ, ∀ m : ℤ, M ≤ m.natAbs → m ≠ 0 →
      ρ/2 ≤ gapAverage (fun i => tsaiGapArrayLimit R i h) 1 m := by
    obtain ⟨M,hM⟩ := hDen (grid (k+1)) (ρ/2) (by positivity)
    refine ⟨M,fun m hm hm0 => ?_⟩
    have he := hM m hm hm0 (grid (k+1)) le_rfl
    rw [hnext] at he
    have heq : gapAverage (fun i => L i (grid k+h)) 1 m =
        gapAverage (fun i => tsaiGapArrayLimit R i h) 1 m := by
      congr 1
      funext i
      exact (hRL i h).symm
    change ρ-ρ/2 ≤ gapAverage (fun i => L i (grid k+h)) 1 m at he
    rw [heq] at he
    linarith
  have hBack : ∀ n i t, t ≤ h → R n i h-R n i t ≤ A i := by
    intro n i t ht
    have he := hback (n+1) i (grid k+t) ⟨le_add_of_nonneg_right (zero_le : (0:Time) ≤ t),
      by rw [hnext]; exact add_le_add le_rfl ht⟩
    simpa only [hnext] using he
  have hPositive := tsaiGapArrayLimit_compact_lower_of_backward_cap
    (zero_le_one.trans hβ) hρ hρ (show ρ/4 < ρ/2 by linarith)
    hRc hRp hSc hSp hRD hSD
    (fun n i t => hAnti i (grid k+t) (Nat.le_succ n))
    (fun i t => (hAnti i (grid k+t)).comp_monotone (fun _ _ h => Nat.add_le_add_right h 1)) hREq (hFin k) h A hBack hEnd hmean
    (fun i => by
      rw [hRL,add_zero]
      exact hPos i)
  intro i
  obtain ⟨ε,hε,hbound⟩ := hPositive i
  refine ⟨ε,hε,fun t ht => ?_⟩
  have hsub : t-grid k ≤ h := by rw [hnext] at ht; exact tsub_le_iff_right.mpr (by simpa only [add_comm] using ht.2)
  have hb := hbound (t-grid k) hsub
  rw [hRL] at hb
  rw [add_tsub_cancel_of_le ht.1] at hb
  exact hb


end
end InfiniteDyson
