module
public import MatrixBMDrift.AppendixAGlobalNonexplosionEstimate
public import MatrixBMDrift.AppendixAGlobalNonexplosionCoercive

/-! # Nonexplosion from physical compact-exit Lyapunov bounds -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
namespace MatrixBMDrift
namespace AppendixMaximalLocalSDE
variable {D : DiffusionFamily} {n : ℕ} {rate x : Row n}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin n → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {ℱ : Filtration Time mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}

/-- Finite lifetime before any fixed horizon is a null event. Every sufficiently
large chart exit would otherwise carry arbitrarily large physical potential,
contradicting the chart-independent stopped first-moment estimate. -/
theorem lifetime_le_null
    (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (hI : D.interval = Ioi 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (hn : 0 < n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hYW : ∀ i, YamadaWatanabe D.a (wideDrift D.a D.b (D.eigenfunction (rate i))))
    (S : AppendixMaximalLocalSDE D rate x B hB ℱ hBa hind)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (T : Time) : P {ω | S.lifetime ω ≤ (T : ℝ≥0∞)} = 0 := by
  let E := {ω | S.lifetime ω ≤ (T : ℝ≥0∞)}
  let M := appendixLyapunov D rate x * Real.exp ((n:ℝ)*T)
  have hV : ∀ y ∈ positiveChamber n, 0 ≤ appendixLyapunov D rate y := by
    intro y hy
    have hb := hD.appendixLyapunov_bounds hAO hI rate y horder hr
      (show y ∈ orderedIn D.interval n from ⟨fun i => hI ▸ hy.1 i,hy.2⟩)
    exact zero_le_one.trans (hb.1.1.trans hb.1.2)
  have hM : 0 ≤ M := mul_nonneg
    (hV x (appendixCompactChart_subset_positiveChamber n S.k₀ S.initial)) (Real.exp_pos _).le
  have hmarkov (C : ℝ) (hC : 0 < C) : C * P.real E ≤ M := by
    obtain ⟨N,hN⟩ := hD.appendixLyapunov_coercive hAO hI hentrance rate horder hr hYW C
    let k := N + ⌈(T:ℝ)⌉₊
    let K := appendixCompactChart n (S.k₀+k)
    let q := appendixCompactExit K (S.system k).Y T
    let U := fun ω => appendixLyapunov D rate ((S.system k).Y (q ω) ω)
    have hkN : N ≤ S.k₀+k := by dsimp [k]; omega
    have hT : T < (k+1 : Time) := by
      have hh := Nat.le_ceil (T:ℝ)
      have hk : (⌈(T:ℝ)⌉₊ : ℝ) ≤ k := by exact_mod_cast (show ⌈(T:ℝ)⌉₊ ≤ k by dsimp [k]; omega)
      exact_mod_cast (show (T:ℝ) < (k:ℝ)+1 by linarith)
    have hstay : ∀ᵐ ω ∂P, (S.system k).Y (q ω) ω ∈ K := by
      filter_upwards [(S.system k).solution.2.1,(S.system k).solution.2.2.2.1] with ω hc hzero
      exact appendixCompactExit_prefix K (isClosed_appendixCompactChart n (S.k₀+k))
        (S.system k).Y T ω hc (by rw [hzero]; exact S.initial_all_charts k) _ le_rfl
    have hnonneg : 0 ≤ᵐ[P] U := hstay.mono (fun _ h =>
      hV _ (appendixCompactChart_subset_positiveChamber n (S.k₀+k) h))
    have hsub : E ≤ᵐ[P] {ω | C ≤ U ω} := by
      filter_upwards [(S.system k).solution.2.1,hstay] with ω hc hs hE
      have hclock : S.clock k ω ≤ T := by
        apply ENNReal.coe_le_coe.mp
        exact (le_iSup (fun j => (S.clock j ω : ℝ≥0∞)) k).trans hE
      have heq : q ω = S.clock k ω := by
        change appendixCompactExit K (S.system k).Y T ω = _
        rw [appendixCompactExit]
        rw [boundedClosedExitTime_eq_min_of_le _ hT.le ω]
        exact min_eq_left hclock
      have hout : (S.system k).Y (q ω) ω ∉ interior K := by
        rw [heq]
        exact appendixCompactExit_notMem_interior K
          (appendixCompactChart_compl_nonempty hn _) (S.system k).Y (k+1) ω hc
          (hclock.trans_lt hT)
      exact hN _ hkN _ (appendixCompactChart_subset_positiveChamber n (S.k₀+k) hs) hout
    have hμ : P.real E ≤ P.real {ω | C ≤ U ω} :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub)
    have hb := stopped_lyapunov_expectation hD hAO hI hentrance horder hr S hcross hjoint k T
    exact (mul_le_mul_of_nonneg_left hμ hC.le).trans
      ((mul_meas_ge_le_integral_of_nonneg hnonneg hb.1 C).trans hb.2)
  apply (measureReal_eq_zero_iff (measure_ne_top P E)).mp
  apply le_antisymm _ ENNReal.toReal_nonneg
  by_contra! hp
  have hh := hmarkov ((M+1)/P.real E) (div_pos (by linarith) hp)
  have he : (M+1)/P.real E * P.real E = M+1 := div_mul_cancel₀ _ hp.ne'
  rw [he] at hh
  linarith

/-- The actual maximal same-basis equation has infinite lifetime almost surely. -/
theorem lifetime_eq_top
    (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (hI : D.interval = Ioi 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (hn : 0 < n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hYW : ∀ i, YamadaWatanabe D.a (wideDrift D.a D.b (D.eigenfunction (rate i))))
    (S : AppendixMaximalLocalSDE D rate x B hB ℱ hBa hind)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P) :
    ∀ᵐ ω ∂P, S.lifetime ω = ⊤ := by
  have hnull (N : ℕ) : ∀ᵐ ω ∂P, ¬ S.lifetime ω ≤ (N : ℝ≥0∞) := by
    apply ae_iff.mpr
    simpa only [not_not, ENNReal.coe_natCast] using
      lifetime_le_null hD hAO hI hentrance hn horder hr hYW S hcross hjoint (N : Time)
  filter_upwards [ae_all_iff.mpr hnull] with ω hω
  by_contra hne
  obtain ⟨N,hN⟩ := exists_nat_gt (S.lifetime ω).toNNReal
  apply hω N
  rw [← ENNReal.coe_toNNReal hne, ← ENNReal.coe_natCast N]
  exact ENNReal.coe_le_coe.mpr hN.le

end AppendixMaximalLocalSDE
end MatrixBMDrift
