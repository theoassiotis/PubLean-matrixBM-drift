module

public import MatrixBMDrift.Section5BesqArrayRestartComparison
public import MatrixBMDrift.BesqStrongGibbsSolution
public import MatrixBMDrift.Section4BesqSuppliedLaws

/-! A fresh raw-causal strong reference for the literal deterministic restart.
Its all-time positions agree with the original shifted array on the same Ω.
The literal shifted equations themselves remain on the original shifted past. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open MatrixBougerol.CanonicalItoTimeShift
namespace MatrixBMDrift

/-- The actual BESQ alternating drift is continuous on the positive interval
at every literal finite level. -/
theorem section5Restart_wideBesq_levelDrift_continuous
    {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν) (parameter : ℕ → ℝ)
    (hr : ∀ i : Fin n, 0 ≤ parameter i.val) (k : Level n) :
    ContinuousOn (levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν)
      (gibbsRatePrefix parameter n) k) (Ioi 0) := by
  unfold levelDrift
  split_ifs with hk hp
  · exact (wideBesq_regularOn hν (hr ⟨_,hk⟩)).drift
  · exact (wideBesqDual_regularOn hν (hr ⟨_,hk⟩)).drift
  · exact continuousOn_const

/-- Restart with the actual current state and literal recentered drivers.
A native raw-causal strong solution exists on the original Ω and its paths
agree almost surely at every elapsed time with the original shifted array.
The only law premise is the actual Gibbs law of X(s), not a law of any
future or already restarted upper process. -/
theorem IsReflectedHalfArray.besq_deterministicRestart_reference
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X W L U : Time → Ω → HalfArray n}
    (hRef : IsReflectedHalfArray P X W L U (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)))
    (s : Time) (M : Measure (Row n)) [IsProbabilityMeasure M]
    (hM : M (positiveChamber n)ᶜ=0)
    (hStartLaw : P.map (X s)=gibbsLaw hn (fun z => 2*z) (fun _ => δ)
      (besselPhi (δ/2-1)) (fun i => μ.val i/2) M) :
    ∃ Y LP UP : Time → Ω → HalfArray n,
      Y 0=X s ∧
      IsReflectedHalfArray P Y (besqArrayRestartDriver W s) LP UP (fun z => 2*z)
        (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)) ∧
      (∀ᵐ ω ∂P, ∀ t, Y t ω=X (s+t) ω) := by
  obtain ⟨hXs,hWs,hBs,hIs,hFresh⟩ := hRef.deterministicRestart_driver_inputs s
  obtain ⟨Y,LP,UP,hY0,hYRef,_⟩ :=
    (besqStrongGibbsSolution (Ω := Ω) n hn δ μ hδ hμ M inferInstance hM).2.2
      P (X s) (besqArrayRestartDriver W s) inferInstance hXs hWs hBs hIs hFresh hStartLaw
  refine ⟨Y,LP,UP,hY0,hYRef,?_⟩
  let ν := δ/2-1
  let rate : Row n := fun i => μ.val i/2
  let parameter := gibbsParameterExtension rate
  have hν : 0 ≤ ν := by dsimp [ν]; linarith
  have hdim : 2*(ν+1)=δ := by dsimp [ν]; ring
  have hparam : gibbsRatePrefix parameter n=rate := gibbsRatePrefix_parameterExtension rate
  have hr (i : Fin n) : 0 ≤ parameter i.val := by
    change 0 ≤ gibbsRatePrefix parameter n i
    rw [hparam]
    exact div_nonneg (μ.property.1 i) (by norm_num)
  have hb : ∀ k, ContinuousOn
      (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) rate k) (Ioi 0) := by
    intro k
    have hh := section5Restart_wideBesq_levelDrift_continuous hν parameter hr k
    simpa only [hdim,hparam] using hh
  have hShift := hRef.filteredArrayEquation.deterministicRestart
    ((continuous_const.mul (continuous_const.mul continuous_id)).sqrt) hb s
  have hShift' : Section5FilteredArrayEquation P
      (shiftedFiltration (halfArrayDriverFiltration W (X 0) hRef.2.1 hRef.2.2.1) s)
      (besqArrayRestartPath X s) (besqArrayRestartDriver W s)
      (besqArrayRestartPush L s) (besqArrayRestartPush U s) (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) (gibbsRatePrefix parameter n)) := by
    rw [hdim,hparam]
    exact hShift
  have hY' : Section5FilteredArrayEquation P
      (halfArrayDriverFiltration (besqArrayRestartDriver W s) (Y 0) hYRef.2.1 hYRef.2.2.1)
      Y (besqArrayRestartDriver W s) LP UP (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) (gibbsRatePrefix parameter n)) := by
    rw [hdim,hparam]
    exact hYRef.filteredArrayEquation
  exact section5Restart_wideBesq_filtered_pathwise_unique hn hν parameter hr hY' hShift'
    (by rw [hY0]; simp only [add_zero]; exact EventuallyEq.rfl)

end MatrixBMDrift
