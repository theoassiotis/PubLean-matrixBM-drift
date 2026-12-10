module

public import MatrixBMDrift.Section5BesqArrayRestart
public import MatrixBMDrift.BesqTheorem17

/-! The restart reference's actual current-state Gibbs premise follows from
the original supplied Gibbs initialization and its proved evolved law. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- No restarted-law assumption: original Gibbs initialization is sufficient
for a raw-causal strong reference driven by the literal future Brownian
increments, equal at all elapsed times to the original shifted positions. -/
theorem IsReflectedHalfArray.besq_deterministicRestart_of_initialGibbs
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X W L U : Time → Ω → HalfArray n}
    (hRef : IsReflectedHalfArray P X W L U (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ=0)
    (hInitial : P.map (X 0)=gibbsLaw hn (fun z => 2*z) (fun _ => δ)
      (besselPhi (δ/2-1)) (fun i => μ.val i/2) M) (s : Time) :
    ∃ Y LP UP : Time → Ω → HalfArray n,
      Y 0=X s ∧
      IsReflectedHalfArray P Y (besqArrayRestartDriver W s) LP UP (fun z => 2*z)
        (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)) ∧
      (∀ᵐ ω ∂P, ∀ t, Y t ω=X (s+t) ω) := by
  obtain ⟨Q,hTop0,hTop,hQ,hEvolution⟩ := wideBesq_supplied_top_evolved_gibbs
    hn δ μ hδ hμ M P X W L U inferInstance hM hInitial hRef
  have hXs := (hRef.deterministicRestart_driver_inputs s).1
  have hm : Measurable (fun ω => topRow hn (X s ω)) := (measurable_topRow hn).comp hXs
  let N := P.map (fun ω => topRow hn (X s ω))
  letI : IsProbabilityMeasure N := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hN : N (positiveChamber n)ᶜ=0 := by
    apply ae_iff.mp
    apply (ae_map_iff hm.aemeasurable (measurableSet_positiveChamber n)).mpr
    exact hRef.2.2.2.2.2.2.2.1.mono fun ω h => topRow_mem_positiveChamber hn (h.1 s).1
  have hNT : N=M.bind (Q.kernel s) := by
    have hh := hTop.map_eq_bind_initial s
    rw [hTop0] at hh
    exact hh
  have hStart : P.map (X s)=gibbsLaw hn (fun z => 2*z) (fun _ => δ)
      (besselPhi (δ/2-1)) (fun i => μ.val i/2) N := by
    rw [hNT]
    exact hEvolution s
  exact hRef.besq_deterministicRestart_reference hn δ hδ μ hμ s N hN hStart

end MatrixBMDrift
