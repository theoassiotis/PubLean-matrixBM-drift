module

public import MatrixBMDrift.Section5RightEdgeArrayAdapter
public import MatrixBMDrift.Section5RightEdgeLawContinuous

/-! The literal physical BESQ array supplies a standalone original-driver
right-edge chain, with no extra edge-equation certificate. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
namespace MatrixBMDrift

/-- BESQ array-to-ActualEdgeChain extraction. The statement is stronger
than Gibbs initialization: every supplied positive physical BESQ array is
accepted, including any of the checked strict-rate Gibbs initial laws. -/
theorem section5RightEdge_besq_supplied_exists_actualChain
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} (hn : 0<n) {P : Measure Ω}
    {X W LP UP : Time → Ω → HalfArray n} {ν : ℝ} (hν : 0≤ν)
    (rate : Row n) (hr : ∀ i, 0≤rate i)
    (hRef : IsReflectedHalfArray P X W LP UP (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) rate)) :
    letI : IsProbabilityMeasure P := hRef.1
    let B := fun i t ω => section5RightEdgeArrayReadout hn (W t ω) i
    ∃ (ℱ : Filtration Time mΩ) (hB : ∀ i, IsBrownianReal (B i) P)
      (hBa : ∀ i, StronglyAdapted ℱ (B i))
      (hind : ∀ i s t, s≤t → Indep
        (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
      (S : ActualEdgeChain hB hBa hind (Ioi 0) (fun z => 2*z)
        (fun i => levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) rate
          (section5RightEdgeArrayIndex hn i)) false
        (fun ω => section5RightEdgeArrayReadout hn (X 0 ω))),
      S.path=(fun t ω => section5RightEdgeArrayReadout hn (X t ω)) ∧
      S.lowerPush=(fun t ω => section5RightEdgeArrayReadout hn (LP t ω)) ∧
      S.upperPush=(fun t ω => section5RightEdgeArrayReadout hn (UP t ω)) :=
  section5RightEdge_supplied_exists_actualChain hn hRef
    (fun k => section5RightEdge_besq_levelDrift_regularOn hν rate hr k)

/-- The actual projected array and an arbitrary standalone BESQ edge with
the same initial law have the same complete position-and-push law. Thus the
standalone uniqueness theorem applies to the literal original array readout. -/
theorem section5RightEdge_besq_supplied_vs_actualChain_eq_in_law
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    [StandardBorelSpace Ξ] [Nonempty Ξ] {n : ℕ} (hn : 0<n)
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {X W LP UP : Time → Ω → HalfArray n} {ν : ℝ} (hν : 0≤ν)
    (rate : Row n) (hr : ∀ i, 0≤rate i)
    (hRef : IsReflectedHalfArray P X W LP UP (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) rate))
    {𝒢 : Filtration Time mΞ} {C : Fin ((2*n-2)+1) → Time → Ξ → ℝ}
    {hC : ∀ i, IsBrownianReal (C i) Q} {hCa : ∀ i, StronglyAdapted 𝒢 (C i)}
    {hind' : ∀ i s t, s≤t → Indep
      (MeasurableSpace.comap (fun ω => C i t ω-C i s ω) inferInstance) (𝒢 s) Q}
    {ζ : Ξ → Row ((2*n-2)+1)}
    (T : ActualEdgeChain hC hCa hind' (Ioi 0) (fun z => 2*z)
      (fun i => levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) rate
        (section5RightEdgeArrayIndex hn i)) false ζ)
    (hCi : iIndepFun (fun i ω t => C i t ω) Q) (hζ : Measurable ζ)
    (hζC : IndepFun ζ (fun ω i t => C i t ω) Q)
    (hInit : P.map (fun ω => section5RightEdgeArrayReadout hn (X 0 ω))=Q.map ζ) :
    IdentDistrib
      (fun ω t => (section5RightEdgeArrayReadout hn (X t ω),
        section5RightEdgeArrayReadout hn (LP t ω),section5RightEdgeArrayReadout hn (UP t ω)))
      (fun ω t => (T.path t ω,T.lowerPush t ω,T.upperPush t ω)) P Q := by
  let : IsProbabilityMeasure P := hRef.1
  obtain ⟨ℱ,hB,hBa,hind,S,hSP,hSL,hSU⟩ :=
    section5RightEdge_besq_supplied_exists_actualChain hn hν rate hr hRef
  have he : Function.Injective (section5RightEdgeArrayIndex hn) := by
    intro i j hij
    exact Fin.ext (congrArg (fun k : Level n => k.val) hij)
  have hBi : iIndepFun (fun i ω t => section5RightEdgeArrayReadout hn (W t ω) i) P :=
    iIndepFun.precomp he (section5RightEdge_drivers hRef).2.1
  let reindex (x : Row (2*n-1)) : Row ((2*n-2)+1) := fun i => x (section5RightEdgeArrayIndex hn i)
  have hmR : Measurable reindex := Measurable.of_eval fun i => measurable_pi_apply _
  let drivers (w : Time → Row (2*n-1)) (i : Fin ((2*n-2)+1)) (t : Time) :=
    w t (section5RightEdgeArrayIndex hn i)
  have hmD : Measurable drivers := Measurable.of_eval fun i => Measurable.of_eval fun t =>
    (measurable_pi_apply _).comp (measurable_pi_apply t)
  have hFresh : IndepFun (fun ω => section5RightEdgeArrayReadout hn (X 0 ω))
      (fun ω i t => section5RightEdgeArrayReadout hn (W t ω) i) P :=
    (section5RightEdge_drivers hRef).2.2.comp hmR hmD
  have hξ : Measurable (fun ω => section5RightEdgeArrayReadout hn (X 0 ω)) :=
    (continuous_section5RightEdgeArrayReadout hn).measurable.comp hRef.2.2.1
  have hLaw := section5RightEdge_besq_actualChain_eq_in_law hν rate hr
    (section5RightEdgeArrayIndex hn) S T hBi hCi hξ hζ hInit hFresh hζC
  simpa only [hSP,hSL,hSU] using hLaw

end MatrixBMDrift
