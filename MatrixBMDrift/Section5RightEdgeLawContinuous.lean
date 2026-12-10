module

public import MatrixBMDrift.Section5RightEdgeLawBesq

/-! Borel continuous-record versions of the standalone edge law theorem. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
namespace MatrixBMDrift

/-- Every actual edge chain has a measurable continuous record of all
positions and both original pushes, with one all-time readout event. -/
theorem section5RightEdge_actualChain_exists_continuousRecord
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration Time mΩ} {m : ℕ} {B : Fin (m+1) → Time → Ω → ℝ}
    {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s≤t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {I : Set ℝ} {a : ℝ → ℝ} {b : Fin (m+1) → ℝ → ℝ} {side : Bool}
    {ξ : Ω → Row (m+1)} (S : ActualEdgeChain hB hBa hind I a b side ξ) :
    ∃ F : Ω → C(Time, Row (m+1) × Row (m+1) × Row (m+1)), Measurable F ∧
      ∀ᵐ ω ∂P, ∀ t, F ω t=(S.path t ω,S.lowerPush t ω,S.upperPush t ω) := by
  apply exists_measurable_lowerContinuousPath P
    (fun t ω => (S.path t ω,S.lowerPush t ω,S.upperPush t ω))
  · intro t
    exact ((S.adapted t).mono (ℱ.le t)).measurable.prodMk
      (((S.lowerPush_adapted t).mono (ℱ.le t)).measurable.prodMk
        ((S.upperPush_adapted t).mono (ℱ.le t)).measurable)
  · filter_upwards [S.continuous,S.push_regular] with ω hc hr
    exact hc.prodMk ((continuous_pi fun i => (hr i).1.1).prodMk
      (continuous_pi fun i => (hr i).2.1))

/-- An entire-time evaluation law determines the Borel law of any actual
continuous readouts, including all continuous-path events. -/
theorem section5RightEdge_continuousRecordLaw_eq_of_identDistrib
    {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [TopologicalSpace E] [SecondCountableTopology E] [RegularSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : Time → Ω → E} {Y : Time → Ξ → E}
    (hLaw : IdentDistrib (fun ω t => X t ω) (fun ω t => Y t ω) P Q)
    {F : Ω → C(Time,E)} {G : Ξ → C(Time,E)} (hF : Measurable F) (hG : Measurable G)
    (hRead : ∀ᵐ ω ∂P, ∀ t, F ω t=X t ω)
    (hRead' : ∀ᵐ ω ∂Q, ∀ t, G ω t=Y t ω) : P.map F=Q.map G := by
  let : IsProbabilityMeasure (P.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  apply ContinuousPathHorizon.measure_eq_of_finite_evaluations_eq
  intro I
  have hEval : Measurable (fun (z : C(Time,E)) (t : I) => z t.val) :=
    Measurable.of_eval fun t => ContinuousMap.measurable_eval t.val
  have hFinite := (hLaw.comp (Measurable.of_eval fun t : I => measurable_pi_apply t.val)).map_eq
  rw [Measure.map_map hEval hF,Measure.map_map hEval hG]
  change (P.map fun ω (t : I) => F ω t.val) = Q.map fun ω (t : I) => G ω t.val
  rw [Measure.map_congr (hRead.mono fun _ h => funext fun t => h t.val),
    Measure.map_congr (hRead'.mono fun _ h => funext fun t => h t.val)]
  exact hFinite

variable {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
  [StandardBorelSpace Ξ] [Nonempty Ξ]
  {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {ℱ : Filtration Time mΩ} {𝒢 : Filtration Time mΞ} {m : ℕ}
  {B : Fin (m+1) → Time → Ω → ℝ} {C : Fin (m+1) → Time → Ξ → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s≤t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {hC : ∀ i, IsBrownianReal (C i) Q} {hCa : ∀ i, StronglyAdapted 𝒢 (C i)}
  {hind' : ∀ i s t, s≤t → Indep
    (MeasurableSpace.comap (fun ω => C i t ω-C i s ω) inferInstance) (𝒢 s) Q}
  {ξ : Ω → Row (m+1)} {ζ : Ξ → Row (m+1)}


/-- The full Borel continuous law of the actual standalone BESQ edge,
including its original wall pushes, is determined by the initial law. -/
theorem section5RightEdge_besq_actualChain_continuousRecordLaw_eq
    {n : ℕ} {ν : ℝ} (hν : 0≤ν) (rate : Row n) (hr : ∀ i, 0≤rate i)
    (e : Fin (m+1) → Level n)
    (S : ActualEdgeChain hB hBa hind (Ioi 0) (fun z => 2*z)
      (fun i => levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) rate (e i)) false ξ)
    (T : ActualEdgeChain hC hCa hind' (Ioi 0) (fun z => 2*z)
      (fun i => levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) rate (e i)) false ζ)
    (hBi : iIndepFun (fun i ω t => B i t ω) P)
    (hCi : iIndepFun (fun i ω t => C i t ω) Q)
    (hξ : Measurable ξ) (hζ : Measurable ζ) (hInit : P.map ξ=Q.map ζ)
    (hξB : IndepFun ξ (fun ω i t => B i t ω) P)
    (hζC : IndepFun ζ (fun ω i t => C i t ω) Q)
    {F : Ω → C(Time,Row (m+1) × Row (m+1) × Row (m+1))}
    {G : Ξ → C(Time,Row (m+1) × Row (m+1) × Row (m+1))}
    (hF : Measurable F) (hG : Measurable G)
    (hRead : ∀ᵐ ω ∂P, ∀ t, F ω t=(S.path t ω,S.lowerPush t ω,S.upperPush t ω))
    (hRead' : ∀ᵐ ω ∂Q, ∀ t, G ω t=(T.path t ω,T.lowerPush t ω,T.upperPush t ω)) :
    P.map F=Q.map G :=
  section5RightEdge_continuousRecordLaw_eq_of_identDistrib
    (section5RightEdge_besq_actualChain_eq_in_law hν rate hr e S T hBi hCi hξ hζ hInit hξB hζC)
    hF hG hRead hRead'

/-- Unconditional measurable continuous records of the two actual edges
have the same Borel law; the readouts are constructed from the chains. -/
theorem section5RightEdge_besq_actualChain_exists_common_continuousLaw
    {n : ℕ} {ν : ℝ} (hν : 0≤ν) (rate : Row n) (hr : ∀ i, 0≤rate i)
    (e : Fin (m+1) → Level n)
    (S : ActualEdgeChain hB hBa hind (Ioi 0) (fun z => 2*z)
      (fun i => levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) rate (e i)) false ξ)
    (T : ActualEdgeChain hC hCa hind' (Ioi 0) (fun z => 2*z)
      (fun i => levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) rate (e i)) false ζ)
    (hBi : iIndepFun (fun i ω t => B i t ω) P)
    (hCi : iIndepFun (fun i ω t => C i t ω) Q)
    (hξ : Measurable ξ) (hζ : Measurable ζ) (hInit : P.map ξ=Q.map ζ)
    (hξB : IndepFun ξ (fun ω i t => B i t ω) P)
    (hζC : IndepFun ζ (fun ω i t => C i t ω) Q) :
    ∃ (F : Ω → C(Time,Row (m+1) × Row (m+1) × Row (m+1)))
      (G : Ξ → C(Time,Row (m+1) × Row (m+1) × Row (m+1))),
      Measurable F ∧ Measurable G ∧
      (∀ᵐ ω ∂P, ∀ t, F ω t=(S.path t ω,S.lowerPush t ω,S.upperPush t ω)) ∧
      (∀ᵐ ω ∂Q, ∀ t, G ω t=(T.path t ω,T.lowerPush t ω,T.upperPush t ω)) ∧
      P.map F=Q.map G := by
  obtain ⟨F,hF,hRead⟩ := section5RightEdge_actualChain_exists_continuousRecord S
  obtain ⟨G,hG,hRead'⟩ := section5RightEdge_actualChain_exists_continuousRecord T
  exact ⟨F,G,hF,hG,hRead,hRead',
    section5RightEdge_besq_actualChain_continuousRecordLaw_eq hν rate hr e S T
      hBi hCi hξ hζ hInit hξB hζC hF hG hRead hRead'⟩

end MatrixBMDrift
