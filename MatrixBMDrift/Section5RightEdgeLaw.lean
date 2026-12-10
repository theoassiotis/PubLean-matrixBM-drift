module

public import MatrixBMDrift.Section5RightEdgeLawComparison

/-! Standalone cross-space uniqueness in law for the actual right-edge
SDER, including both original regulators. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
namespace MatrixBMDrift

/-- Independent original Brownian inputs with equal initial laws admit a
coupling on which the initial vector and every driver agree at all times. -/
theorem section5RightEdge_exists_input_coupling
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {m : ℕ} {ξ : Ω → Row (m+1)} {ζ : Ξ → Row (m+1)}
    {B : Fin (m+1) → Time → Ω → ℝ} {C : Fin (m+1) → Time → Ξ → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (hC : ∀ i, IsBrownianReal (C i) Q)
    (hmB : ∀ i t, Measurable (B i t)) (hmC : ∀ i t, Measurable (C i t))
    (hBi : iIndepFun (fun i ω t => B i t ω) P)
    (hCi : iIndepFun (fun i ω t => C i t ω) Q)
    (hξ : Measurable ξ) (hζ : Measurable ζ) (hInit : P.map ξ=Q.map ζ)
    (hξB : IndepFun ξ (fun ω i t => B i t ω) P)
    (hζC : IndepFun ζ (fun ω i t => C i t ω) Q) :
    ∃ (A : Set (Ω × Ξ)) (M : Measure A),
      MeasurePreserving (fun z : A => z.val.1) M P ∧
      MeasurePreserving (fun z : A => z.val.2) M Q ∧
      ∀ z : A, ξ z.val.1=ζ z.val.2 ∧ ∀ i t, B i t z.val.1=C i t z.val.2 := by
  have hJoint := section5RightEdge_input_identDistrib
    (fun i => (hB i).toIsPreBrownianReal) (fun i => (hC i).toIsPreBrownianReal)
    hmB hmC hBi hCi ⟨hξ.aemeasurable,hζ.aemeasurable,hInit⟩ hξB hζC
  let d := denseSeq Time
  let F (ω : Ω) : Row (m+1) × (ℕ → Row (m+1)) := (ξ ω,fun k i => B i (d k) ω)
  let G (ω : Ξ) : Row (m+1) × (ℕ → Row (m+1)) := (ζ ω,fun k i => C i (d k) ω)
  let eval (z : Row (m+1) × (Time → Row (m+1))) : Row (m+1) × (ℕ → Row (m+1)) :=
    (z.1,fun k => z.2 (d k))
  have hm : Measurable eval := measurable_fst.prodMk
    (Measurable.of_eval fun k => (measurable_pi_apply (d k)).comp measurable_snd)
  have hCode : P.map F=Q.map G := (hJoint.comp hm).map_eq
  obtain ⟨D,hP,hQ,hSame⟩ := exists_measure_coupling_of_common_readout P Q F G
    (hξ.prodMk (Measurable.of_eval fun k => Measurable.of_eval fun i => hmB i (d k)))
    (hζ.prodMk (Measurable.of_eval fun k => Measurable.of_eval fun i => hmC i (d k))) hCode
  have hBC : ∀ᵐ ω ∂P, Continuous (fun t i => B i t ω) := by
    filter_upwards [ae_all_iff.mpr fun i => (hB i).cont] with ω h
    exact continuous_pi h
  have hCC : ∀ᵐ ω ∂Q, Continuous (fun t i => C i t ω) := by
    filter_upwards [ae_all_iff.mpr fun i => (hC i).cont] with ω h
    exact continuous_pi h
  apply exists_common_coupling_subtype D hP hQ
    (condition := fun z => ξ z.1=ζ z.2 ∧ ∀ i t, B i t z.1=C i t z.2)
  filter_upwards [hSame,hP.quasiMeasurePreserving.ae hBC,hQ.quasiMeasurePreserving.ae hCC]
    with z hz hb hc
  refine ⟨congrArg Prod.fst hz,?_⟩
  have he := (denseRange_denseSeq Time).equalizer hb hc (congrArg Prod.snd hz)
  exact fun i t => congrFun (congrFun he t) i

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
  {a : ℝ → ℝ} {b : Fin (m+1) → ℝ → ℝ} {ξ : Ω → Row (m+1)} {ζ : Ξ → Row (m+1)}

/-- The original standalone right-edge law is fixed by its initial law.
The conclusion includes the entire position path and both actual pushes. -/
theorem section5RightEdge_actualChain_eq_in_law
    (S : ActualEdgeChain hB hBa hind (Ioi 0) a b false ξ)
    (T : ActualEdgeChain hC hCa hind' (Ioi 0) a b false ζ)
    (regular : ∀ i, ScalarDiffusionRegularOn a (b i) (Ioi 0))
    (L : Fin (m+1) → ℝ≥0) (K : ℝ≥0)
    (hb : ∀ i, LipschitzOnWith (L i) (b i) (Ioi 0))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ x∈Ioi (0:ℝ), ∀ y∈Ioi (0:ℝ), x≠y →
      (Real.sqrt (2*a x)-Real.sqrt (2*a y))^2≤(K:ℝ)*ρ |x-y|)
    (hBi : iIndepFun (fun i ω t => B i t ω) P)
    (hCi : iIndepFun (fun i ω t => C i t ω) Q)
    (hξ : Measurable ξ) (hζ : Measurable ζ) (hInit : P.map ξ=Q.map ζ)
    (hξB : IndepFun ξ (fun ω i t => B i t ω) P)
    (hζC : IndepFun ζ (fun ω i t => C i t ω) Q) :
    IdentDistrib (fun ω t => (S.path t ω,S.lowerPush t ω,S.upperPush t ω))
      (fun ω t => (T.path t ω,T.lowerPush t ω,T.upperPush t ω)) P Q := by
  obtain ⟨A,M,hP,hQ,hInput⟩ := section5RightEdge_exists_input_coupling hB hC
    (fun i t => ((hBa i t).mono (ℱ.le t)).measurable)
    (fun i t => ((hCa i t).mono (𝒢.le t)).measurable)
    hBi hCi hξ hζ hInit hξB hζC
  have hProb : IsProbabilityMeasure (M.map (fun z : A => z.val.1)) := by
    rw [hP.map_eq]
    infer_instance
  let : IsProbabilityMeasure M := (Measure.isProbabilityMeasure_map_iff hP.aemeasurable).mp hProb
  have hPos := section5RightEdge_actualChain_positions_on_coupling S T regular L K hb hρ hnoise
    hP hQ (ae_of_all _ hInput)
  have hPush := section5RightEdge_actualChain_regulators_on_coupling S T hP hQ
    (ae_of_all _ fun z => (hInput z).2) hPos
  have hmS : Measurable (fun ω t => (S.path t ω,S.lowerPush t ω,S.upperPush t ω)) :=
    Measurable.of_eval fun t => ((S.adapted t).mono (ℱ.le t)).measurable.prodMk
      (((S.lowerPush_adapted t).mono (ℱ.le t)).measurable.prodMk
        ((S.upperPush_adapted t).mono (ℱ.le t)).measurable)
  have hmT : Measurable (fun ω t => (T.path t ω,T.lowerPush t ω,T.upperPush t ω)) :=
    Measurable.of_eval fun t => ((T.adapted t).mono (𝒢.le t)).measurable.prodMk
      (((T.lowerPush_adapted t).mono (𝒢.le t)).measurable.prodMk
        ((T.upperPush_adapted t).mono (𝒢.le t)).measurable)
  refine ⟨hmS.aemeasurable,hmT.aemeasurable,?_⟩
  have he : (fun z : A => fun t => (S.path t z.val.1,S.lowerPush t z.val.1,S.upperPush t z.val.1))=ᵐ[M]
      (fun z : A => fun t => (T.path t z.val.2,T.lowerPush t z.val.2,T.upperPush t z.val.2)) := by
    filter_upwards [hPos,hPush] with z hz hp
    exact funext fun t => Prod.ext (hz t) (Prod.ext (hp t).1 (hp t).2)
  have hm : M.map (fun z : A => fun t => (S.path t z.val.1,S.lowerPush t z.val.1,S.upperPush t z.val.1))=
      M.map (fun z : A => fun t => (T.path t z.val.2,T.lowerPush t z.val.2,T.upperPush t z.val.2)) := Measure.map_congr he
  change M.map ((fun ω t => (S.path t ω,S.lowerPush t ω,S.upperPush t ω)) ∘ (fun z : A => z.val.1))=
    M.map ((fun ω t => (T.path t ω,T.lowerPush t ω,T.upperPush t ω)) ∘ (fun z : A => z.val.2)) at hm
  rw [← Measure.map_map hmS hP.measurable,← Measure.map_map hmT hQ.measurable,hP.map_eq,hQ.map_eq] at hm
  exact hm

end MatrixBMDrift
