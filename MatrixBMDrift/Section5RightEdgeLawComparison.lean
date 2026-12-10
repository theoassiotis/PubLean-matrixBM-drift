module

public import MatrixBMDrift.Section5RightEdgeLawCanonical

/-! Comparing actual standalone edge chains after coupling their inputs.
Each original filtration is used only to establish its own canonical law. -/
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

/-- With equal initial states and original drivers on a coupling, the two
actual edge paths agree. The two source filtrations need not be related. -/
theorem section5RightEdge_actualChain_positions_on_coupling
    {Ω Ξ Z : Type*} [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ] [MeasurableSpace Z]
    {P : Measure Ω} {Q : Measure Ξ} {M : Measure Z}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure M]
    {ℱ : Filtration Time mΩ} {𝒢 : Filtration Time mΞ} {m : ℕ}
    {B : Fin (m+1) → Time → Ω → ℝ} {C : Fin (m+1) → Time → Ξ → ℝ}
    {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s≤t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {hC : ∀ i, IsBrownianReal (C i) Q} {hCa : ∀ i, StronglyAdapted 𝒢 (C i)}
    {hind' : ∀ i s t, s≤t → Indep
      (MeasurableSpace.comap (fun ω => C i t ω-C i s ω) inferInstance) (𝒢 s) Q}
    {a : ℝ → ℝ} {b : Fin (m+1) → ℝ → ℝ} {ξ : Ω → Row (m+1)} {ζ : Ξ → Row (m+1)}
    (S : ActualEdgeChain hB hBa hind (Ioi 0) a b false ξ)
    (T : ActualEdgeChain hC hCa hind' (Ioi 0) a b false ζ)
    (regular : ∀ i, ScalarDiffusionRegularOn a (b i) (Ioi 0))
    (L : Fin (m+1) → ℝ≥0) (K : ℝ≥0)
    (hb : ∀ i, LipschitzOnWith (L i) (b i) (Ioi 0))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ x∈Ioi (0:ℝ), ∀ y∈Ioi (0:ℝ), x≠y →
      (Real.sqrt (2*a x)-Real.sqrt (2*a y))^2≤(K:ℝ)*ρ |x-y|)
    {p : Z → Ω} {q : Z → Ξ} (hp : MeasurePreserving p M P) (hq : MeasurePreserving q M Q)
    (hInput : ∀ᵐ z ∂M, ξ (p z)=ζ (q z) ∧ ∀ i t, B i t (p z)=C i t (q z)) :
    ∀ᵐ z ∂M, ∀ t, S.path t (p z)=T.path t (q z) := by
  classical
  choose V hV hVE hSDER hGeo using fun i =>
    section5RightEdge_actualChain_exists_canonical S i (regular i)
  choose V' hV' hVE' hSDER' hGeo' using fun i =>
    section5RightEdge_actualChain_exists_canonical T i (regular i)
  have hMap (i) : M.map (V i ∘ p)=P.map (V i) := by
    rw [← Measure.map_map (hV i) hp.measurable,hp.map_eq]
  have hMap' (i) : M.map (V' i ∘ q)=Q.map (V' i) := by
    rw [← Measure.map_map (hV' i) hq.measurable,hq.map_eq]
  have hCoordinate (i : Fin (m+1))
      (hPred : ∀ᵐ z ∂M, ∀ t,
        section5RightEdgePredecessor S i t (p z)=section5RightEdgePredecessor T i t (q z)) :
      ∀ᵐ z ∂M, ∀ t, S.path t (p z) i=T.path t (q z) i := by
    have hSD : HasCanonicalReflectedSDER (M.map (V i ∘ p)) a (b i) (Ioi 0)
        (edgeSingletonWalls (i.val≠0) false) := by
      simpa only [hMap i] using hSDER i
    have hSD' : HasCanonicalReflectedSDER (M.map (V' i ∘ q)) a (b i) (Ioi 0)
        (edgeSingletonWalls (i.val≠0) false) := by
      simpa only [hMap' i] using hSDER' i
    have hInputs : ∀ᵐ z ∂M,
        ((V i ∘ p) z 0).1.1=((V' i ∘ q) z 0).1.1 ∧ ∀ t,
        ((V i ∘ p) z t).1.2=((V' i ∘ q) z t).1.2 ∧
        ((V i ∘ p) z t).2.2.2=((V' i ∘ q) z t).2.2.2 := by
      filter_upwards [hp.quasiMeasurePreserving.ae (hVE i),hq.quasiMeasurePreserving.ae (hVE' i),
        hp.quasiMeasurePreserving.ae S.initial,hq.quasiMeasurePreserving.ae T.initial,
        hInput,hPred] with z he he' h0 h0' hi hpr
      simp only [Function.comp_apply,he 0,he' 0,he,he',h0,h0']
      exact ⟨congrArg (fun r => fun _ : Fin 1 => r i) hi.1,
        fun t => ⟨hpr t,funext fun _ => hi.2 i t⟩⟩
    have hEq := section4Canonical_path_agreement (regular i) (L i) K (hb i) hρ hnoise
      (edgeSingletonWalls (i.val≠0) false) (V i ∘ p) (V' i ∘ q)
      ((hV i).comp hp.measurable) ((hV' i).comp hq.measurable) hSD hSD'
      (hp.quasiMeasurePreserving.ae (hGeo i)) (hq.quasiMeasurePreserving.ae (hGeo' i)) hInputs
    filter_upwards [hEq,hp.quasiMeasurePreserving.ae (hVE i),hq.quasiMeasurePreserving.ae (hVE' i)]
      with z he hv hv' t
    have he := congrFun (he t) (0 : Fin 1)
    simpa only [Function.comp_apply,hv t,hv' t] using he
  have hPos (i : Fin (m+1)) : ∀ᵐ z ∂M, ∀ t, S.path t (p z) i=T.path t (q z) i := by
    refine Fin.induction ?_ (fun j hj => ?_) i
    · apply hCoordinate 0
      exact ae_of_all _ fun _ _ => rfl
    · apply hCoordinate j.succ
      filter_upwards [hj] with z hz t
      funext k
      change S.path t (p z) j.castSucc=T.path t (q z) j.castSucc
      exact hz t
  filter_upwards [ae_all_iff.mpr hPos] with z hz t
  exact funext fun i => hz i t

/-- Once positions and original drivers agree on a coupling, the actual
one-sided pushes agree as well. This uses uniqueness of the raw Itô-sum
limit and continuity, without transporting a source filtration. -/
theorem section5RightEdge_actualChain_regulators_on_coupling
    {Ω Ξ Z : Type*} [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ] [MeasurableSpace Z]
    {P : Measure Ω} {Q : Measure Ξ} {M : Measure Z}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure M]
    {ℱ : Filtration Time mΩ} {𝒢 : Filtration Time mΞ} {m : ℕ}
    {B : Fin (m+1) → Time → Ω → ℝ} {C : Fin (m+1) → Time → Ξ → ℝ}
    {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s≤t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {hC : ∀ i, IsBrownianReal (C i) Q} {hCa : ∀ i, StronglyAdapted 𝒢 (C i)}
    {hind' : ∀ i s t, s≤t → Indep
      (MeasurableSpace.comap (fun ω => C i t ω-C i s ω) inferInstance) (𝒢 s) Q}
    {a : ℝ → ℝ} {b : Fin (m+1) → ℝ → ℝ} {ξ : Ω → Row (m+1)} {ζ : Ξ → Row (m+1)}
    (S : ActualEdgeChain hB hBa hind (Ioi 0) a b false ξ)
    (T : ActualEdgeChain hC hCa hind' (Ioi 0) a b false ζ)
    {p : Z → Ω} {q : Z → Ξ} (hp : MeasurePreserving p M P) (hq : MeasurePreserving q M Q)
    (hDriver : ∀ᵐ z ∂M, ∀ i t, B i t (p z)=C i t (q z))
    (hPos : ∀ᵐ z ∂M, ∀ t, S.path t (p z)=T.path t (q z)) :
    ∀ᵐ z ∂M, ∀ t, S.lowerPush t (p z)=T.lowerPush t (q z) ∧
      S.upperPush t (p z)=T.upperPush t (q z) := by
  have hUpperS : ∀ᵐ ω ∂P, ∀ t i, S.upperPush t ω i=0 := by
    filter_upwards [section5RightEdge_actualChain_inactivePushes S] with ω hz t i
    refine Fin.cases (hz t).2.1 (fun j => ?_) i
    simpa only [Bool.false_eq_true,ite_false] using (hz t).2.2 j
  have hUpperT : ∀ᵐ ω ∂Q, ∀ t i, T.upperPush t ω i=0 := by
    filter_upwards [section5RightEdge_actualChain_inactivePushes T] with ω hz t i
    refine Fin.cases (hz t).2.1 (fun j => ?_) i
    simpa only [Bool.false_eq_true,ite_false] using (hz t).2.2 j
  have hLower (i : Fin (m+1)) (t : Time) :
      (fun z => S.lowerPush t (p z) i)=ᵐ[M] (fun z => T.lowerPush t (q z) i) := by
    have hs := measurePreserving_pullback_tendstoInMeasure hp
      (section5RightEdge_actualChain_itoSum S i t)
    have ht := measurePreserving_pullback_tendstoInMeasure hq
      (section5RightEdge_actualChain_itoSum T i t)
    have hSums : ∀ r,
        (itoSum (fun s ω => Real.sqrt (2*a (S.path s ω i))) (B i) t r ∘ p)=ᵐ[M]
        (itoSum (fun s ω => Real.sqrt (2*a (T.path s ω i))) (C i) t r ∘ q) := by
      intro r
      filter_upwards [hPos,hDriver] with z hz hd
      simp only [Function.comp_apply,itoSum]
      apply Finset.sum_congr rfl
      intro l hl
      rw [hz,hd,hd]
    have he := tendstoInMeasure_ae_unique (hs.congr_left hSums) ht
    filter_upwards [he,hPos,hp.quasiMeasurePreserving.ae hUpperS,
      hq.quasiMeasurePreserving.ae hUpperT] with z he hz hus hut
    simp only [Function.comp_apply,hz,hus,hut] at he
    linarith only [he]
  filter_upwards [ae_all_iff.mpr (fun k : ℕ => ae_all_iff.mpr (fun i => hLower i (denseSeq Time k))),
    hp.quasiMeasurePreserving.ae S.push_regular,hq.quasiMeasurePreserving.ae T.push_regular,
    hp.quasiMeasurePreserving.ae hUpperS,hq.quasiMeasurePreserving.ae hUpperT] with z hl hs ht hus hut t
  constructor
  · funext i
    exact congrFun ((denseRange_denseSeq Time).equalizer (hs i).1.1 (ht i).1.1
      (funext fun k => hl k i)) t
  · exact funext fun i => (hus t i).trans (hut t i).symm

end MatrixBMDrift
