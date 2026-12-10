module

public import MatrixBMDrift.Section5RightEdgeUniqueness
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCausalReflectedRowPath
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCausalReflectedRowCompact
public import MatrixBougerol.PicardLawTransportBrownian

/-! Causal measurable readouts of supplied standalone edge systems.
The original Brownian basis and both contact regulators are retained during
the comparison. Cross-basis uniqueness requires an additional common-law
transport; it is not inferred merely from same-driver uniqueness. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open MatrixBougerol.RelativeNullAugmentation

namespace MatrixBMDrift

section Lift
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ 𝒢 : Filtration Time mΩ} {m : ℕ} {B : Fin (m+1) → Time → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)} {hBg : ∀ i, StronglyAdapted 𝒢 (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {hindg : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (𝒢 s) P}
  {I : Set ℝ} {a : ℝ → ℝ} {b : Fin (m+1) → ℝ → ℝ} {side : Bool}
  {ξ : Ω → Row (m+1)}

/-- Enlarge the filtration of an actual edge solution while preserving its
original stochastic integrals and original two regulators. -/
def section5RightEdge_liftChain
    (S : ActualEdgeChain hB hBa hind I a b side ξ) (hFG : ℱ ≤ 𝒢) :
    ActualEdgeChain hB hBg hindg I a b side ξ where
  path := S.path
  adapted t := (S.adapted t).mono (hFG t)
  continuous := S.continuous
  initial := S.initial
  interior := S.interior
  lowerPush := S.lowerPush
  upperPush := S.upperPush
  lowerPush_adapted t := (S.lowerPush_adapted t).mono (hFG t)
  upperPush_adapted t := (S.upperPush_adapted t).mono (hFG t)
  push_regular := S.push_regular
  finitePrefix r := by
    obtain ⟨Q⟩ := S.finitePrefix r
    exact ⟨{
      lower := Q.lower
      upper := Q.upper
      equation := fun i => (Q.equation i).monotoneFiltrationLift
        (hBg := hBg i) (hindg := hindg i) hFG
      lower_adapted := fun i t => (Q.lower_adapted i t).mono (hFG t)
      upper_adapted := fun i t => (Q.upper_adapted i t).mono (hFG t)
      path_eq := Q.path_eq
      push_eq := Q.push_eq
      base_walls := Q.base_walls
      successor_walls := Q.successor_walls }⟩
end Lift

section Causal
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration Time mΩ} {m : ℕ} {B : Fin (m+1) → Time → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {I : Set ℝ} {a : ℝ → ℝ} {b : Fin (m+1) → ℝ → ℝ} {side : Bool}
  {ξ : Ω → Row (m+1)}

/-- The literal inputs to a standalone edge system: its own initial edge
vector and its own original Brownian driver history. -/
def section5RightEdgeInput (ξ : Ω → Row (m+1))
    (B : Fin (m+1) → Time → Ω → ℝ) (ω : Ω) :
    Row (m+1) × (Time → Row (m+1)) :=
  (ξ ω, fun t i => B i t ω)

/-- The initial weak edge ordering follows from the actual predecessor
walls and their original one-sided bounds. -/
theorem section5RightEdge_actualChain_initial_order
    (S : ActualEdgeChain hB hBa hind I a b side ξ) :
    ∀ᵐ ω ∂P, (∀ i, ξ ω i ∈ I) ∧ ∀ i : Fin m,
      if side then ξ ω i.succ ≤ ξ ω i.castSucc else ξ ω i.castSucc ≤ ξ ω i.succ := by
  obtain ⟨Q⟩ := S.finitePrefix (fun _ => 0)
  filter_upwards [S.initial,S.interior,Q.path_eq,Q.successor_walls,
    ae_all_iff.mpr (fun i => (Q.equation i).lower_bound),
    ae_all_iff.mpr (fun i => (Q.equation i).upper_bound)] with ω h0 hI he hw hl hu
  refine ⟨fun i => h0 ▸ hI 0 i,fun i => ?_⟩
  cases hs : side with
  | false =>
    have h := hl i.succ 0 (le_refl 0)
    have hw := (hw 0 (le_refl 0) i).1
    simp only [hs,Bool.false_eq_true,ite_false] at hw ⊢
    rw [hw,he 0 (le_refl 0) i.succ,h0] at h
    exact h
  | true =>
    have h := hu i.succ 0 (le_refl 0)
    have hw := (hw 0 (le_refl 0) i).1
    simp only [hs,ite_true] at hw ⊢
    rw [hw,he 0 (le_refl 0) i.succ,h0] at h
    exact h

/-- Every supplied live edge chain factors causally through its initial
state and its Brownian drivers. The factorization is derived by constructing
on the input-generated completed filtration and using actual pathwise
uniqueness, rather than assumed as an extra strong-solution field. -/
theorem section5RightEdge_actualChain_prefixReadout
    (S : ActualEdgeChain hB hBa hind I a b side ξ)
    (hξ : StronglyMeasurable[ℱ 0] ξ)
    (regular : ∀ i, ScalarDiffusionRegularOn a (b i) I)
    {v : ℝ} (hv : v ∈ I) (c q : Fin (m+1) → ℝ)
    (hc : ∀ i, c i ∈ I) (hq : ∀ i, 0 < q i)
    (hSigmaL : ∀ i, scalarFellerLowerSigma a (b i) I (c i) (q i) v = ⊤)
    (hSigmaU : ∀ i, scalarFellerUpperSigma a (b i) I (c i) (q i) v = ⊤)
    (L : Fin (m+1) → ℝ≥0) (hb : ∀ i, LipschitzOnWith (L i) (b i) I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (2*a x)-Real.sqrt (2*a y))^2 ≤ (K : ℝ)*ρ |x-y|)
    (T : Time) :
    ∃ F : (Row (m+1) × (Iic T → Row (m+1))) → (Iic T → Row (m+1)),
      Measurable F ∧ ∀ᵐ ω ∂P, ∀ t : Iic T,
        S.path t.val ω = F (ξ ω, fun s i => B i s.val ω) t := by
  let D : Time → Ω → Row (m+1) := reflectedRowDriver B
  let Z : Time → Ω → Unit := fun _ _ => ()
  have hD : ∀ t, Measurable[ℱ t] (D t) := reflectedRowDriver_measurable ℱ B hBa
  have hZ : ∀ t, Measurable[ℱ t] (Z t) := fun _ => measurable_const
  let G := reflectedRowCompletedFiltration P ℱ ξ D Z hξ.measurable hD hZ
  obtain ⟨hBG,hIG⟩ := reflectedRow_driver_contract ℱ B hBa hind ξ hξ Z hZ
  have hξG : StronglyMeasurable[G 0] ξ :=
    (reflectedRowCompletedFiltration_initial_measurable P ℱ ξ D Z hξ.measurable hD hZ).stronglyMeasurable
  obtain ⟨R⟩ := exists_actualEdgeChain (hB := hB) (hBa := hBG) (hind := hIG)
    regular hv c q hc hq hSigmaL hSigmaU L hb
    (reflectedRowCompletedFiltration_null_initial P ℱ ξ D Z hξ.measurable hD hZ)
    side ξ hξG (section5RightEdge_actualChain_initial_order S)
  have hBA : ∀ i, StronglyAdapted (relativeFiltration P ℱ) (B i) :=
    fun i => stronglyAdapted_mono P ℱ (B i) (hBa i)
  have hIA : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance)
      (relativeFiltration P ℱ s) P := fun i s t hst =>
    indep_relativeCompletion_right P (hind i s t hst)
  let S' := section5RightEdge_liftChain (hBg := hBA) (hindg := hIA) S (le_relativeFiltration P ℱ)
  let R' := section5RightEdge_liftChain (hBg := hBA) (hindg := hIA) R
    (reflectedRowCompletedFiltration_le_relativeFiltration P ℱ ξ D Z hξ.measurable hD hZ)
  have hEq := S'.path_push_unique_of_modulus R' Filter.EventuallyEq.rfl hρ K hnoise L hb
  obtain ⟨F,hF,hRead⟩ := exists_measurable_reflectedRow_historyFactor P ℱ ξ D Z
    hξ.measurable hD hZ R.path T
    (fun s hs => (R.adapted s).mono (G.mono hs))
    (R.continuous.mono fun _ h => h.comp continuous_subtype_val)
  let addUnit (p : Row (m+1) × (Iic T → Row (m+1))) :
      ReflectedRowHistory (Row (m+1)) (Row (m+1)) Unit T :=
    (p.1,p.2,fun _ => ())
  have hAdd : Measurable addUnit := measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  refine ⟨F ∘ addUnit,hF.comp hAdd,?_⟩
  filter_upwards [hEq,hRead] with ω he hr t
  exact (he t.val).1.trans (hr t)

/-- One Borel map reads the entire continuous edge path at all times. -/
theorem section5RightEdge_actualChain_allTimeReadout
    (S : ActualEdgeChain hB hBa hind I a b side ξ)
    (hξ : StronglyMeasurable[ℱ 0] ξ)
    (regular : ∀ i, ScalarDiffusionRegularOn a (b i) I)
    {v : ℝ} (hv : v ∈ I) (c q : Fin (m+1) → ℝ)
    (hc : ∀ i, c i ∈ I) (hq : ∀ i, 0 < q i)
    (hSigmaL : ∀ i, scalarFellerLowerSigma a (b i) I (c i) (q i) v = ⊤)
    (hSigmaU : ∀ i, scalarFellerUpperSigma a (b i) I (c i) (q i) v = ⊤)
    (L : Fin (m+1) → ℝ≥0) (hb : ∀ i, LipschitzOnWith (L i) (b i) I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (2*a x)-Real.sqrt (2*a y))^2 ≤ (K : ℝ)*ρ |x-y|)
 :
    ∃ F : (Row (m+1) × (Time → Row (m+1))) → C(Time, Row (m+1)),
      Measurable F ∧ ∀ᵐ ω ∂P, ∀ t,
        S.path t ω = F (section5RightEdgeInput ξ B ω) t := by
  let D : Time → Ω → Row (m+1) := reflectedRowDriver B
  let Z : Time → Ω → Unit := fun _ _ => ()
  have hPrefix (T : Time) :
      ∃ F : ReflectedRowHistory (Row (m+1)) (Row (m+1)) Unit T → Iic T → Row (m+1),
        Measurable F ∧ ∀ᵐ ω ∂P, ∀ t : Iic T,
          S.path t.val ω = F (reflectedRowHistory ξ D Z T ω) t := by
    obtain ⟨F,hF,hRead⟩ := section5RightEdge_actualChain_prefixReadout S hξ regular hv c q
      hc hq hSigmaL hSigmaU L hb hρ K hnoise T
    let dropUnit (p : ReflectedRowHistory (Row (m+1)) (Row (m+1)) Unit T) := (p.1,p.2.1)
    have hDrop : Measurable dropUnit := measurable_fst.prodMk measurable_snd.fst
    exact ⟨F ∘ dropUnit,hF.comp hDrop,hRead⟩
  obtain ⟨F,hF,hRead⟩ := exists_measurable_reflectedRow_allTimeReadout
    P ξ D Z S.path S.continuous hPrefix
  let addUnit (p : Row (m+1) × (Time → Row (m+1))) :
      ReflectedRowFullHistory (Row (m+1)) (Row (m+1)) Unit :=
    (p.1,p.2,fun _ => ())
  have hAdd : Measurable addUnit := measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  exact ⟨F ∘ addUnit,hF.comp hAdd,hRead⟩

end Causal

/-- Independent Brownian input vectors have the same complete input law
on different probability bases once the initial edge laws agree. -/
theorem section5RightEdge_input_identDistrib
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {m : ℕ} {ξ : Ω → Row (m+1)} {ζ : Ξ → Row (m+1)}
    {B : Fin (m+1) → Time → Ω → ℝ} {C : Fin (m+1) → Time → Ξ → ℝ}
    (hB : ∀ i, IsPreBrownianReal (B i) P) (hC : ∀ i, IsPreBrownianReal (C i) Q)
    (hmB : ∀ i t, Measurable (B i t)) (hmC : ∀ i t, Measurable (C i t))
    (hBi : iIndepFun (fun i ω t => B i t ω) P)
    (hCi : iIndepFun (fun i ω t => C i t ω) Q)
    (hξζ : IdentDistrib ξ ζ P Q)
    (hξB : IndepFun ξ (fun ω i t => B i t ω) P)
    (hζC : IndepFun ζ (fun ω i t => C i t ω) Q) :
    IdentDistrib (section5RightEdgeInput ξ B) (section5RightEdgeInput ζ C) P Q := by
  have hDrivers := MatrixBougerol.PicardLawTransportBrownian.brownian_family_identDistrib
    hB hC hmB hmC hBi hCi
  have hJoint := hξζ.prodMk hDrivers hξB hζC
  exact hJoint.comp (measurable_fst.prodMk
    (Measurable.of_eval fun t => Measurable.of_eval fun i =>
      (measurable_pi_apply t).comp ((measurable_pi_apply i).comp measurable_snd)))

/-- A common measurable causal readout transports equal input laws to
actual continuous edge-path laws. The common-readout hypothesis records
the precise remaining transport step in cross-basis uniqueness. -/
theorem section5RightEdge_continuousLaw_eq_of_commonReadout
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} {m : ℕ}
    {ξ : Ω → Row (m+1)} {ζ : Ξ → Row (m+1)}
    {B : Fin (m+1) → Time → Ω → ℝ} {C : Fin (m+1) → Time → Ξ → ℝ}
    {X : Ω → C(Time, Row (m+1))} {Y : Ξ → C(Time, Row (m+1))}
    (F : (Row (m+1) × (Time → Row (m+1))) → C(Time, Row (m+1)))
    (hF : Measurable F)
    (hInput : IdentDistrib (section5RightEdgeInput ξ B) (section5RightEdgeInput ζ C) P Q)
    (hX : X =ᵐ[P] F ∘ section5RightEdgeInput ξ B)
    (hY : Y =ᵐ[Q] F ∘ section5RightEdgeInput ζ C) : P.map X = Q.map Y := by
  rw [Measure.map_congr hX,Measure.map_congr hY]
  exact (hInput.comp hF).map_eq

end MatrixBMDrift
