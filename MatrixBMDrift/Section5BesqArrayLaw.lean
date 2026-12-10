module

public import MatrixBMDrift.Section5BesqArrayLawCoupling
public import MatrixBMDrift.Section5BesqArrayLawPullback
public import MatrixBMDrift.Section4BesqUniqueness
public import MatrixBMDrift.Section4RegulatorAgreement
public import MatrixBougerol.PicardLawTransportBrownian
public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonFiniteLaw

/-! The law of the full BESQ half-array is determined by its initial
law. The two Brownian bases are coupled over their actual common inputs. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace MatrixBMDrift

/-- Couple the two arrays' entire input paths. The conditional coupling
uses a countable dense readout. Brownian continuity makes the drivers
equal at every time on the selected measurable conull subtype. -/
theorem IsReflectedHalfArray.exists_input_coupling
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    {n : ℕ} {P : Measure Ω} {Q : Measure Ξ}
    {X W L U : Time → Ω → HalfArray n} {Y V L' U' : Time → Ξ → HalfArray n}
    {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hX : IsReflectedHalfArray P X W L U a b)
    (hY : IsReflectedHalfArray Q Y V L' U' a b)
    (hInit : P.map (X 0) = Q.map (Y 0)) :
    ∃ (S : Set (Ω × Ξ)) (R : Measure S),
      MeasurePreserving (fun z : S => z.val.1) R P ∧
      MeasurePreserving (fun z : S => z.val.2) R Q ∧
      ∀ z : S, X 0 z.val.1 = Y 0 z.val.2 ∧ ∀ t, W t z.val.1 = V t z.val.2 := by
  rcases hX with ⟨hP,hW,hX0,hB,hInd,hFresh,_,_,_⟩
  rcases hY with ⟨hQ,hV,hY0,hD,hInd',hFresh',_,_,_⟩
  let : IsProbabilityMeasure P := hP
  let : IsProbabilityMeasure Q := hQ
  let B (j : Particle n) (t : Time) (ω : Ω) := W t ω j.1 j.2
  let D (j : Particle n) (t : Time) (ω : Ξ) := V t ω j.1 j.2
  let reorder (z : Time → HalfArray n) (j : Particle n) (t : Time) := z t j.1 j.2
  have hr : Measurable reorder := by
    apply Measurable.of_eval
    intro j
    apply Measurable.of_eval
    intro t
    change Measurable (fun z : Time → HalfArray n => z t j.1 j.2)
    fun_prop
  have hProject (j : Particle n) : Measurable (fun y : HalfArray n => y j.1 j.2) := by fun_prop
  have hBmeas (j : Particle n) (t : Time) : Measurable (B j t) := (hProject j).comp (hW t)
  have hDmeas (j : Particle n) (t : Time) : Measurable (D j t) := (hProject j).comp (hV t)
  have hDrivers := MatrixBougerol.PicardLawTransportBrownian.brownian_family_identDistrib
    (fun j => (hB j).toIsPreBrownianReal) (fun j => (hD j).toIsPreBrownianReal)
    hBmeas hDmeas hInd hInd'
  have h0 : IdentDistrib (X 0) (Y 0) P Q := ⟨hX0.aemeasurable,hY0.aemeasurable,hInit⟩
  have hJoint := h0.prodMk hDrivers
    (hFresh.comp measurable_id hr) (hFresh'.comp measurable_id hr)
  let d := denseSeq Time
  let F (ω : Ω) : HalfArray n × (ℕ → HalfArray n) := (X 0 ω, fun k => W (d k) ω)
  let G (ω : Ξ) : HalfArray n × (ℕ → HalfArray n) := (Y 0 ω, fun k => V (d k) ω)
  let eval (z : HalfArray n × (Particle n → Time → ℝ)) : HalfArray n × (ℕ → HalfArray n) :=
    (z.1, fun k a i => z.2 ⟨a,i⟩ (d k))
  have heval : Measurable eval := measurable_fst.prodMk (Measurable.of_eval fun k =>
    Measurable.of_eval fun a => Measurable.of_eval fun i =>
      (measurable_pi_apply (d k)).comp ((measurable_pi_apply (⟨a,i⟩ : Particle n)).comp measurable_snd))
  have hCode : P.map F = Q.map G := (hJoint.comp heval).map_eq
  obtain ⟨C,hFirst,hSecond,hSame⟩ := exists_measure_coupling_of_common_readout P Q F G
    (hX0.prodMk (Measurable.of_eval fun k => hW (d k)))
    (hY0.prodMk (Measurable.of_eval fun k => hV (d k))) hCode
  have hWC : ∀ᵐ ω ∂P, Continuous (fun t => W t ω) := by
    filter_upwards [ae_all_iff.mpr fun j => (hB j).cont] with ω hω
    exact continuous_pi fun a => continuous_pi fun i => hω ⟨a,i⟩
  have hVC : ∀ᵐ ω ∂Q, Continuous (fun t => V t ω) := by
    filter_upwards [ae_all_iff.mpr fun j => (hD j).cont] with ω hω
    exact continuous_pi fun a => continuous_pi fun i => hω ⟨a,i⟩
  apply exists_common_coupling_subtype C hFirst hSecond
    (condition := fun z => X 0 z.1 = Y 0 z.2 ∧ ∀ t, W t z.1 = V t z.2)
  filter_upwards [hSame,hFirst.quasiMeasurePreserving.ae hWC,hSecond.quasiMeasurePreserving.ae hVC]
    with z hz hw hv
  refine ⟨congrArg Prod.fst hz, ?_⟩
  exact (denseRange_denseSeq Time).equalizer hw hv (congrArg Prod.snd hz) |> congrFun

/-- Equality in law for the original wide BESQ half-array, including
both regulators, on distinct probability bases with the same initial law. -/
theorem wideBesq_supplied_array_eq_in_law
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    {n : ℕ} (hn : 0 < n) (δ : ℝ) (hδ : 2 ≤ δ)
    (μ : ClosedChamber n) {P : Measure Ω} {Q : Measure Ξ}
    {X W L U : Time → Ω → HalfArray n} {Y V L' U' : Time → Ξ → HalfArray n}
    (hX : IsReflectedHalfArray P X W L U (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)))
    (hY : IsReflectedHalfArray Q Y V L' U' (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)))
    (hInit : P.map (X 0) = Q.map (Y 0)) :
    IdentDistrib (fun ω t => (X t ω,L t ω,U t ω)) (fun ω t => (Y t ω,L' t ω,U' t ω)) P Q := by
  obtain ⟨S,R,hP,hQ,hInput⟩ := hX.exists_input_coupling hY hInit
  let left (z : S) := z.val.1
  let right (z : S) := z.val.2
  let A (t : Time) := X t ∘ left
  let B (t : Time) := Y t ∘ right
  let D (t : Time) := W t ∘ left
  have hDriver : (fun t => V t ∘ right) = D := funext fun t => funext fun z => (hInput z).2 t |>.symm
  have hLeft := hX.pullback_measurePreserving hP
  have hRight := hY.pullback_measurePreserving hQ
  change IsReflectedHalfArray R A D (fun t => L t ∘ left) (fun t => U t ∘ left) _ _ at hLeft
  change IsReflectedHalfArray R B (fun t => V t ∘ right)
    (fun t => L' t ∘ right) (fun t => U' t ∘ right) _ _ at hRight
  rw [hDriver] at hRight
  let ν := δ/2-1
  let r : Row n := fun i => μ.val i/2
  let parameter := gibbsParameterExtension r
  have hν : 0 ≤ ν := by dsimp [ν]; linarith
  have hdim : 2*(ν+1) = δ := by dsimp [ν]; ring
  have hr : gibbsRatePrefix parameter n = r := gibbsRatePrefix_parameterExtension r
  have hr0 (i : Fin n) : 0 ≤ parameter i.val := by
    change 0 ≤ gibbsRatePrefix parameter n i
    rw [hr]
    exact div_nonneg (μ.property.1 i) (by norm_num)
  have hPos : ∀ᵐ z ∂R, ∀ t, A t z = B t z := by
    apply wideBesq_supplied_array_pathwise_unique hn hν parameter hr0
    · simpa only [hdim,hr] using hLeft
    · simpa only [hdim,hr] using hRight
    · exact ae_of_all _ fun z => (hInput z).1
  have hReg := hLeft.regulators_agree_of_positions hRight hPos
  have hmX : Measurable (fun ω t => (X t ω,L t ω,U t ω)) := by
    apply Measurable.of_eval
    intro t
    have hd := sup_le (naturalPast_le W hX.2.1 t) hX.2.2.1.comap_le
    obtain ⟨hx,hl,hu⟩ := hX.2.2.2.2.2.2.1 t
    exact (hx.mono hd le_rfl).prodMk ((hl.mono hd le_rfl).prodMk (hu.mono hd le_rfl))
  have hmY : Measurable (fun ω t => (Y t ω,L' t ω,U' t ω)) := by
    apply Measurable.of_eval
    intro t
    have hd := sup_le (naturalPast_le V hY.2.1 t) hY.2.2.1.comap_le
    obtain ⟨hy,hl,hu⟩ := hY.2.2.2.2.2.2.1 t
    exact (hy.mono hd le_rfl).prodMk ((hl.mono hd le_rfl).prodMk (hu.mono hd le_rfl))
  refine ⟨hmX.aemeasurable,hmY.aemeasurable,?_⟩
  have hEq : (fun z : S => fun t => (X t (left z),L t (left z),U t (left z))) =ᵐ[R]
      (fun z : S => fun t => (Y t (right z),L' t (right z),U' t (right z))) := by
    filter_upwards [hPos,hReg] with z hz hr
    funext t
    exact Prod.ext (hz t) (Prod.ext (hr t).1 (hr t).2)
  have hMap : R.map ((fun ω t => (X t ω,L t ω,U t ω)) ∘ left) =
      R.map ((fun ω t => (Y t ω,L' t ω,U' t ω)) ∘ right) := Measure.map_congr hEq
  rw [← Measure.map_map hmX hP.measurable, ← Measure.map_map hmY hQ.measurable,
    hP.map_eq,hQ.map_eq] at hMap
  exact hMap

/-- Uniqueness of the actual Borel continuous-position law. The path
records may be defined arbitrarily off their respective conull events. -/
theorem wideBesq_supplied_array_continuousPathLaw_eq
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    {n : ℕ} (hn : 0 < n) (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n)
    {P : Measure Ω} {Q : Measure Ξ}
    {X W L U : Time → Ω → HalfArray n} {Y V L' U' : Time → Ξ → HalfArray n}
    (hX : IsReflectedHalfArray P X W L U (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)))
    (hY : IsReflectedHalfArray Q Y V L' U' (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)))
    (hInit : P.map (X 0) = Q.map (Y 0))
    {F : Ω → C(Time,HalfArray n)} {G : Ξ → C(Time,HalfArray n)}
    (hF : Measurable F) (hG : Measurable G)
    (hfRead : ∀ᵐ ω ∂P, ∀ t, F ω t = X t ω)
    (hgRead : ∀ᵐ ω ∂Q, ∀ t, G ω t = Y t ω) : P.map F = Q.map G := by
  let : IsProbabilityMeasure P := hX.1
  let : IsProbabilityMeasure Q := hY.1
  let : IsProbabilityMeasure (P.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  have hLaw := wideBesq_supplied_array_eq_in_law hn δ hδ μ hX hY hInit
  apply InterlacingDiffusions.Stochastic.ContinuousPathHorizon.measure_eq_of_finite_evaluations_eq
  intro I
  let read (z : Time → HalfArray n × HalfArray n × HalfArray n) (t : I) := (z t.val).1
  have hm : Measurable read := Measurable.of_eval fun t => measurable_fst.comp (measurable_pi_apply t.val)
  have hRead := (hLaw.comp hm).map_eq
  have hEval : Measurable (fun (z : C(Time,HalfArray n)) (t : I) => z t.val) :=
    Measurable.of_eval fun t => ContinuousMap.measurable_eval t.val
  rw [Measure.map_map hEval hF, Measure.map_map hEval hG]
  change (P.map fun ω (t : I) => F ω t.val) = Q.map fun ω (t : I) => G ω t.val
  rw [Measure.map_congr (hfRead.mono fun _ h => funext fun t => h t.val),
    Measure.map_congr (hgRead.mono fun _ h => funext fun t => h t.val)]
  exact hRead

end MatrixBMDrift
