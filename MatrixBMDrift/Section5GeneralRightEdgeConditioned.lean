module

public import MatrixBMDrift.Section5GeneralRightEdge
public import MatrixBMDrift.Section3Theorem

/-! The comparison in Proposition 5.10 can be the actual Section 3
conditioned independent-path process with the literal prescribed initial mix. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open ContinuousPathHorizon

namespace MatrixBMDrift

/-- Normalizing an indicator weight gives exactly conditioning on that event. -/
theorem normalizedLink_indicator_apply_cond {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (K : Kernel A E) [IsSFiniteKernel K] {B : Set E} (hB : MeasurableSet B) (x : A) :
    normalizedLink K (B.indicator 1) x = ProbabilityTheory.cond (K x) B := by
  have hm : Measurable (B.indicator (1 : E → ℝ≥0∞)) := measurable_const.indicator hB
  rw [normalizedLink_apply K hm]
  have hn : kernelNormalizer K (B.indicator 1) x = K x B := by
    simp [kernelNormalizer,lintegral_indicator hB]
  rw [hn]
  have he : (fun w => B.indicator (1 : E → ℝ≥0∞) w / K x B) =
      (K x B)⁻¹ • B.indicator (1 : E → ℝ≥0∞) := by
    funext w
    simp only [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rw [he,withDensity_smul _ hm,withDensity_indicator_one hB]
  rfl

/-- Mixtures of measurable path laws with one common semigroup are Markov
in the actual observation history. -/
theorem HasMarkovLaw.mix_pathKernel {A Ω E : Type*}
    [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace E]
    (K : Kernel A Ω) [IsMarkovKernel K] (ν : Measure A) [IsProbabilityMeasure ν]
    (X : Time → Ω → E) (hm : ∀ t, Measurable (X t)) (Q : MarkovSemigroup E)
    (hK : ∀ x, HasMarkovLaw (K x) X Q) : HasMarkovLaw (K ∘ₘ ν) X Q := by
  refine ⟨inferInstance,hm,?_⟩
  intro s t B C hB hC
  have hBm : MeasurableSet B := naturalPast_le X hm s B hB
  have hg : Measurable (fun w => Q.kernel t (X s w) C) :=
    ((Q.kernel t).measurable_coe hC).comp (hm s)
  change ν.bind K (B ∩ X (s+t) ⁻¹' C) = _
  rw [Measure.bind_apply (hBm.inter ((hm (s+t)) hC)) K.aemeasurable]
  calc
    _ = ∫⁻ x, ∫⁻ w in B, Q.kernel t (X s w) C ∂K x ∂ν :=
      lintegral_congr fun x => (hK x).2.2 s t B C hB hC
    _ = ∫⁻ w in B, Q.kernel t (X s w) C ∂ν.bind K := by
      rw [← lintegral_indicator hBm,Measure.lintegral_bind K.aemeasurable (hg.indicator hBm).aemeasurable]
      simp_rw [lintegral_indicator hBm]

/-- The actual Section 3 conditioned independent laws can be mixed using
any strict positive initial probability. Their complete path law is Markov
with the Section 3 transition density and has exactly the initial mixing law. -/
theorem exists_conditionedIndependentMix {n : ℕ} (D : DiffusionFamily)
    (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered) (hI : D.interval = Ioi 0)
    (rate : Row n) (hr : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0) :
    let R := M.bind (fun x => ProbabilityTheory.cond
      (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval))
    ∃ Q : MarkovSemigroup (Row n), HasMarkovLaw R observe Q ∧
      HasInteriorDensity Q (generalConditionedDensity D.eigenfunction D.p rate) ∧
      R.map (observe 0) = M := by
  intro R
  obtain ⟨Q,hL,hDen⟩ := section3 n D rate hD hAO hr hr0
  have hC : IsOpen (positiveChamber n) := by
    rw [positiveChamber,← hI]
    exact isOpen_orderedIn D.isOpen_interval
  have hAE : ∀ᵐ x ∂M, x ∈ positiveChamber n := ae_iff.mpr hM
  obtain ⟨x₀,hx₀⟩ := hAE.exists
  let C := positiveChamber n
  let x₀' : C := ⟨x₀,hx₀⟩
  let r : Row n → C := observationIn x₀' id
  have hrm : Measurable r := measurable_observationIn hC.measurableSet x₀' measurable_id
  let ν := M.map r
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hrm.aemeasurable).mpr inferInstance
  obtain ⟨z,hz⟩ := hD.1.1
  let z' : D.interval := ⟨z,hz⟩
  let K := (independentPathKernel D hD rate hr0 z').comap
    (Subtype.val : C → Row n) measurable_subtype_coe
  let A := noCollision (n := n) D.interval
  have hA : MeasurableSet A := measurableSet_noCollision D.isOpen_interval
  let L := normalizedLink K (A.indicator 1)
  have hK (x : C) : K x = independentLaw (fun i => D.paths (rate i)) x.val :=
    independentPathKernel_apply_of_interior D hD rate hr0 z'
      (fun i => hI.ge (x.property.1 i))
  have hLlaw (x : C) : HasMarkovLaw (L x) observe Q := by
    rw [show L x = ProbabilityTheory.cond (K x) A from normalizedLink_indicator_apply_cond K hA x,hK]
    exact (hL x.val (by simpa only [hI,positiveChamber,C] using x.property)).2.2
  let : IsMarkovKernel L := ⟨fun x => (hLlaw x).1⟩
  have hMix : L ∘ₘ ν = R := by
    change ν.bind L = M.bind _
    rw [Measure.bind_map hrm.aemeasurable L.aemeasurable]
    apply Measure.bind_congr_right
    filter_upwards [hAE] with x hx
    have he : (r x).val = x := observationIn_coe_of_mem x₀' id x hx
    rw [show L (r x) = ProbabilityTheory.cond (K (r x)) A from
      normalizedLink_indicator_apply_cond K hA (r x),hK,he]
  have hMarkov : HasMarkovLaw R observe Q := hMix ▸
    HasMarkovLaw.mix_pathKernel L ν observe measurable_observe Q hLlaw
  refine ⟨Q,hMarkov,?_,?_⟩
  · intro x hx t ht
    have hxI : x ∈ orderedIn D.interval n := by simpa only [hI,positiveChamber] using hx
    simpa only [hI,positiveChamber] using hDen x hxI t ht
  · have hInitial (x : C) : (L x).map (observe 0) = Measure.dirac x.val := by
      have hi : ∀ᵐ w ∂ProbabilityTheory.cond
          (independentLaw (fun i => D.paths (rate i)) x.val) A, observe 0 w = x.val :=
        (independentLaw_ae_start hD hr0
          (fun i => hI.ge (x.property.1 i))).filter_mono cond_absolutelyContinuous.ae_le
      rw [show L x = ProbabilityTheory.cond (K x) A from normalizedLink_indicator_apply_cond K hA x,
        hK]
      let : IsProbabilityMeasure (ProbabilityTheory.cond
        (independentLaw (fun i => D.paths (rate i)) x.val) A) := by
        simpa only [show L x = ProbabilityTheory.cond (K x) A from
          normalizedLink_indicator_apply_cond K hA x,hK] using (hLlaw x).1
      rw [Measure.map_congr hi,Measure.map_const,measure_univ,one_smul]
    rw [← hMix]
    change (ν.bind L).map (observe 0) = M
    rw [Measure.map_bind L.aemeasurable (measurable_observe 0).aemeasurable]
    simp_rw [hInitial]
    rw [Measure.bind_dirac_eq_map ν measurable_subtype_coe]
    change (M.map r).map (Subtype.val : C → Row n) = M
    rw [Measure.map_map measurable_subtype_coe hrm]
    exact (Measure.map_congr (hAE.mono fun x hx =>
      observationIn_coe_of_mem x₀' id x hx)).trans Measure.map_id

/-- Proposition 5.10 against the literal Section 3 process, mixed over its
starting row with the prescribed probability M. No comparison kernel is an
input: its common Markov law and density are proved from Section 3. -/
theorem section5RightEdge_general_conditioned_proposition510
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (hI : D.interval = Ioi 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hr : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hYW : ∀ i, let b := wideDrift D.a D.b (D.eigenfunction (rate i))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun x => deriv D.a x-b x))
    (dualP : ℝ → Time → ℝ → ℝ → ℝ)
    (hDual : ∀ i, IsKilledDualDensity D.a (wideDrift D.a D.b (D.eigenfunction (rate i)))
      (dualP (rate i)))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (P : Measure Ω) (X W Kplus Kminus : Time → Ω → HalfArray n)
    (hInit : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction rate M)
    (hRef : IsReflectedHalfArray P X W Kplus Kminus D.a
      (levelDrift D.a D.b D.eigenfunction rate)) :
    let R := M.bind (fun x => ProbabilityTheory.cond
      (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval))
    P.map (fun ω => section5RightEdge (X 0 ω)) =
        (gibbsLaw hn D.a D.b D.eigenfunction rate M).map section5RightEdge ∧
      P.map (fun ω t => section5RightEdge (X t ω) (topLevel hn)) =
        R.map (fun w t => section5RowMaximum hn (observe t w)) ∧
      ∃ (F : Ω → C(Time,ℝ)) (G : EnsemblePath n → C(Time,ℝ)),
        Measurable F ∧ Measurable G ∧
        (∀ᵐ ω ∂P, ∀ t, F ω t = section5RightEdge (X t ω) (topLevel hn)) ∧
        (∀ᵐ w ∂R, ∀ t, G w t = section5RowMaximum hn (observe t w)) ∧ P.map F = R.map G := by
  intro R
  obtain ⟨Qc,hR,hQc,hRInit⟩ := exists_conditionedIndependentMix D hD hAO hI rate hr hr0 M hM
  obtain ⟨_,_,_,_,hEdgeInit,hCompare⟩ := section5RightEdge_general_proposition510
    (Ξ := EnsemblePath n) hn D hI hD.1 (hD.2 0 le_rfl) hentrance
    rate hr hr0 (fun i => hD.2 (rate i) (hr0 i)) hYW dualP hDual M hM P X W Kplus Kminus hInit hRef
  have hComparison := hCompare R observe Qc hR hQc hRInit
  exact ⟨hEdgeInit,hComparison.1,hComparison.2 (ae_of_all _ continuous_observe)⟩

end MatrixBMDrift
