module

public import MatrixBMDrift.Section5BesqArrayOriginProjection
public import MatrixBMDrift.BesqStrongGibbsSolution
public import MatrixBMDrift.Section5GeneralRightEdge
public import MatrixBMDrift.Section4LocalTimeArrayContactCharts
public import InterlacingDiffusions.Stochastic.ConstructedBrownian
public import InterlacingDiffusions.Stochastic.FiniteIndependentBrownian
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelDriverGluePaths

/-! Actual continuous Gibbs-started BESQ arrays at every positive
entrance time, driven by fresh independent Brownian paths. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open InterlacingDiffusions.Stochastic.PositiveTimePathLaw

namespace MatrixBMDrift

/-- Initial arrays and one independent Gaussian sequence per driver. -/
abbrev BesqGibbsArraySample (n : ℕ) := HalfArray n × (Particle n → GaussianSequenceSample)

/-- The original strong array started with the positive-time Gibbs law
on the finite product of independent Brownian bases. -/
theorem exists_besq_gibbs_entrance_solution {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : PositiveTime) :
    ∃ (P : Measure (BesqGibbsArraySample n)) (X W L U : Time → BesqGibbsArraySample n → HalfArray n),
      P.map (X 0) = besqZeroEntranceGibbs hn δ μ t.val ∧
      IsReflectedHalfArray P X W L U (fun z => 2*z)
        (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)) := by
  let G := besqZeroEntranceGibbs hn δ μ t.val
  let E := Particle n → GaussianSequenceSample
  let R : Measure E := Measure.pi (fun _ : Particle n => gaussianSequenceMeasure)
  let P : Measure (HalfArray n × E) := G.prod R
  let Z : HalfArray n × E → HalfArray n := Prod.fst
  let W (s : Time) (ω : HalfArray n × E) (a : Level n) (i : Fin (rowWidth a)) :=
    finiteBrownianCopy constructedBrownian (⟨a,i⟩ : Particle n) s ω.2
  let : IsProbabilityMeasure gaussianSequenceMeasure := gaussianSequenceMeasure_probability
  let : IsProbabilityMeasure R := by dsimp [R]; infer_instance
  let : IsProbabilityMeasure G := (besqZeroEntranceGibbs_probability_top_support hn δ hδ μ hμ t.property).1
  let : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hp := measurePreserving_snd (μ := G) (ν := R)
  have hW₀ (s : Time) : Measurable (fun (e : E) (a : Level n) (i : Fin (rowWidth a)) =>
      finiteBrownianCopy constructedBrownian (⟨a,i⟩ : Particle n) s e) :=
    Measurable.of_eval fun a => Measurable.of_eval fun i =>
      (measurable_constructedBrownian s).comp (measurable_pi_apply (⟨a,i⟩ : Particle n))
  have hW (s : Time) : Measurable (W s) := (hW₀ s).comp measurable_snd
  have hB (j : Particle n) : IsBrownianReal (fun s ω => W s ω j.1 j.2) P := by
    have h := finiteBrownianCopy_isBrownianReal gaussianSequenceMeasure constructedBrownian
      constructedBrownian_isBrownianReal j
    exact ⟨⟨fun I => (h.hasLaw I).comp hp.hasLaw⟩, hp.quasiMeasurePreserving.ae h.cont⟩
  have hInd : iIndepFun (fun (j : Particle n) ω s => W s ω j.1 j.2) P := by
    let V (e : E) (j : Particle n) (s : Time) := finiteBrownianCopy constructedBrownian j s e
    have hV (j : Particle n) : Measurable (fun e => V e j) :=
      Measurable.of_eval fun s => (measurable_constructedBrownian s).comp (measurable_pi_apply j)
    have h := finiteBrownianCopy_iIndepFun_paths (ι := Particle n) gaussianSequenceMeasure
      constructedBrownian measurable_constructedBrownian
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun j => ((hV j).comp hp.measurable).aemeasurable)).mpr
    change P.map (V ∘ Prod.snd) = _
    rw [← Measure.map_map (Measurable.of_eval hV) hp.measurable, hp.map_eq,
      h.map_fun_eq_pi_map (fun j => (hV j).aemeasurable)]
    congr 1
    funext j
    rw [← Measure.map_map (hV j) hp.measurable, hp.map_eq]
  have hFresh : IndepFun Z (fun ω s => W s ω) P :=
    indepFun_prod measurable_id (Measurable.of_eval hW₀)
  let η := wideBesqZeroEntranceMeasure (δ/2-1) μ t.val
  have hν : 0 ≤ δ/2-1 := by linarith
  have hη : IsProbabilityMeasure η := isProbabilityMeasure_wideBesqZeroEntranceMeasure hν μ hμ t.val t.property
  obtain ⟨Q,hQ,_,_⟩ := lemma59_besq_zero_entrance δ hδ μ hμ
  have hηS : η (positiveChamber n)ᶜ = 0 :=
    ((wideBesq_zero_entrance_of_mass hν μ hμ Q hQ
      (isProbabilityMeasure_wideBesqZeroEntranceMeasure hν μ hμ)) t.val t.property).2.1
  obtain ⟨X,L,U,hX0,hRef,_⟩ :=
    (besqStrongGibbsSolution (Ω := HalfArray n × E) n hn δ μ hδ hμ η hη hηS).2.2
      P Z W inferInstance measurable_fst hW hB hInd hFresh
      (measurePreserving_fst (μ := G) (ν := R)).map_eq
  have hInit : P.map (X 0) = G := hX0 ▸ (measurePreserving_fst (μ := G) (ν := R)).map_eq
  exact ⟨P,X,W,L,U,hInit,hRef⟩

/-- The supplied array's actual continuous position record has the
evolved Gibbs marginals and the exact conditioned top finite laws. -/
theorem besq_gibbs_entrance_record_laws {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (hn : 0 < n) (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (Q : MarkovSemigroup (Row n)) (hQ : HasInteriorDensity Q (driftSpectralDensity (δ/2-1) μ.val))
    (t : PositiveTime) {P : Measure Ω} {X W L U : Time → Ω → HalfArray n}
    (hInit : P.map (X 0) = besqZeroEntranceGibbs hn δ μ t.val)
    (hRef : IsReflectedHalfArray P X W L U (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)))
    (f : Ω → C(Time,HalfArray n)) (hf : Measurable f) (hfRead : ∀ᵐ ω ∂P, ∀ t, f ω t = X t ω) :
    IsProbabilityMeasure (P.map f) ∧ (∀ᵐ p ∂P.map f, ∀ s, InHalfArray (p s)) ∧
      (∀ s : Time, (P.map f).map (fun p => p s) = besqZeroEntranceGibbs hn δ μ (t.val+s)) ∧
      HasMarkovFiniteDimensionalLaws (P.map f) (fun s p => topRow hn (p s))
        (wideBesqZeroEntranceMeasure (δ/2-1) μ t.val) Q.transitionFamily := by
  let : IsProbabilityMeasure P := hRef.1
  let η := wideBesqZeroEntranceMeasure (δ/2-1) μ t.val
  have hν : 0 ≤ δ/2-1 := by linarith
  have hη : IsProbabilityMeasure η := isProbabilityMeasure_wideBesqZeroEntranceMeasure hν μ hμ t.val t.property
  have hηS : η (positiveChamber n)ᶜ = 0 :=
    ((wideBesq_zero_entrance_of_mass hν μ hμ Q hQ
      (isProbabilityMeasure_wideBesqZeroEntranceMeasure hν μ hμ)) t.val t.property).2.1
  obtain ⟨Q',hTop0,hTop,hQ',_⟩ :=
    wideBesq_supplied_top_evolved_gibbs hn δ μ hδ hμ η P X W L U hη hηS hInit hRef
  have hTopQ := hTop.change_semigroup_of_same_interior_density hQ' hQ fun s =>
    hRef.2.2.2.2.2.2.2.1.mono fun _ h => topRow_mem_positiveChamber hn (h.1 s).1
  have hTopL := section5_markovFDD_of_hasMarkovLaw hTopQ
  rw [hTop0] at hTopL
  refine ⟨(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance, ?_, ?_, ?_⟩
  · apply (ae_map_iff hf.aemeasurable ?_).mpr
    · filter_upwards [hfRead,hRef.2.2.2.2.2.2.2.1] with ω hω hx s
      rw [hω]
      exact hx.1 s
    · exact OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem
        ((isOpen_arrayRowDomain n).isLocallyClosed.inter (isClosed_arrayWallDomain n).isLocallyClosed)
  · intro s
    rw [Measure.map_map (ContinuousMap.measurable_eval _) hf]
    change P.map (fun ω => f ω s) = _
    rw [Measure.map_congr (hfRead.mono fun _ h => h s),
      proposition57_besq_zero hn δ hδ μ hμ P X W L U t.val s t.property hInit hRef]
    rfl
  · let top (p : C(Time,HalfArray n)) (s : Time) := topRow hn (p s)
    have htop (s : Time) : Measurable fun p => top p s :=
      (measurable_topRow hn).comp (ContinuousMap.measurable_eval s)
    refine hasMarkovFiniteDimensionalLaws_of_identDistrib htop hTopQ.2.1 ⟨
      (Measurable.of_eval htop).aemeasurable, (Measurable.of_eval hTopQ.2.1).aemeasurable, ?_⟩ hTopL
    rw [Measure.map_map (Measurable.of_eval htop) hf]
    exact Measure.map_congr (hfRead.mono fun _ h => funext fun s => congrArg (topRow hn) (h s))

/-- A positive-time Gibbs entrance law starts a genuine reflected BESQ
array. Its continuous path record has every evolved Gibbs marginal and
the exact conditioned top finite-dimensional laws. -/
theorem exists_besq_gibbs_entrance_tail {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (Q : MarkovSemigroup (Row n)) (hQ : HasInteriorDensity Q (driftSpectralDensity (δ/2-1) μ.val))
    (t : PositiveTime) :
    ∃ M : Measure C(Time,HalfArray n), IsProbabilityMeasure M ∧
      (∀ᵐ p ∂M, ∀ s, InHalfArray (p s)) ∧
      (∀ s : Time, M.map (fun p => p s) = besqZeroEntranceGibbs hn δ μ (t.val+s)) ∧
      HasMarkovFiniteDimensionalLaws M (fun s p => topRow hn (p s))
        (wideBesqZeroEntranceMeasure (δ/2-1) μ t.val) Q.transitionFamily := by
  obtain ⟨P,X,W,L,U,hInit,hRef⟩ := exists_besq_gibbs_entrance_solution hn δ hδ μ hμ t
  have hX (s : Time) : Measurable (X s) :=
    ((hRef.2.2.2.2.2.2.1 s).1).mono
      (sup_le (naturalPast_le W hRef.2.1 s) hRef.2.2.1.comap_le) le_rfl
  obtain ⟨f,hf,hfRead⟩ := exists_measurable_continuous_path_of_eval P X hX
    (hRef.2.2.2.2.2.2.2.1.mono fun _ h => h.2.1)
  exact ⟨P.map f,besq_gibbs_entrance_record_laws hn δ hδ μ hμ Q hQ t hInit hRef f hf hfRead⟩

end MatrixBMDrift
