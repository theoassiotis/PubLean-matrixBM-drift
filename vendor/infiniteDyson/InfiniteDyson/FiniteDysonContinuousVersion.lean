module

public import InfiniteDyson.FiniteDysonSourceConstruction
public import InfiniteDyson.ConfigurationTightness





@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open InterlacingDiffusions
open scoped NNReal ENNReal BigOperators Topology Classical
namespace InfiniteDyson

/-- A measurable configuration process with a.e. continuous paths has a
measurable actual continuous-path representative. Its initial configuration
is fixed everywhere by using the same constant path on the exceptional set. -/
theorem exists_measurable_configurationPath_version
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (M : Time → Ω → Configuration) (hM : ∀ t, Measurable (M t))
    (η : Configuration) (hc : ∀ᵐ ω ∂μ, Continuous (fun t => M t ω))
    (h0 : ∀ᵐ ω ∂μ, M 0 ω = η) :
    ∃ V : Ω → ConfigurationPath, Measurable V ∧ (∀ ω, V ω 0 = η) ∧
      ∀ᵐ ω ∂μ, ∀ t, V ω t = M t ω := by
  have hgood : ∀ᵐ ω ∂μ, Continuous (fun t => M t ω) ∧ M 0 ω = η := hc.and h0
  obtain ⟨A, hsub, hA, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  have hcA (ω : Ω) (hω : ω ∉ A) : Continuous (fun t => M t ω) ∧ M 0 ω = η := by
    by_contra hn
    exact hω (hsub hn)
  let V : Ω → ConfigurationPath := fun ω =>
    if hω : ω ∈ A then ContinuousMap.const Time η else ⟨fun t => M t ω, (hcA ω hω).1⟩
  refine ⟨V, ?_, ?_, ?_⟩
  · apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    convert (measurable_const.piecewise hA (hM t) :
      Measurable (A.piecewise (fun _ : Ω => η) (M t))) using 1
    funext ω
    by_cases hω : ω ∈ A <;> simp [V, hω]
  · intro ω
    by_cases hω : ω ∈ A
    · simp [V, hω]
    · simpa only [V, dite_eq_right hω, ContinuousMap.coe_mk] using (hcA ω hω).2
  · have hAc : ∀ᵐ ω ∂μ, ω ∉ A := ae_iff.mpr (by simpa using hnull)
    filter_upwards [hAc] with ω hω
    intro t
    simp [V, hω]



theorem exists_continuousVersion_of_ae_continuous_map
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : Ω → ℝ → Configuration) (hf : Measurable f) (η : Configuration)
    (hc : ∀ᵐ ω ∂μ, Continuous (fun t : Time => f ω t))
    (h0 : ∀ᵐ ω ∂μ, f ω 0 = η) :
    ∃ Q : ConfigurationPathLaw, ContinuousVersion (μ.map f) Q η := by
  obtain ⟨V, hV, hV0, hVe⟩ := exists_measurable_configurationPath_version
    (fun t ω => f ω t) (fun t => (measurable_pi_apply (t : ℝ)).comp hf) η hc h0
  let Q : ConfigurationPathLaw := μ.map V
  have hreal : Measurable (fun x : ConfigurationPath => fun t : ℝ => x t.toNNReal) :=
    Measurable.of_eval fun t => ContinuousMap.measurable_eval t.toNNReal
  refine ⟨Q, ?_, ?_, ?_⟩
  · exact (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  · apply (ae_map_iff hV.aemeasurable ?_).mpr (Eventually.of_forall hV0)
    exact measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const
  · intro J hJ
    have hres : Measurable (fun x : ℝ → Configuration => fun t : J => x t) :=
      Measurable.of_eval fun t => measurable_pi_apply (t : ℝ)
    change ((μ.map V).map (fun x : ConfigurationPath => fun t : ℝ => x t.toNNReal)).map
      (fun x : ℝ → Configuration => fun t : J => x t) =
        (μ.map f).map (fun x : ℝ → Configuration => fun t : J => x t)
    rw [Measure.map_map hres hreal, Measure.map_map (hres.comp hreal) hV,
      Measure.map_map hres hf]
    apply Measure.map_congr
    filter_upwards [hVe] with ω hω
    funext t
    simpa only [Function.comp_def, Real.coe_toNNReal t.val (hJ t.property).le] using hω t.val.toNNReal

 
theorem ContinuousVersion.congr_law {P R : ConfigurationLaw} {Q : ConfigurationPathLaw}
    {η : Configuration} (hQ : ContinuousVersion P Q η) (hPR : SameLawOn (Ioi 0) P R) :
    ContinuousVersion R Q η :=
  ⟨hQ.1, hQ.2.1, fun J hJ => (hQ.2.2 J hJ).trans (hPR J hJ)⟩

/-- Literal finite particle coordinates of the source drift shift. -/
theorem finiteSourceShift_finiteEntranceConfigurationPath
    {Ω : Type*} (I : Finset ℤ) (X : Particles Ω) (c : ℝ) (ω : Ω) (t : Time) :
    InfiniteDyson.finiteSourceShift c (finiteEntranceConfigurationPath I X ω) t =
      finiteParticleConfiguration I (fun i => X i t ω - c * (t : ℝ)) := by
  exact finiteSourceShift_ofTuple c (finiteEntranceConfigurationPath I X ω) t
    (fun k : Fin I.card => X (I.equivFin.symm k) t ω)
    (by simp only [finiteEntranceConfigurationPath, finiteParticleConfiguration, Real.toNNReal_coe])

/-- Shifting an actual finite solution preserves its a.e. path continuity in
the original sample space and original Brownian filtration. -/
theorem FiniteDysonSolution.ae_continuous_sourceShift
    {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} {F : Filtration Time m}
    {B X : Particles Ω} {β : ℝ} {I : Finset ℤ} {a : ℤ → ℝ}
    (hX : FiniteDysonSolution μ F B β I a X) (c : ℝ) :
    ∀ᵐ ω ∂μ, Continuous (fun t : Time =>
      InfiniteDyson.finiteSourceShift c (finiteEntranceConfigurationPath I X ω) t) := by
  filter_upwards [hX.2] with ω hω
  have hc : Continuous (fun t : Time => fun k : Fin I.card =>
      X (I.equivFin.symm k) t ω - c * (t : ℝ)) :=
    continuous_pi fun k => (hω.1 (I.equivFin.symm k) (I.equivFin.symm k).property).sub
      (continuous_const.mul NNReal.continuous_coe)
  have hf := (Configuration.continuous_ofTuple I.card).comp hc
  exact hf.congr (fun t => (finiteSourceShift_finiteEntranceConfigurationPath I X c ω t).symm)

/-- The shifted finite solution has exactly the original deterministic
initial configuration, with the full simultaneous SDE event at time zero. -/
theorem FiniteDysonSolution.ae_sourceShift_initial
    {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} {F : Filtration Time m}
    {B X : Particles Ω} {β : ℝ} {I : Finset ℤ} {a : ℤ → ℝ}
    (hX : FiniteDysonSolution μ F B β I a X) (hB : BrownianFamily μ F B)
    (η : Configuration) (hmass : η.mass = countingMeasure I a) (c : ℝ) :
    ∀ᵐ ω ∂μ, InfiniteDyson.finiteSourceShift c (finiteEntranceConfigurationPath I X ω) 0 = η := by
  filter_upwards [hX.2, ae_all_iff.mpr fun i : I =>
    (hB.1 i).1.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω hzero
  rw [show (0 : ℝ) = ((0 : Time) : ℝ) from rfl,
    finiteSourceShift_finiteEntranceConfigurationPath]
  apply Configuration.ext_mass
  rw [finiteParticleConfiguration_mass, hmass]
  apply Finset.sum_congr rfl
  intro i hi
  have hinit := (hω.2.2 i hi 0).2
  have he : X i 0 ω = a i := by simpa [hzero ⟨i, hi⟩] using hinit
  simp only [he, NNReal.coe_zero, mul_zero, sub_zero]

/-- A measurable actual continuous-path version of the shifted finite SDE,
with simultaneous equality at every nonnegative time and initial η everywhere. -/
theorem FiniteDysonSolution.exists_source_configurationPath_version
    {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} {F : Filtration Time m}
    {B X : Particles Ω} {β : ℝ} {I : Finset ℤ} {a : ℤ → ℝ}
    (hX : FiniteDysonSolution μ F B β I a X) (hB : BrownianFamily μ F B)
    (η : Configuration) (hmass : η.mass = countingMeasure I a) (c : ℝ) :
    ∃ V : Ω → ConfigurationPath, Measurable V ∧ (∀ ω, V ω 0 = η) ∧
      ∀ᵐ ω ∂μ, ∀ t : Time, V ω t =
        finiteParticleConfiguration I (fun i => X i t ω - c * (t : ℝ)) := by
  have hf := (InfiniteDyson.finiteSourceShift c).measurable.comp
    (measurable_finiteEntranceConfigurationPath hX.1)
  obtain ⟨V, hV, hV0, hVe⟩ := exists_measurable_configurationPath_version
    (fun t ω => InfiniteDyson.finiteSourceShift c (finiteEntranceConfigurationPath I X ω) t)
    (fun t => (measurable_pi_apply (t : ℝ)).comp hf) η
    (hX.ae_continuous_sourceShift c) (hX.ae_sourceShift_initial hB η hmass c)
  refine ⟨V, hV, hV0, ?_⟩
  filter_upwards [hVe] with ω hω t
  exact (hω t).trans (finiteSourceShift_finiteEntranceConfigurationPath I X c ω t)



theorem FiniteDysonSolution.exists_continuousVersion_source_map
    {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration Time m} {B X : Particles Ω} {β : ℝ} {I : Finset ℤ} {a : ℤ → ℝ}
    (hX : FiniteDysonSolution μ F B β I a X) (hB : BrownianFamily μ F B)
    (η : Configuration) (hmass : η.mass = countingMeasure I a) (c : ℝ) :
    ∃ Q : ConfigurationPathLaw,
      ContinuousVersion ((μ.map (finiteEntranceConfigurationPath I X)).map
        (InfiniteDyson.finiteSourceShift c)) Q η := by
  have hf := measurable_finiteEntranceConfigurationPath hX.1
  have hs := (InfiniteDyson.finiteSourceShift c).measurable
  simpa only [Measure.map_map hs hf] using exists_continuousVersion_of_ae_continuous_map
    ((InfiniteDyson.finiteSourceShift c) ∘ finiteEntranceConfigurationPath I X) (hs.comp hf) η
    (hX.ae_continuous_sourceShift c) (hX.ae_sourceShift_initial hB η hmass c)



theorem Determinantal.exists_continuousVersion_finite_source
    {b : ℝ} (v : ExtendedInitial b) (η : Configuration) (hNat : NaturalData η v)
    (hfin : IsFiniteMeasure η.mass) (hsimple : η.Simple)
    (u : ExtendedInitial b) (r : ℝ) (hu : u.IsEmbedding η.mass r)
    {P : ConfigurationLaw} (hP : Determinantal u.times P (extendedKernel u)) :
    ∃ Q : ConfigurationPathLaw, ContinuousVersion P Q η := by
  let : IsFiniteMeasure η.mass := hfin
  obtain ⟨n, hn⟩ := η.exists_hasCardinality_of_isFiniteMeasure
  obtain ⟨I, a, ha, hmass⟩ := η.exists_ordered_countingMeasure_of_hasCardinality hsimple hn
  let μ := CountableBrownianBasis.productMeasure scalarWienerLaw
  let F := CountableBrownianBasis.jointFiltration
  have hD : BrownianFamily μ F CountableBrownianBasis.coordinate :=
    scalarWienerLaw_countableBrownianFamily
  obtain ⟨X, hX, _⟩ := exists_finite_strong_dyson hD I 2 (by norm_num) a ha
  have hLaw := finiteSimpleDysonLaw_map_of_solution hD ha hmass hX
  have hdet := hLaw.determinantal_of_factorialSlices finiteGaussianFactorialSliceInput v η hNat
  have hshift := hdet.finiteSourceShift v hNat.2.2.1.2.2 r
  let e := I.orderIsoOfFin rfl
  have hm : η.mass = ∑ j : Fin I.card, Measure.dirac (a (e j)) :=
    hmass.trans (configuration_ofTuple_mass_of_orderIso e a).symm
  have htimes : u.times = (v.withScalars r 0 (by positivity)).times := by
    simp only [ExtendedInitial.times, hu.2.2, ExtendedInitial.gamma2_withScalars]
  have hdetu : Determinantal u.times
      ((μ.map (finiteEntranceConfigurationPath I X)).map
        (InfiniteDyson.finiteSourceShift (r - v.gamma1))) (extendedKernel u) := by
    rw [htimes, extendedKernel_eq_of_finite_embedding v η hNat (fun i => a (e i)) hm u r hu]
    exact hshift
  obtain ⟨Q, hQ⟩ := hX.exists_continuousVersion_source_map hD η hmass (r - v.gamma1)
  have htimes0 : u.times = Ioi 0 := by
    ext t
    simp [ExtendedInitial.times, hu.2.2]
  have hsame := hdetu.sameLawOn hP
  rw [htimes0] at hsame
  exact ⟨Q, hQ.congr_law hsame⟩

/-- Finite source data admit a natural baseline on the same cutoff, with the
same roots and the exact finite reciprocal value. -/
theorem ExtendedInitial.exists_naturalData_of_finite_source
    {b : ℝ} (u : ExtendedInitial b) (hb : 0 < b) (η : Configuration)
    (hfin : IsFiniteMeasure η.mass) (r : ℝ) (hu : u.IsEmbedding η.mass r) :
    ∃ v : ExtendedInitial b, NaturalData η v := by
  let : IsFiniteMeasure η.mass := hfin
  obtain ⟨hp, hn⟩ := u.eventually_zero_of_rootMeasure_univ_lt_top (by
    rw [hu.1]
    exact measure_lt_top η.mass univ)
  have hroot : u.rootConfiguration = η := by
    apply Configuration.ext_mass
    rw [ExtendedInitial.rootConfiguration_mass, hu.1]
  let p := (∑' j, u.posTail.value j) - ∑' j, u.negTail.value j
  have hNat : NaturalData u.rootConfiguration (u.withScalars p 0 (le_refl 0)) := by
    refine ⟨u.rootConfiguration_cutoff hb, u.squareTail_rootConfiguration_lt_top hb,
      ⟨rfl, rfl, u.gamma2_withScalars p 0 _⟩, ?_⟩
    exact u.tendsto_reciprocalPartial_rootConfiguration hb hp hn
  exact ⟨u.withScalars p 0 (le_refl 0), hroot ▸ hNat⟩

/-- An arbitrary finite simple prescribed-r source embedding has an actual
continuous configuration-path version with deterministic initial η. No natural
baseline, SDE, transition-law, or completed-filtration premise is left. -/
theorem Determinantal.exists_continuousVersion_of_finite_simple_embedding
    {b : ℝ} (hb : 0 < b) (u : ExtendedInitial b) (η : Configuration)
    (hfin : IsFiniteMeasure η.mass) (hsimple : η.Simple) (r : ℝ)
    (hu : u.IsEmbedding η.mass r)
    {P : ConfigurationLaw} (hP : Determinantal u.times P (extendedKernel u)) :
    ∃ Q : ConfigurationPathLaw, ContinuousVersion P Q η := by
  obtain ⟨v, hNat⟩ := u.exists_naturalData_of_finite_source hb η hfin r hu
  exact hP.exists_continuousVersion_finite_source v η hNat hfin hsimple u r hu



theorem TheoremAConstruction.exists_continuousVersion_of_finite_simple_embedding
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi)
    {b : ℝ} (hb : 0 < b) (u : ExtendedInitial b) (η : Configuration)
    (hfin : IsFiniteMeasure η.mass) (hsimple : η.Simple) (r : ℝ)
    (hu : u.IsEmbedding η.mass r) :
    ∃ Q : ConfigurationPathLaw, ContinuousVersion (Xi b u) Q η :=
  ((hXi b hb u).1).exists_continuousVersion_of_finite_simple_embedding hb u η hfin hsimple r hu

end InfiniteDyson
