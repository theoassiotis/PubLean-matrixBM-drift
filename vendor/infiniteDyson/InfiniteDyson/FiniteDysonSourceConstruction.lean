module

public import InfiniteDyson.FiniteDysonConstruction
public import InfiniteDyson.FiniteDysonSourceAffineLaw

/-! The finite full-source representation for the constructed determinantal
family. The finite identification premise is discharged by the checked
Gaussian factorial-slice construction. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open InterlacingDiffusions
open scoped NNReal ENNReal BigOperators Topology
namespace InfiniteDyson

/-- Equality of finite-dimensional laws transports every complex Borel grid test. -/
theorem SameLawOn.integral_configuration_grid {S : Set ℝ} {P Q : ConfigurationLaw}
    (h : SameLawOn S P Q) {m : ℕ} (t : Fin m → ℝ) (ht : ∀ k, t k ∈ S)
    (G : (Fin m → Configuration) → ℂ) (hG : Measurable G) :
    (∫ x, G (fun k => x (t k)) ∂P) = ∫ x, G (fun k => x (t k)) ∂Q := by
  classical
  let J : Finset ℝ := Finset.univ.image t
  let e : Fin m → J := fun k => ⟨t k, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩
  let H : (J → Configuration) → ℂ := fun x => G (fun k => x (e k))
  have hH : Measurable H := hG.comp (Measurable.of_eval fun k => measurable_pi_apply (e k))
  have heq := h J (by
    intro s hs
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs
    exact ht k)
  have hres : Measurable (fun x : ℝ → Configuration => fun j : J => x j) :=
    Measurable.of_eval fun j => measurable_pi_apply (j : ℝ)
  have hP := integral_map (μ := P) hres.aemeasurable hH.aestronglyMeasurable
  have hQ := integral_map (μ := Q) hres.aemeasurable hH.aestronglyMeasurable
  change (∫ x, H x ∂marginals J P) = _ at hP
  change (∫ x, H x ∂marginals J Q) = _ at hQ
  exact hP.symm.trans ((congrArg (fun μ => ∫ x, H x ∂μ) heq).trans hQ)



theorem exists_finiteSource_pushLaw {n : ℕ} {b : ℝ}
    (v : ExtendedInitial b) (η : Configuration) (hNat : NaturalData η v)
    (hSimple : η.Simple) (a : Fin n → ℝ) (hmass : η.mass = ∑ j, Measure.dirac (a j))
    (u : ExtendedInitial b) (r : ℝ) (hu : u.IsEmbedding η.mass r) :
    ∃ P Q : ConfigurationLaw, FiniteDysonLaw η P ∧ Determinantal u.times Q (extendedKernel u) ∧
      PushLaw P id (fun t y => y - (r - v.gamma1) * t) Q u.times :=
  exists_finiteSource_pushLaw_of_simple_input simpleFiniteNaturalDysonKernelInput
    v η hNat hSimple a hmass u r hu



theorem TheoremAConstruction.finiteSourcePushLaw {Xi : DysonFamily}
    (hXi : TheoremAConstruction Xi) {n : ℕ} {b : ℝ}
    (v : ExtendedInitial b) (η : Configuration) (hNat : NaturalData η v)
    (hSimple : η.Simple) (a : Fin n → ℝ) (hmass : η.mass = ∑ j, Measure.dirac (a j))
    (u : ExtendedInitial b) (r : ℝ) (hu : u.IsEmbedding η.mass r) :
    ∃ P : ConfigurationLaw, FiniteDysonLaw η P ∧
      PushLaw P id (fun t y => y - (r - v.gamma1) * t) (Xi b u) u.times := by
  obtain ⟨P, Q, hP, hQ, f, hf, hmassf, hPQ⟩ :=
    exists_finiteSource_pushLaw v η hNat hSimple a hmass u r hu
  refine ⟨P, hP, f, hf, hmassf, ?_⟩
  intro J hJ
  exact (hPQ J hJ).trans ((hXi b hNat.1.1 u).2.1 Q hQ J hJ)

/-- Shifting a tuple configuration agrees exactly with shifting its entries. -/
theorem finiteSourceShift_ofTuple (c : ℝ) (x : ℝ → Configuration)
    {n : ℕ} (t : ℝ) (a : Fin n → ℝ) (ha : x t = Configuration.ofTuple a) :
    finiteSourceShift c x t = Configuration.ofTuple (fun i => a i - c * t) := by
  apply Configuration.ext_mass
  rw [finiteSourceShift_mass, ha]
  simp only [Configuration.ofTuple]
  rw [Measure.map_finset_sum']
  · simp only [Measure.map_dirac]
  · exact (measurable_id.sub_const _).aemeasurable




theorem Determinantal.integral_grid_eq_source_brownian_of_solution
    {μ : Measure (ℤ → C(Time, ℝ))} [IsProbabilityMeasure μ]
    {F : Filtration Time (inferInstance : MeasurableSpace (ℤ → C(Time, ℝ)))}
    {X : Particles (ℤ → C(Time, ℝ))} {I : Finset ℤ} {a : ℤ → ℝ} {n : ℕ}
    (hX : FiniteDysonSolution μ F (fun i t ω => ω i t) 2 I a X)
    (hD : BrownianFamily μ F (fun i t ω => ω i t))
    (e : Fin n ≃o I) (ha : StrictMonoOn a (↑I : Set ℤ))
    {Ω Ψ : Type*} [mΩ : MeasurableSpace Ω] [mΨ : MeasurableSpace Ψ]
    {Q : Measure Ω} {R : Measure Ψ} {H : Filtration Time mΩ} {L : Filtration Time mΨ}
    {B : Particles Ω} {W : Particles Ψ}
    (hB : BrownianFamily Q H B) (hW : BrownianFamily R L W)
    {b : ℝ} (v : ExtendedInitial b) (η : Configuration) (hNat : NaturalData η v)
    (hmass : η.mass = countingMeasure I a)
    (u : ExtendedInitial b) (r : ℝ) (hu : u.IsEmbedding η.mass r)
    {P : ConfigurationLaw} (hP : Determinantal u.times P (extendedKernel u))
    (hi : ∀ i, 0 < u.rootMeasure {a (e i)})
    (ℓ ι : Fin n → ℤ) (hℓ : Injective ℓ) (hι : Injective ι)
    {m : ℕ} (t : Fin m → Time) (ht : StrictMono t) (hpos : ∀ k, 0 < t k)
    (T : Time) (hT : 0 < T) (hle : ∀ k, t k ≤ T)
    (G : (Fin m → Configuration) → ℂ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ y, ‖G y‖ ≤ C) :
    (∫ x, G (fun k => x (t k)) ∂P) =
      ∫ p : Ω × Ψ,
        G (fun k => Configuration.ofTuple (fun i => a (e i) + B (ℓ i) (t k) p.1)) *
          (Matrix.of (fun i j : Fin n => sourceRootInterpolation u (a (e i)) (hi i)
            (((a (e j) + B (ℓ j) T p.1 : ℝ) : ℂ) + Complex.I * (W (ι j) T p.2 : ℂ)))).det
        ∂Q.prod R := by
  let f : (ℤ → C(Time, ℝ)) → ℝ → Configuration := fun ω s =>
    Configuration.ofTuple (fun i => X (e i) s.toNNReal ω)
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro s
    apply (Configuration.continuous_ofTuple n).measurable.comp
    exact Measurable.of_eval fun i =>
      (hX.1 (e i) (e i).property s.toNNReal).mono (F.le _) le_rfl
  have hfc : ∀ᵐ ω ∂μ, ∀ s : Time, (f ω s).mass = countingMeasure I (fun i => X i s ω) :=
    Eventually.of_forall fun ω s => by
      simpa only [f, Real.toNNReal_coe] using
        configuration_ofTuple_mass_of_orderIso e (fun i => X i s ω)
  have hs : η.Simple := η.simple_of_ordered_countingMeasure I a ha hmass
  have hLaw : FiniteSimpleDysonLaw η (μ.map f) :=
    ⟨(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance,
      hs, I, a, ha, hmass, μ, inferInstance, F, X, f, hD, hX, hf, hfc, fun _ _ => rfl⟩
  have hdet := hLaw.determinantal_of_factorialSlices finiteGaussianFactorialSliceInput v η hNat
  have hshift := hdet.finiteSourceShift v hNat.2.2.1.2.2 r
  have hm : η.mass = ∑ j, Measure.dirac (a (e j)) :=
    hmass.trans (configuration_ofTuple_mass_of_orderIso e a).symm
  have htimes : u.times = (v.withScalars r 0 (by positivity)).times := by
    simp only [ExtendedInitial.times, hu.2.2, ExtendedInitial.gamma2_withScalars]
  have hdetu : Determinantal u.times ((μ.map f).map (InfiniteDyson.finiteSourceShift (r - v.gamma1)))
      (extendedKernel u) := by
    rw [htimes, extendedKernel_eq_of_finite_embedding v η hNat (fun i => a (e i)) hm u r hu]
    exact hshift
  have heq := hdetu.sameLawOn hP
  have htu (k) : (t k : ℝ) ∈ u.times := by
    simpa only [ExtendedInitial.times, hu.2.2, zero_mul, Set.mem_ofPred_eq] using
      (show 0 < (t k : ℝ) ∧ (0 : ℝ) < 1 from ⟨by exact_mod_cast hpos k, by norm_num⟩)
  have hgrid := heq.integral_configuration_grid (fun k => (t k : ℝ)) htu G hG
  have hg : Measurable (fun x : ℝ → Configuration => G (fun k => x (t k))) :=
    hG.comp (Measurable.of_eval fun k => measurable_pi_apply (t k : ℝ))
  have hsmap := integral_map (μ := μ.map f) (InfiniteDyson.finiteSourceShift (r - v.gamma1)).measurable.aemeasurable
    hg.aestronglyMeasurable
  have hfmap := integral_map (μ := μ) hf.aemeasurable
    (hg.comp (InfiniteDyson.finiteSourceShift (r - v.gamma1)).measurable).aestronglyMeasurable
  simp only [Function.comp_def] at hfmap
  have hleft : (∫ x, G (fun k => x (t k)) ∂P) =
      ∫ ω, G (fun k => Configuration.ofTuple
        (fun i => X (e i) (t k) ω - (r - v.gamma1) * (t k : ℝ))) ∂μ := by
    rw [← hgrid, hsmap, hfmap]
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => congrArg G (funext fun k =>
      finiteSourceShift_ofTuple _ (f ω) (t k) _ (by simp only [f, Real.toNNReal_coe]))
  rw [hleft]
  exact hX.integral_configuration_grid_eq_source_brownian_complex hD hB hW e
    (fun i j hij => ha (e i).property (e j).property (e.strictMono hij))
    v η hNat hmass u r hu hi ℓ ι hℓ hι t ht hpos T hT hle G hG C hC

/-- The finite source Theorem 4.5 formula for any determinantal law with the
exact source kernel. Finite strong existence is proved internally; no SDE,
transition, integrability, or kernel-identification premise remains. -/
theorem Determinantal.integral_grid_eq_source_brownian
    {I : Finset ℤ} {a : ℤ → ℝ} {n : ℕ}
    (e : Fin n ≃o I) (ha : StrictMonoOn a (↑I : Set ℤ))
    {Ω Ψ : Type*} [mΩ : MeasurableSpace Ω] [mΨ : MeasurableSpace Ψ]
    {Q : Measure Ω} {R : Measure Ψ} {H : Filtration Time mΩ} {L : Filtration Time mΨ}
    {B : Particles Ω} {W : Particles Ψ}
    (hB : BrownianFamily Q H B) (hW : BrownianFamily R L W)
    {b : ℝ} (v : ExtendedInitial b) (η : Configuration) (hNat : NaturalData η v)
    (hmass : η.mass = countingMeasure I a)
    (u : ExtendedInitial b) (r : ℝ) (hu : u.IsEmbedding η.mass r)
    {P : ConfigurationLaw} (hP : Determinantal u.times P (extendedKernel u))
    (hi : ∀ i, 0 < u.rootMeasure {a (e i)})
    (ℓ ι : Fin n → ℤ) (hℓ : Injective ℓ) (hι : Injective ι)
    {m : ℕ} (t : Fin m → Time) (ht : StrictMono t) (hpos : ∀ k, 0 < t k)
    (T : Time) (hT : 0 < T) (hle : ∀ k, t k ≤ T)
    (G : (Fin m → Configuration) → ℂ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ y, ‖G y‖ ≤ C) :
    (∫ x, G (fun k => x (t k)) ∂P) =
      ∫ p : Ω × Ψ,
        G (fun k => Configuration.ofTuple (fun i => a (e i) + B (ℓ i) (t k) p.1)) *
          (Matrix.of (fun i j : Fin n => sourceRootInterpolation u (a (e i)) (hi i)
            (((a (e j) + B (ℓ j) T p.1 : ℝ) : ℂ) + Complex.I * (W (ι j) T p.2 : ℂ)))).det
        ∂Q.prod R := by
  let μ := CountableBrownianBasis.productMeasure scalarWienerLaw
  let F := CountableBrownianBasis.jointFiltration
  have hD : BrownianFamily μ F CountableBrownianBasis.coordinate :=
    scalarWienerLaw_countableBrownianFamily
  obtain ⟨X, hX, _⟩ := exists_finite_strong_dyson hD I 2 (by norm_num) a ha
  exact hP.integral_grid_eq_source_brownian_of_solution hX hD e ha hB hW
    v η hNat hmass u r hu hi ℓ ι hℓ hι t ht hpos T hT hle G hG C hC



theorem TheoremAConstruction.integral_grid_eq_source_brownian
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi)
    {I : Finset ℤ} {a : ℤ → ℝ} {n : ℕ}
    (e : Fin n ≃o I) (ha : StrictMonoOn a (↑I : Set ℤ))
    {Ω Ψ : Type*} [mΩ : MeasurableSpace Ω] [mΨ : MeasurableSpace Ψ]
    {Q : Measure Ω} {R : Measure Ψ} {H : Filtration Time mΩ} {L : Filtration Time mΨ}
    {B : Particles Ω} {W : Particles Ψ}
    (hB : BrownianFamily Q H B) (hW : BrownianFamily R L W)
    {b : ℝ} (v : ExtendedInitial b) (η : Configuration) (hNat : NaturalData η v)
    (hmass : η.mass = countingMeasure I a)
    (u : ExtendedInitial b) (r : ℝ) (hu : u.IsEmbedding η.mass r)
    (hi : ∀ i, 0 < u.rootMeasure {a (e i)})
    (ℓ ι : Fin n → ℤ) (hℓ : Injective ℓ) (hι : Injective ι)
    {m : ℕ} (t : Fin m → Time) (ht : StrictMono t) (hpos : ∀ k, 0 < t k)
    (T : Time) (hT : 0 < T) (hle : ∀ k, t k ≤ T)
    (G : (Fin m → Configuration) → ℂ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ y, ‖G y‖ ≤ C) :
    (∫ x, G (fun k => x (t k)) ∂Xi b u) =
      ∫ p : Ω × Ψ,
        G (fun k => Configuration.ofTuple (fun i => a (e i) + B (ℓ i) (t k) p.1)) *
          (Matrix.of (fun i j : Fin n => sourceRootInterpolation u (a (e i)) (hi i)
            (((a (e j) + B (ℓ j) T p.1 : ℝ) : ℂ) + Complex.I * (W (ι j) T p.2 : ℂ)))).det
        ∂Q.prod R := by
  exact ((hXi b hNat.1.1 u).1).integral_grid_eq_source_brownian e ha hB hW
    v η hNat hmass u r hu hi ℓ ι hℓ hι t ht hpos T hT hle G hG C hC

end InfiniteDyson
