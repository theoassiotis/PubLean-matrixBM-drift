module

public import InfiniteDyson.FiniteIncrementSubdeterminantExpansion

/-! The tuple increment expansion transported to finite determinantal laws. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open InterlacingDiffusions
open scoped NNReal ENNReal BigOperators Topology Classical CompactlySupported
namespace InfiniteDyson

/-- The same exact expansion for any finite source determinantal law. At
time zero the initial statistic is explicitly that of η, since a law specified
only on positive times does not fix its zero coordinate. -/
theorem Determinantal.integral_increment_pow_eq_source_subdeterminants
    {Ω' Ψ : Type*} [mΩ' : MeasurableSpace Ω'] [mΨ : MeasurableSpace Ψ]
    {Q : Measure Ω'} {R : Measure Ψ}
    {F' : Filtration Time mΩ'} {H : Filtration Time mΨ}
    {B : Particles Ω'} {W : Particles Ψ}
    {I : Finset ℤ} {a : ℤ → ℝ} {n : ℕ}
    (hB : BrownianFamily Q F' B) (hW : BrownianFamily R H W)
    (e : Fin n ≃o I) (ha : StrictMonoOn a (↑I : Set ℤ))
    {b : ℝ} (v : ExtendedInitial b) (η : Configuration) (hNat : NaturalData η v)
    (hmass : η.mass = countingMeasure I a)
    (u : ExtendedInitial b) (r : ℝ) (hu : u.IsEmbedding η.mass r)
    {P : ConfigurationLaw} (hP : Determinantal u.times P (extendedKernel u))
    (hi : ∀ i, 0 < u.rootMeasure {a (e i)})
    (ℓ κ : Fin n → ℤ) (hℓ : Injective ℓ) (hκ : Injective κ)
    (s t T : Time) (hst : s < t) (hle : t ≤ T)
    (φ : C_c(ℝ, ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (hφM : ∀ z, ‖φ z‖ ≤ M) (q : ℕ) :
    (↑(∫ x, (vagueTest φ (x t) -
      if s = 0 then vagueTest φ η else vagueTest φ (x s)) ^ q ∂P) : ℂ) =
      ∑ f : Fin q → Fin n, ∫ p : Ω' × Ψ,
        finiteIncrementTupleWeight (fun z => (φ z : ℂ)) s t f (fun j u => a (e j) + B (ℓ j) u p.1) *
          (Matrix.of (fun i j : {j : Fin n // j ∈ finiteIncrementSelectedSet f} =>
            sourceRootInterpolation u (a (e i)) (hi i)
              (((a (e j) + B (ℓ j) T p.1 : ℝ) : ℂ) + Complex.I * (W (κ j) T p.2 : ℂ)))).det ∂Q.prod R := by
  let μ := CountableBrownianBasis.productMeasure scalarWienerLaw
  let F := CountableBrownianBasis.jointFiltration
  have hD : BrownianFamily μ F CountableBrownianBasis.coordinate :=
    scalarWienerLaw_countableBrownianFamily
  obtain ⟨X, hX, _⟩ := exists_finite_strong_dyson hD I 2 (by norm_num) a ha
  have ha' : StrictMono (fun i => a (e i)) :=
    fun i j hij => ha (e i).property (e j).property (e.strictMono hij)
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
  let τ : Fin 2 → ℝ := ![if s = 0 then (t : ℝ) else (s : ℝ), (t : ℝ)]
  let G : (Fin 2 → Configuration) → ℂ := fun y =>
    ((vagueTest φ (y 1) - if s = 0 then vagueTest φ η else vagueTest φ (y 0)) ^ q : ℝ)
  have hG : Measurable G := by
    have h1 : Measurable (fun y : Fin 2 → Configuration => vagueTest φ (y 1)) :=
      (continuous_vagueTest φ).measurable.comp (measurable_pi_apply (1 : Fin 2))
    have h0 : Measurable (fun y : Fin 2 → Configuration => vagueTest φ (y 0)) :=
      (continuous_vagueTest φ).measurable.comp (measurable_pi_apply (0 : Fin 2))
    by_cases hs : s = 0
    · simpa only [G, hs, ite_true, Function.comp_def] using
        Complex.continuous_ofReal.measurable.comp ((h1.sub_const (vagueTest φ η)).pow_const q)
    · simpa only [G, hs, ite_false, Function.comp_def, Pi.sub_apply] using
        Complex.continuous_ofReal.measurable.comp ((h1.sub h0).pow_const q)
  have htu : ∀ k, τ k ∈ u.times := by
    intro k
    have htpos : 0 < (t : ℝ) := by exact_mod_cast lt_of_le_of_lt (show (0 : Time) ≤ s from zero_le) hst
    have hspos : s ≠ 0 → 0 < (s : ℝ) := fun hs => by exact_mod_cast pos_iff_ne_zero.mpr hs
    fin_cases k <;> dsimp only [τ]
    all_goals simp only [ExtendedInitial.times, hu.2.2, zero_mul, Set.mem_ofPred_eq]
    · split_ifs with hs <;> exact ⟨by first | exact htpos | exact hspos hs, by norm_num⟩
    · exact ⟨htpos, by norm_num⟩
  have hgrid := heq.integral_configuration_grid τ htu G hG
  have hres : Measurable (fun x : ℝ → Configuration => fun k : Fin 2 => x (τ k)) :=
    Measurable.of_eval fun k => measurable_pi_apply (τ k)
  have hg : Measurable (fun x : ℝ → Configuration => G (fun k => x (τ k))) := by
    simpa only [Function.comp_def] using hG.comp hres
  have hsmap := integral_map (μ := μ.map f)
    (InfiniteDyson.finiteSourceShift (r - v.gamma1)).measurable.aemeasurable hg.aestronglyMeasurable
  have hfmap := integral_map (μ := μ) hf.aemeasurable
    (hg.comp (InfiniteDyson.finiteSourceShift (r - v.gamma1)).measurable).aestronglyMeasurable
  simp only [Function.comp_def] at hfmap
  have hη : η = Configuration.ofTuple (fun i => a (e i)) := Configuration.ext_mass hm
  have hzero : ∀ᵐ ω ∂μ, ∀ i : Fin n, X (e i) 0 ω = a (e i) := by
    filter_upwards [hX.ae_finiteChamberProcess_initial hD e,
      hX.ae_finiteChamberProcess_val e] with ω hω hval
    intro i
    have hh := congrArg (fun z : StrictY n => z.val i) hω
    simpa only [hval 0, strictDysonState_val ha'] using hh
  have hleft : (↑(∫ x, (vagueTest φ (x t) -
      if s = 0 then vagueTest φ η else vagueTest φ (x s)) ^ q ∂P) : ℂ) =
      (↑(∫ ω, (∑ i, (φ (X (e i) t ω - (r - v.gamma1) * (t : ℝ)) -
        φ (X (e i) s ω - (r - v.gamma1) * (s : ℝ)))) ^ q ∂μ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    have hobs : (fun x : ℝ → Configuration =>
        (((vagueTest φ (x t) - if s = 0 then vagueTest φ η else vagueTest φ (x s)) ^ q : ℝ) : ℂ)) =
        (fun x => G (fun k => x (τ k))) := by
      funext x
      by_cases hs : s = 0 <;> simp [G, τ, hs]
    rw [hobs, ← hgrid, hsmap, hfmap]
    apply integral_congr_ae
    filter_upwards [hzero] with ω hω
    have hshift (d : Time) : InfiniteDyson.finiteSourceShift (r - v.gamma1) (f ω) d =
        Configuration.ofTuple (fun i => X (e i) d ω - (r - v.gamma1) * (d : ℝ)) :=
      finiteSourceShift_ofTuple _ (f ω) d _ (by simp only [f, Real.toNNReal_coe])
    by_cases hs : s = 0
    · simp only [G, τ, Matrix.cons_val_zero, Matrix.cons_val_one, hs, ite_true, hshift t, hη,
        vagueTest, Configuration.integral_ofTuple, Finset.sum_sub_distrib,
        NNReal.coe_zero, mul_zero, sub_zero, hω]
    · simp only [G, τ, Matrix.cons_val_zero, Matrix.cons_val_one, hs, ite_false,
        hshift s, hshift t, vagueTest, Configuration.integral_ofTuple, Finset.sum_sub_distrib]
  exact hleft.trans (hX.integral_increment_pow_eq_source_subdeterminants hD hB hW e ha'
    v η hNat hmass u r hu hi ℓ κ hℓ hκ s t T hst hle φ φ.continuous.measurable M hM hφM q)

/-- The exact finite increment expansion for an A(i) family. The deterministic
initial statistic is used at s=0, and the actual family coordinates at positive
times. -/
theorem TheoremAConstruction.integral_increment_pow_eq_source_subdeterminants
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi)
    {Ω' Ψ : Type*} [mΩ' : MeasurableSpace Ω'] [mΨ : MeasurableSpace Ψ]
    {Q : Measure Ω'} {R : Measure Ψ}
    {F' : Filtration Time mΩ'} {H : Filtration Time mΨ}
    {B : Particles Ω'} {W : Particles Ψ}
    {I : Finset ℤ} {a : ℤ → ℝ} {n : ℕ}
    (hB : BrownianFamily Q F' B) (hW : BrownianFamily R H W)
    (e : Fin n ≃o I) (ha : StrictMonoOn a (↑I : Set ℤ))
    {b : ℝ} (v : ExtendedInitial b) (η : Configuration) (hNat : NaturalData η v)
    (hmass : η.mass = countingMeasure I a)
    (u : ExtendedInitial b) (r : ℝ) (hu : u.IsEmbedding η.mass r)
    (hi : ∀ i, 0 < u.rootMeasure {a (e i)})
    (ℓ κ : Fin n → ℤ) (hℓ : Injective ℓ) (hκ : Injective κ)
    (s t T : Time) (hst : s < t) (hle : t ≤ T)
    (φ : C_c(ℝ, ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (hφM : ∀ z, ‖φ z‖ ≤ M) (q : ℕ) :
    (↑(∫ x, (vagueTest φ (x t) -
      if s = 0 then vagueTest φ η else vagueTest φ (x s)) ^ q ∂Xi b u) : ℂ) =
      ∑ f : Fin q → Fin n, ∫ p : Ω' × Ψ,
        finiteIncrementTupleWeight (fun z => (φ z : ℂ)) s t f (fun j u => a (e j) + B (ℓ j) u p.1) *
          (Matrix.of (fun i j : {j : Fin n // j ∈ finiteIncrementSelectedSet f} =>
            sourceRootInterpolation u (a (e i)) (hi i)
              (((a (e j) + B (ℓ j) T p.1 : ℝ) : ℂ) + Complex.I * (W (κ j) T p.2 : ℂ)))).det ∂Q.prod R := by
  exact ((hXi b hNat.1.1 u).1).integral_increment_pow_eq_source_subdeterminants hB hW e ha
    v η hNat hmass u r hu hi ℓ κ hℓ hκ s t T hst hle φ M hM hφM q

end InfiniteDyson
