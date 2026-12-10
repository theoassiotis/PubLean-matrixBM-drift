module

public import InfiniteDyson.FiniteSourceInterpolation
public import InfiniteDyson.FiniteDysonCylinderHorizon
public import InfiniteDyson.FiniteDysonGaussianTransition

/-! The finite full-source complex Brownian representation of Theorem 4.5.
The reciprocal parameter is `r`; its common drift relative to natural finite
data is exactly `-(r-p_b(η))`. All path tests below see unordered configurations. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open InterlacingDiffusions
open scoped NNReal ENNReal BigOperators Topology

namespace InfiniteDyson

/-- Borel tests of unordered configuration rows pull back to Borel labelled
row tests. -/
theorem measurable_configurationGridObservable {m n : ℕ}
    (G : (Fin m → Configuration) → ℝ) (hG : Measurable G) :
    Measurable (fun y : Fin m → Fin n → ℝ => G (fun k => Configuration.ofTuple (y k))) :=
  hG.comp (Measurable.of_eval fun k =>
    (Configuration.continuous_ofTuple n).measurable.comp (measurable_pi_apply k))

/-- The actual full source determinant at complex Brownian endpoints equals
the exponential times polynomial determinant used in the Gaussian proof. -/
theorem det_sourceRootInterpolation_complex_endpoint {n : ℕ} {b : ℝ}
    (v : ExtendedInitial b) (η : Configuration) (hNat : NaturalData η v)
    (a : Fin n → ℝ) (hmass : η.mass = ∑ j, Measure.dirac (a j))
    (u : ExtendedInitial b) (r : ℝ) (hu : u.IsEmbedding η.mass r)
    (hi : ∀ i, 0 < u.rootMeasure {a i}) (z y : Fin n → ℝ) :
    (Matrix.of (fun i j : Fin n => sourceRootInterpolation u (a i) (hi i)
      ((z j : ℂ) + Complex.I * (y j : ℂ)))).det =
      finiteComplexGaussianDriftWeight a (r - v.gamma1) z y *
        finiteComplexLagrangeDeterminant (fun i => (a i : ℂ)) (fun j => (z j : ℂ)) y := by
  have h := det_sourceRootInterpolation_of_naturalData v η hNat a hmass u r hu hi
    (fun j => (z j : ℂ) + Complex.I * (y j : ℂ))
  have he : (∑ j, (((z j : ℂ) + Complex.I * (y j : ℂ)) - (a j : ℂ))) =
      ∑ j, (((z j - a j : ℝ) : ℂ) + Complex.I * (y j : ℂ)) := by
    apply Finset.sum_congr rfl
    intro j hj
    push_cast
    ring
  simpa only [he, finiteComplexGaussianDriftWeight, finiteComplexLagrangeDeterminant] using h

/-- Theorem 4.5 for a finite ordered Dyson law with its actual Gaussian
transitions, at any positive terminal horizon containing the observation grid.
The determinant contains Definition 4.3's full source interpolation factors. -/
theorem HasGaussianDysonTransitions.integral_configuration_grid_eq_source_brownian
    {Ω Ω' Ψ : Type*} {mΩ : MeasurableSpace Ω}
    [mΩ' : MeasurableSpace Ω'] [mΨ : MeasurableSpace Ψ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} {R : Measure Ψ}
    {F : Filtration Time mΩ} {F' : Filtration Time mΩ'} {H : Filtration Time mΨ}
    {B : Particles Ω'} {W : Particles Ψ} {n : ℕ} {Y : Time → Ω → StrictY n}
    (hY : Adapted F Y) (hK : HasGaussianDysonTransitions P F Y)
    (hB : BrownianFamily Q F' B) (hW : BrownianFamily R H W)
    (x : StrictY n) (h0 : ∀ᵐ ω ∂P, Y 0 ω = x)
    {b : ℝ} (v : ExtendedInitial b) (η : Configuration) (hNat : NaturalData η v)
    (hmass : η.mass = ∑ j, Measure.dirac (x.val j))
    (u : ExtendedInitial b) (r : ℝ) (hu : u.IsEmbedding η.mass r)
    (hi : ∀ i, 0 < u.rootMeasure {x.val i})
    (ℓ ι : Fin n → ℤ) (hℓ : Injective ℓ) (hι : Injective ι)
    {m : ℕ} (t : Fin m → Time) (ht : StrictMono t) (hpos : ∀ k, 0 < t k)
    (T : Time) (hT : 0 < T) (hle : ∀ k, t k ≤ T)
    (G : (Fin m → Configuration) → ℝ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ y, ‖G y‖ ≤ C) :
    (↑(∫ ω, G (fun k => Configuration.ofTuple
      (fun i => (Y (t k) ω).val i - (r - v.gamma1) * (t k : ℝ))) ∂P) : ℂ) =
      ∫ p : Ω' × Ψ,
        (G (fun k => Configuration.ofTuple (fun i => x.val i + B (ℓ i) (t k) p.1)) : ℂ) *
          (Matrix.of (fun i j : Fin n => sourceRootInterpolation u (x.val i) (hi i)
            (((x.val j + B (ℓ j) T p.1 : ℝ) : ℂ) + Complex.I * (W (ι j) T p.2 : ℂ)))).det
        ∂Q.prod R := by
  have hobs := measurable_configurationGridObservable (n := n) G hG
  have hsym := configurationGridObservable_symmetric (n := n) G
  have h := hK.integral_grid_eq_complex_brownian_at_horizon hY hB hW x h0 ℓ ι hℓ hι
    t ht hpos T hT hle (r - v.gamma1)
    (fun y => G (fun k => Configuration.ofTuple (y k))) hobs C
    (fun y => hC _) hsym
  refine h.trans (integral_congr_ae (Eventually.of_forall fun p => ?_))
  dsimp only
  rw [det_sourceRootInterpolation_complex_endpoint v η hNat x.val hmass u r hu hi]

/-- Direct finite-SDE source representation. No transition-law premise remains:
the actual `β=2` solution supplies it in its original Brownian filtration. -/
theorem FiniteDysonSolution.integral_configuration_grid_eq_source_brownian
    {Ω Ω' Ψ : Type*} {mΩ : MeasurableSpace Ω}
    [mΩ' : MeasurableSpace Ω'] [mΨ : MeasurableSpace Ψ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} {R : Measure Ψ}
    {F : Filtration Time mΩ} {F' : Filtration Time mΩ'} {H : Filtration Time mΨ}
    {D X : Particles Ω} {B : Particles Ω'} {W : Particles Ψ}
    {I : Finset ℤ} {a : ℤ → ℝ} {n : ℕ}
    (hX : FiniteDysonSolution P F D 2 I a X) (hD : BrownianFamily P F D)
    (hB : BrownianFamily Q F' B) (hW : BrownianFamily R H W)
    (e : Fin n ≃o I) (ha : StrictMono (fun i => a (e i)))
    {b : ℝ} (v : ExtendedInitial b) (η : Configuration) (hNat : NaturalData η v)
    (hmass : η.mass = countingMeasure I a)
    (u : ExtendedInitial b) (r : ℝ) (hu : u.IsEmbedding η.mass r)
    (hi : ∀ i, 0 < u.rootMeasure {a (e i)})
    (ℓ ι : Fin n → ℤ) (hℓ : Injective ℓ) (hι : Injective ι)
    {m : ℕ} (t : Fin m → Time) (ht : StrictMono t) (hpos : ∀ k, 0 < t k)
    (T : Time) (hT : 0 < T) (hle : ∀ k, t k ≤ T)
    (G : (Fin m → Configuration) → ℝ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ y, ‖G y‖ ≤ C) :
    (↑(∫ ω, G (fun k => Configuration.ofTuple
      (fun i => X (e i) (t k) ω - (r - v.gamma1) * (t k : ℝ))) ∂P) : ℂ) =
      ∫ p : Ω' × Ψ,
        (G (fun k => Configuration.ofTuple (fun i => a (e i) + B (ℓ i) (t k) p.1)) : ℂ) *
          (Matrix.of (fun i j : Fin n => sourceRootInterpolation u (a (e i)) (hi i)
            (((a (e j) + B (ℓ j) T p.1 : ℝ) : ℂ) + Complex.I * (W (ι j) T p.2 : ℂ)))).det
        ∂Q.prod R := by
  let x₀ : StrictY n := ⟨fun i => a (e i), ha⟩
  have hstate : strictDysonState (fun i => a (e i)) = x₀ :=
    Subtype.ext (strictDysonState_val ha)
  have h0 : ∀ᵐ ω ∂P, finiteChamberProcess X e 0 ω = x₀ :=
    (hX.ae_finiteChamberProcess_initial hD e).mono fun ω hω => hω.trans hstate
  have hm : η.mass = ∑ j, Measure.dirac (x₀.val j) :=
    hmass.trans (configuration_ofTuple_mass_of_orderIso e a).symm
  have h := (hX.hasGaussianDysonTransitions hD e).integral_configuration_grid_eq_source_brownian
    (hX.adapted_finiteChamberProcess e) hB hW x₀ h0 v η hNat hm u r hu hi
    ℓ ι hℓ hι t ht hpos T hT hle G hG C hC
  refine (congrArg (fun q : ℝ => (q : ℂ)) (integral_congr_ae ?_)).trans h
  filter_upwards [hX.ae_finiteChamberProcess_val e] with ω hω
  apply congrArg G
  funext k
  rw [hω (t k)]


/-- Joint integrability of the literal full-source determinant against every
bounded complex Borel configuration-grid observable. -/
theorem BrownianFamily.integrable_configuration_grid_source_determinant
    {Ω Ψ : Type*} [mΩ : MeasurableSpace Ω] [mΨ : MeasurableSpace Ψ]
    {Q : Measure Ω} {R : Measure Ψ} {F : Filtration Time mΩ} {H : Filtration Time mΨ}
    {B : Particles Ω} {W : Particles Ψ}
    (hB : BrownianFamily Q F B) (hW : BrownianFamily R H W)
    {n : ℕ} {b : ℝ} (v : ExtendedInitial b) (η : Configuration) (hNat : NaturalData η v)
    (a : Fin n → ℝ) (hmass : η.mass = ∑ j, Measure.dirac (a j))
    (u : ExtendedInitial b) (r : ℝ) (hu : u.IsEmbedding η.mass r)
    (hi : ∀ i, 0 < u.rootMeasure {a i})
    (ℓ ι : Fin n → ℤ) (hℓ : Injective ℓ) (hι : Injective ι)
    {m : ℕ} (t : Fin m → Time) (T : Time)
    (G : (Fin m → Configuration) → ℂ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ y, ‖G y‖ ≤ C) :
    Integrable (fun p : Ω × Ψ =>
      G (fun k => Configuration.ofTuple (fun i => a i + B (ℓ i) (t k) p.1)) *
        (Matrix.of (fun i j : Fin n => sourceRootInterpolation u (a i) (hi i)
          (((a j + B (ℓ j) T p.1 : ℝ) : ℂ) + Complex.I * (W (ι j) T p.2 : ℂ)))).det) (Q.prod R) := by
  have : IsProbabilityMeasure Q := ((hB.1 0).1.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have : IsProbabilityMeasure R := ((hW.1 0).1.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have hadd : MeasurePreserving (fun z : Fin n → ℝ => fun i => a i + z i)
      (Measure.pi (fun _ : Fin n => gaussianReal 0 T))
      (Measure.pi (fun i => gaussianReal (a i) T)) :=
    measurePreserving_pi _ _ (fun i => ⟨by fun_prop, by
      simpa only [zero_add] using gaussianReal_map_const_add (μ := 0) (v := T) (a i)⟩)
  have hterminal := hadd.comp (hB.measurePreserving_eval_vector ℓ hℓ T)
  let g : Ω → ℂ := fun ω => G (fun k => Configuration.ofTuple (fun i => a i + B (ℓ i) (t k) ω))
  have hg : Measurable g := by
    apply hG.comp
    apply Measurable.of_eval
    intro k
    apply (Configuration.continuous_ofTuple n).measurable.comp
    apply Measurable.of_eval
    intro i
    exact measurable_const.add ((hB.stronglyAdapted (ℓ i) (t k)).measurable.mono (F.le _) le_rfl)
  have hweight := integrable_complex_drift_finiteComplexLagrangeDeterminant_of_terminal_law
    Q T (r - v.gamma1) a (fun ω i => a i + B (ℓ i) T ω) hterminal g hg C (fun ω => hC _)
  have hpres := (MeasurePreserving.id Q).prod (hW.measurePreserving_eval_vector ι hι T)
  have hpull := hpres.integrable_comp_of_integrable hweight
  apply hpull.congr
  exact Eventually.of_forall fun p => by
    dsimp only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, g]
    rw [det_sourceRootInterpolation_complex_endpoint v η hNat a hmass u r hu hi]


/-- The full source representation also holds for every bounded complex Borel configuration-grid test. -/
theorem HasGaussianDysonTransitions.integral_configuration_grid_eq_source_brownian_complex
    {Ω Ω' Ψ : Type*} {mΩ : MeasurableSpace Ω}
    [mΩ' : MeasurableSpace Ω'] [mΨ : MeasurableSpace Ψ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} {R : Measure Ψ}
    {F : Filtration Time mΩ} {F' : Filtration Time mΩ'} {H : Filtration Time mΨ}
    {B : Particles Ω'} {W : Particles Ψ} {n : ℕ} {Y : Time → Ω → StrictY n}
    (hY : Adapted F Y) (hK : HasGaussianDysonTransitions P F Y)
    (hB : BrownianFamily Q F' B) (hW : BrownianFamily R H W)
    (x : StrictY n) (h0 : ∀ᵐ ω ∂P, Y 0 ω = x)
    {b : ℝ} (v : ExtendedInitial b) (η : Configuration) (hNat : NaturalData η v)
    (hmass : η.mass = ∑ j, Measure.dirac (x.val j))
    (u : ExtendedInitial b) (r : ℝ) (hu : u.IsEmbedding η.mass r)
    (hi : ∀ i, 0 < u.rootMeasure {x.val i})
    (ℓ ι : Fin n → ℤ) (hℓ : Injective ℓ) (hι : Injective ι)
    {m : ℕ} (t : Fin m → Time) (ht : StrictMono t) (hpos : ∀ k, 0 < t k)
    (T : Time) (hT : 0 < T) (hle : ∀ k, t k ≤ T)
    (G : (Fin m → Configuration) → ℂ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ y, ‖G y‖ ≤ C) :
    (∫ ω, G (fun k => Configuration.ofTuple
      (fun i => (Y (t k) ω).val i - (r - v.gamma1) * (t k : ℝ))) ∂P) =
      ∫ p : Ω' × Ψ,
        (G (fun k => Configuration.ofTuple (fun i => x.val i + B (ℓ i) (t k) p.1)) : ℂ) *
          (Matrix.of (fun i j : Fin n => sourceRootInterpolation u (x.val i) (hi i)
            (((x.val j + B (ℓ j) T p.1 : ℝ) : ℂ) + Complex.I * (W (ι j) T p.2 : ℂ)))).det
        ∂Q.prod R  := by
  let L : Ω → Fin m → Configuration := fun ω k => Configuration.ofTuple
    (fun i => (Y (t k) ω).val i - (r - v.gamma1) * (t k : ℝ))
  let A : Ω' × Ψ → Fin m → Configuration := fun p k =>
    Configuration.ofTuple (fun i => x.val i + B (ℓ i) (t k) p.1)
  let D : Ω' × Ψ → ℂ := fun p =>
    (Matrix.of (fun i j : Fin n => sourceRootInterpolation u (x.val i) (hi i)
      (((x.val j + B (ℓ j) T p.1 : ℝ) : ℂ) + Complex.I * (W (ι j) T p.2 : ℂ)))).det
  have hL : Measurable L := by
    apply Measurable.of_eval
    intro k
    apply (Configuration.continuous_ofTuple n).measurable.comp
    apply Measurable.of_eval
    intro i
    exact ((measurable_pi_apply i).comp (measurable_subtype_coe.comp
      ((hY (t k)).mono (F.le _) le_rfl))).sub_const _
  have hleft : Integrable (fun ω => G (L ω)) P :=
    Integrable.of_bound (hG.comp hL).aestronglyMeasurable C (Eventually.of_forall fun ω => hC _)
  have hre : Measurable (fun y => (G y).re) := Complex.continuous_re.measurable.comp hG
  have him : Measurable (fun y => (G y).im) := Complex.continuous_im.measurable.comp hG
  have hbre (y) : ‖(G y).re‖ ≤ C := by
    simpa only [Real.norm_eq_abs] using (Complex.abs_re_le_norm (G y)).trans (hC y)
  have hbim (y) : ‖(G y).im‖ ≤ C := by
    simpa only [Real.norm_eq_abs] using (Complex.abs_im_le_norm (G y)).trans (hC y)
  have her := hK.integral_configuration_grid_eq_source_brownian hY hB hW x h0
    v η hNat hmass u r hu hi ℓ ι hℓ hι t ht hpos T hT hle
    (fun y => (G y).re) hre C hbre
  have hei := hK.integral_configuration_grid_eq_source_brownian hY hB hW x h0
    v η hNat hmass u r hu hi ℓ ι hℓ hι t ht hpos T hT hle
    (fun y => (G y).im) him C hbim
  change ((∫ ω, (G (L ω)).re ∂P : ℝ) : ℂ) =
    ∫ p, ((G (A p)).re : ℂ) * D p ∂Q.prod R at her
  change ((∫ ω, (G (L ω)).im ∂P : ℝ) : ℂ) =
    ∫ p, ((G (A p)).im : ℂ) * D p ∂Q.prod R at hei
  have hri := hB.integrable_configuration_grid_source_determinant hW v η hNat x.val hmass u r hu hi
    ℓ ι hℓ hι t T (fun y => ((G y).re : ℂ))
    (Complex.continuous_ofReal.measurable.comp hre) C
    (fun y => by simpa only [Complex.norm_real] using hbre y)
  have hii := hB.integrable_configuration_grid_source_determinant hW v η hNat x.val hmass u r hu hi
    ℓ ι hℓ hι t T (fun y => ((G y).im : ℂ))
    (Complex.continuous_ofReal.measurable.comp him) C
    (fun y => by simpa only [Complex.norm_real] using hbim y)
  change Integrable (fun p => ((G (A p)).re : ℂ) * D p) (Q.prod R) at hri
  change Integrable (fun p => ((G (A p)).im : ℂ) * D p) (Q.prod R) at hii
  change (∫ ω, G (L ω) ∂P) = ∫ p, G (A p) * D p ∂Q.prod R
  rw [← integral_re_add_im hleft]
  change ((∫ ω, (G (L ω)).re ∂P : ℝ) : ℂ) +
    ((∫ ω, (G (L ω)).im ∂P : ℝ) : ℂ) * Complex.I = _
  rw [her, hei, ← integral_mul_const, ← integral_add hri (hii.mul_const Complex.I)]
  apply integral_congr_ae
  exact Eventually.of_forall fun p => by
    have h := Complex.re_add_im (G (A p))
    calc
      _ = (((G (A p)).re : ℂ) + (G (A p)).im * Complex.I) * D p := by ring
      _ = _ := by rw [h]


/-- Complex-valued bounded Borel tests in the direct finite-SDE source representation. -/
theorem FiniteDysonSolution.integral_configuration_grid_eq_source_brownian_complex
    {Ω Ω' Ψ : Type*} {mΩ : MeasurableSpace Ω}
    [mΩ' : MeasurableSpace Ω'] [mΨ : MeasurableSpace Ψ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} {R : Measure Ψ}
    {F : Filtration Time mΩ} {F' : Filtration Time mΩ'} {H : Filtration Time mΨ}
    {D X : Particles Ω} {B : Particles Ω'} {W : Particles Ψ}
    {I : Finset ℤ} {a : ℤ → ℝ} {n : ℕ}
    (hX : FiniteDysonSolution P F D 2 I a X) (hD : BrownianFamily P F D)
    (hB : BrownianFamily Q F' B) (hW : BrownianFamily R H W)
    (e : Fin n ≃o I) (ha : StrictMono (fun i => a (e i)))
    {b : ℝ} (v : ExtendedInitial b) (η : Configuration) (hNat : NaturalData η v)
    (hmass : η.mass = countingMeasure I a)
    (u : ExtendedInitial b) (r : ℝ) (hu : u.IsEmbedding η.mass r)
    (hi : ∀ i, 0 < u.rootMeasure {a (e i)})
    (ℓ ι : Fin n → ℤ) (hℓ : Injective ℓ) (hι : Injective ι)
    {m : ℕ} (t : Fin m → Time) (ht : StrictMono t) (hpos : ∀ k, 0 < t k)
    (T : Time) (hT : 0 < T) (hle : ∀ k, t k ≤ T)
    (G : (Fin m → Configuration) → ℂ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ y, ‖G y‖ ≤ C) :
    (∫ ω, G (fun k => Configuration.ofTuple
      (fun i => X (e i) (t k) ω - (r - v.gamma1) * (t k : ℝ))) ∂P) =
      ∫ p : Ω' × Ψ,
        (G (fun k => Configuration.ofTuple (fun i => a (e i) + B (ℓ i) (t k) p.1)) : ℂ) *
          (Matrix.of (fun i j : Fin n => sourceRootInterpolation u (a (e i)) (hi i)
            (((a (e j) + B (ℓ j) T p.1 : ℝ) : ℂ) + Complex.I * (W (ι j) T p.2 : ℂ)))).det
        ∂Q.prod R := by
  let x₀ : StrictY n := ⟨fun i => a (e i), ha⟩
  have hstate : strictDysonState (fun i => a (e i)) = x₀ :=
    Subtype.ext (strictDysonState_val ha)
  have h0 : ∀ᵐ ω ∂P, finiteChamberProcess X e 0 ω = x₀ :=
    (hX.ae_finiteChamberProcess_initial hD e).mono fun ω hω => hω.trans hstate
  have hm : η.mass = ∑ j, Measure.dirac (x₀.val j) :=
    hmass.trans (configuration_ofTuple_mass_of_orderIso e a).symm
  have h := (hX.hasGaussianDysonTransitions hD e).integral_configuration_grid_eq_source_brownian_complex
    (hX.adapted_finiteChamberProcess e) hB hW x₀ h0 v η hNat hm u r hu hi
    ℓ ι hℓ hι t ht hpos T hT hle G hG C hC
  refine (integral_congr_ae ?_).trans h
  filter_upwards [hX.ae_finiteChamberProcess_val e] with ω hω
  apply congrArg G
  funext k
  rw [hω (t k)]


end InfiniteDyson
