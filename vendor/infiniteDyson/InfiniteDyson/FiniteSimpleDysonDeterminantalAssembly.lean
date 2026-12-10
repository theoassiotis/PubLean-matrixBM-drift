module

public import InfiniteDyson.FiniteNaturalDysonEntrance
public import InfiniteDyson.FiniteDysonFullGridDensity
public import InfiniteDyson.FiniteGridFactorialAssembly
public import InfiniteDyson.FiniteGaussianFactorialSlice





@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open InterlacingDiffusions
open scoped NNReal ENNReal BigOperators Classical Topology
namespace InfiniteDyson


/-- The SDE law of a finite simple initial configuration is determinantal
once its literal Gaussian ordered-grid factorial slices are identified. -/
theorem FiniteSimpleDysonLaw.determinantal_of_factorialSlices
    (hSlice : FiniteGaussianFactorialSliceInput)
    {b : ℝ} (v : ExtendedInitial b) (ξ : Configuration)
    (hNat : NaturalData ξ v) {P : ConfigurationLaw} (hP : FiniteSimpleDysonLaw ξ P) :
    Determinantal v.times P (extendedKernel v) := by
  have hprob := hP.1
  obtain ⟨_, _, I, x, hx, hxm, μ, hμ, F, X, f, hB, hX, hf, hfc, hfp⟩ := hP
  let : IsProbabilityMeasure μ := hμ
  let e := I.orderIsoOfFin rfl
  let a : Fin I.card → ℝ := fun i => x (e i)
  have ha : StrictMono a := fun i j hij =>
    hx (e i).property (e j).property (e.strictMono hij)
  have hb : 0 < b := hNat.1.1
  have hK (J : Finset ℝ) (hJ : ↑J ⊆ v.times) (s t : J) :
      Continuous (fun p : ℝ × ℝ => extendedKernel v s p.1 t p.2) :=
    continuous_extendedKernel_fixed_times hb v (hJ s.property) (hJ t.property)
  refine ⟨hprob, ?_, ?_⟩
  · intro s hs t ht
    have hc := continuous_extendedKernel_fixed_times hb v hs ht
    refine ⟨hc.measurable, fun C hC => ?_⟩
    obtain ⟨M, hM⟩ := (hC.image hc).isBounded.exists_norm_le
    exact ⟨M, fun p hp => hM _ (mem_image_of_mem _ hp)⟩
  · intro J hJ r
    let τ := J.orderIsoOfFin rfl
    let t : Fin J.card → Time := fun k => (τ k).val.toNNReal
    have hcoe (k : Fin J.card) : (t k : ℝ) = (τ k).val :=
      Real.coe_toNNReal _ (hJ (τ k).property).1.le
    have ht : StrictMono t := by
      intro i j hij
      exact_mod_cast (show (t i : ℝ) < (t j : ℝ) by
        rw [hcoe, hcoe]
        exact τ.strictMono hij)
    have hpos (k : Fin J.card) : 0 < t k := by
      exact_mod_cast (show (0 : ℝ) < t k by rw [hcoe]; exact (hJ (τ k).property).1)
    have hdet (ℓ : Fin r → Fin J.card) (z : Fin r → ℝ) :
        correlationDet (extendedKernel v) J r (fun i => (τ (ℓ i), z i)) =
          finiteGaussianSliceDet a t ℓ z := by
      unfold correlationDet finiteGaussianSliceDet
      congr 1
      ext i j
      have hEq := v.extendedKernel_eq_finiteGaussianHeatDualKernel_of_naturalData ξ hNat
        I x hxm hx.injOn e.toEquiv (t (ℓ i)) (t (ℓ j))
        (ne_of_gt (hpos _)) (ne_of_gt (hpos _)) (z i) (z j)
      simpa only [hcoe, Matrix.of_apply, a, OrderIso.coe_toEquiv] using hEq
    have hreal (u : Fin r → J × ℝ) :
        (correlationDet (extendedKernel v) J r u).im = 0 ∧
        0 ≤ (correlationDet (extendedKernel v) J r u).re := by
      let ℓ : Fin r → Fin J.card := fun i => τ.symm (u i).1
      have he : (fun i => (τ (ℓ i), (u i).2)) = u := by
        funext i
        simp only [ℓ, OrderIso.apply_symm_apply, Prod.mk.eta]
      have hh := (hSlice a ha t ht hpos r ℓ).1 (fun i => (u i).2)
      rw [← hdet, he] at hh
      exact hh
    refine ⟨Eventually.of_forall hreal, ?_⟩
    intro A hA
    refine ⟨(measurable_factorialCount J r hA).aemeasurable, ?_⟩
    let g : (Fin r → J × ℝ) → ℝ := A.indicator (fun _ => 1)
    have hg : Measurable g := measurable_const.indicator hA
    have hg0 (u) : 0 ≤ g u := Set.indicator_nonneg (fun _ _ => zero_le_one) u
    have hgb (u) : ‖g u‖ ≤ 1 := by
      by_cases hu : u ∈ A <;> simp [g, hu]
    let G := finiteGridFactorialSum (n := I.card) τ g
    have hGm : Measurable G := measurable_finiteGridFactorialSum τ g hg
    have hGb (y) : ‖G y‖ ≤ (Fintype.card (Fin r ↪ Fin J.card × Fin I.card) : ℝ) := by
      simpa only [mul_one] using finiteGridFactorialSum_bound τ g hgb y
    let Y : (ℤ → C(Time, ℝ)) → Fin J.card → Fin I.card → ℝ :=
      fun ω k i => X (e i) (t k) ω
    have hYm : Measurable Y := by
      apply Measurable.of_eval
      intro k
      apply Measurable.of_eval
      intro i
      exact (hX.1 (e i) (e i).property (t k)).mono (F.le _) le_rfl
    have hGi : Integrable (fun ω => G (Y ω)) μ :=
      Integrable.of_bound (hGm.comp hYm).aestronglyMeasurable _
        (Eventually.of_forall fun ω => hGb (Y ω))
    have hG0 (y) : 0 ≤ G y := Finset.sum_nonneg (fun e _ => hg0 _)
    have hc : ∀ᵐ ω ∂μ, factorialCount J (f ω) r A = ENNReal.ofReal (G (Y ω)) := by
      filter_upwards [hfc] with ω hω
      have hobs (s : J) : f ω s =
          finiteGridConfigurationPath J (fun q => Y ω (τ.symm q)) s := by
        rw [finiteGridConfigurationPath_at]
        apply Configuration.ext_mass
        have hh := hω (t (τ.symm s))
        rw [hcoe, OrderIso.apply_symm_apply] at hh
        rw [hh]
        exact (configuration_ofTuple_mass_of_orderIso e (fun i => X i (t (τ.symm s)) ω)).symm
      rw [factorialCount_congr_observations J hobs]
      exact factorialCount_chronologicalGrid_eq_ofReal_sum J τ.toEquiv (Y ω) r A
    have hgrid := hX.integral_grid_eq_full_density hB e ha t ht hpos G hGm _ hGb
      (finiteGridFactorialSum_rowPermInvariant τ g)
    have href := lintegral_reference_eq_finiteGridFactorialSum hSlice a ha t ht hpos
      J τ.toEquiv (extendedKernel v) (hK J hJ) hdet g hg hg0 1 hgb
    calc
      _ = ∫⁻ η, factorialCount J η r A ∂μ.map f :=
        (hfp.lintegral_factorialCount J (fun s hs => (hJ hs).1.le) r A hA).symm
      _ = ∫⁻ ω, factorialCount J (f ω) r A ∂μ :=
        lintegral_map (measurable_factorialCount J r hA) hf
      _ = ∫⁻ ω, ENNReal.ofReal (G (Y ω)) ∂μ := lintegral_congr_ae hc
      _ = ENNReal.ofReal (∫ ω, G (Y ω) ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hGi (Eventually.of_forall fun ω => hG0 _)).symm
      _ = ENNReal.ofReal (∫ y, finiteGaussianFullGridDensity a (finiteGridElapsed t) y * G y) := by
        congr 1
        refine hgrid.trans ?_
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by
          dsimp only [finiteGaussianFullGridDensity, a]
          ring
      _ = ∫⁻ u, ENNReal.ofReal (g u) *
          ENNReal.ofReal (correlationDet (extendedKernel v) J r u).re ∂spaceTimeReference J r := href.symm
      _ = _ := by
        rw [← lintegral_indicator hA]
        apply lintegral_congr
        intro u
        by_cases hu : u ∈ A <;> simp [g, hu]

/-- Exact simple finite natural determinantal input from the one analytic
finite-grid slice input. All finite SDE, entrance-law, and factorial-count
measurability obligations are discharged by checked results. -/
theorem simpleFiniteNaturalDysonKernelInput_of_factorialSlices
    (hSlice : FiniteGaussianFactorialSliceInput) : SimpleFiniteNaturalDysonKernelInput := by
  intro b v ξ hNat hfin hs
  let : IsFiniteMeasure ξ.mass := hfin
  obtain ⟨P, hP⟩ := exists_finiteDysonLaw_of_finite_mass ξ
  exact ⟨P, hP, (hP.2.2.choose_spec.2.1 hs).determinantal_of_factorialSlices hSlice v ξ hNat⟩

/-- Arbitrary finite initial multiplicities are included through the exact
same-cutoff natural entrance approximation. -/
theorem finiteNaturalDysonKernelInput_of_factorialSlices
    (hSlice : FiniteGaussianFactorialSliceInput) : FiniteNaturalDysonKernelInput :=
  finiteNaturalDysonKernelInput_of_simple
    (simpleFiniteNaturalDysonKernelInput_of_factorialSlices hSlice)

end InfiniteDyson
