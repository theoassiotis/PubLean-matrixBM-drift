module

public import InfiniteDyson.RestartDysonCoordinateConcentrationTerminal
public import Mathlib.Probability.Moments.SubGaussian

/-! The actual dimension-free exponential estimate for compact Euclidean
Lipschitz terminal tests of finite β=2 Dyson dynamics, without a matrix bridge. -/

@[expose] public section
set_option autoImplicit false
set_option maxSynthPendingDepth 32
set_option maxRecDepth 1000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory Function
open InterlacingDiffusions InterlacingDiffusions.Analysis
open scoped ENNReal NNReal Topology BigOperators CompactlySupported
namespace InfiniteDyson
noncomputable section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration Time m} {B X : Particles Ω} {I : Finset ℤ} {x : ℤ → ℝ} {n : ℕ}

/-- The unnormalised compact-test exponential estimate. Both stopping and
terminal cutoffs have been removed, with the unit Brownian variance. -/
theorem FiniteDysonSolution.integral_exp_compact_lipschitz_le
    (hX : FiniteDysonSolution P ℱ B 2 I x X) (hB : BrownianFamily P ℱ B)
    (e : Fin n ≃o I) {T : Time} (hT : 0 < T)
    (φ : C_c((Fin n → ℝ),ℝ))
    (hφ : ∀ y z, |φ y-φ z| ≤ finiteRowEuclideanDistance y z)
    (z : StrictY n) (h0 : ∀ᵐ ω ∂P, (fun i => X (e i) 0 ω) = z.val) (θ : ℝ) :
    (∫ ω, Real.exp (θ * φ (fun i => X (e i) T ω) - θ ^ 2 * (T:ℝ) / 2) ∂P) ≤
      Real.exp (θ * finiteGaussianBackward φ T z.val) := by
  let U := Iio (T:ℝ) ×ˢ strictChamber n
  let u (r : ℝ) (y : Fin n → ℝ) := finiteGaussianBackward φ ((T:ℝ)-r) y
  let J₀ := reverseChamberTimeJets (finiteGaussianBackwardJets φ) (T:ℝ)
  let f (r : ℝ) (y : Fin n → ℝ) := Real.exp (θ * u r y - θ ^ 2 * r / 2)
  let J₁ := concentrationExpJets (concentrationCompensatedJets J₀ θ 1)
  let F := extendBackwardTest U f
  have hU : IsOpen U := isOpen_Iio.prod (isOpen_strictChamber n)
  have hfe : EqOn (uncurry f) (uncurry F) U := extendBackwardTest_eqOn f
  let J : C12JetsOn U F := (J₁.congr hU (by simpa [f,u,J₀] using hfe))
  have hgen₀ : ∀ r y, (r,y) ∈ U → finiteDysonBackwardGenerator J₀ 2 r y = 0 := by
    intro r y hy
    apply reverseChamberTimeJets_generator (finiteGaussianBackwardJets φ) (T:ℝ) 2 ?_ hy
    intro v w hw
    have ht := finiteGaussianBackwardJets_generator φ hw.1 hw.2
    rw [ht]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have he : (∑ j ∈ Finset.univ.erase i, (w i-w j)⁻¹) = finiteVectorDrift w i := by
      rw [finiteVectorDrift, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp
    rw [he,show (2:ℝ)/2 = 1 by norm_num,one_mul]
    exact mul_comm _ _
  have hgrad : ∀ r y, (r,y) ∈ U → (∑ i, J₀.partial i r y ^ 2) ≤ 1 := by
    intro r y hy
    exact finiteGaussianBackwardJets_sum_partial_sq_le_one φ hφ (sub_pos.mpr hy.1) hy.2
  have hgen : ∀ r y, (r,y) ∈ U → finiteDysonBackwardGenerator J 2 r y ≤ 0 := by
    intro r y hy
    exact finiteDysonBackwardGenerator_concentrationExp_nonpos J₀ 2 θ 1 r y (hgen₀ r y hy)
      (by simpa using hgrad r y hy)
  let D : ℝ := Real.exp (|θ| * ‖φ.toBoundedContinuousFunction‖)
  have hbound : ∀ r : Time, ∀ y, ((r:ℝ),y) ∈ U → ‖F r y‖ ≤ D := by
    intro r y hy
    have hh := @hfe ((r:ℝ),y) hy
    change f r y = F r y at hh
    rw [← hh]
    change ‖Real.exp (θ * finiteGaussianBackward φ ((T:ℝ)-(r:ℝ)) y - θ ^ 2 * (r:ℝ) / 2)‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hb := finiteGaussianBackward_abs_le φ (sub_pos.mpr hy.1) hy.2
    have hm := mul_le_mul_of_nonneg_left hb (abs_nonneg θ)
    have ha : θ * finiteGaussianBackward φ ((T:ℝ)-(r:ℝ)) y ≤
        |θ| * |finiteGaussianBackward φ ((T:ℝ)-(r:ℝ)) y| := by
      simpa only [abs_mul] using le_abs_self (θ * finiteGaussianBackward φ ((T:ℝ)-(r:ℝ)) y)
    have hc : 0 ≤ θ ^ 2 * (r:ℝ) / 2 := by positivity
    exact (sub_le_self _ hc).trans (ha.trans hm)
  let g (y : Fin n → ℝ) := Real.exp (θ * φ y - θ ^ 2 * (T:ℝ) / 2)
  have htrace : ∀ y ∈ strictChamber n, Tendsto (uncurry F) (𝓝[U] ((T:ℝ),y)) (𝓝 (g y)) := by
    intro y hy
    let R : ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ) := fun p => ((T:ℝ)-p.1,p.2)
    have hR : Continuous R := (continuous_const.sub continuous_fst).prodMk continuous_snd
    have hRt : Tendsto R (𝓝[U] ((T:ℝ),y)) (𝓝[finiteDysonPositiveDomain n] (0,y)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · have he : R ((T:ℝ),y) = (0,y) := by simp [R]
        exact he ▸ hR.continuousAt.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin (s := U) (a := ((T:ℝ),y))] with p hp
        exact ⟨sub_pos.mpr hp.1,hp.2⟩
    have hu := (tendsto_finiteGaussianBackward_zero φ hy).comp hRt
    have hr : Tendsto (fun p : ℝ × (Fin n → ℝ) => p.1) (𝓝[U] ((T:ℝ),y)) (𝓝 (T:ℝ)) :=
      continuous_fst.continuousAt.mono_left nhdsWithin_le_nhds
    have hbase := (hu.const_mul θ).sub ((hr.const_mul (θ ^ 2)).div_const 2)
    have he := (Real.continuous_exp.tendsto _).comp hbase
    have he' : Tendsto (uncurry f) (𝓝[U] ((T:ℝ),y)) (𝓝 (g y)) := by
      convert he using 1
      ext p
      rfl
    exact he'.congr' (hfe.eventuallyEq_nhdsWithin)
  have hinit : ∀ᵐ ω ∂P, F 0 (fun i => X (e i) 0 ω) =
      Real.exp (θ * finiteGaussianBackward φ T z.val) := by
    filter_upwards [h0] with ω hω
    rw [hω]
    have hh := @hfe ((0:ℝ),z.val) ⟨by exact_mod_cast hT,z.property⟩
    change f 0 z.val = F 0 z.val at hh
    rw [← hh]
    simp [f,u]
  have hfc : ContinuousOn (uncurry f) U := by
    simpa only [f,u,J₀,one_pow,mul_one] using J₁.continuous_value
  exact hX.integral_c12_terminal_le_initial hB e hT J
    (measurable_extendBackwardTest hU hfc)
    (by dsimp [g]; fun_prop) hgen D hbound htrace _ hinit

private theorem concentration_integrable_exp_of_bounded {Z : Ω → ℝ}
    (hZ : AEStronglyMeasurable Z P) {D : ℝ} (hD : ∀ᵐ ω ∂P, |Z ω| ≤ D) (θ : ℝ) :
    Integrable (fun ω => Real.exp (θ * Z ω)) P := by
  apply Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable (hZ.const_mul θ))
    (Real.exp (|θ| * D))
  filter_upwards [hD] with ω hω
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  exact (le_abs_self (θ * Z ω)).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hω (abs_nonneg θ))

/-- Every compact Euclidean one-Lipschitz statistic of the actual finite
Dyson row has sub-Gaussian MGF with parameter exactly the elapsed time. -/
theorem FiniteDysonSolution.compact_test_hasSubgaussianMGF
    (hX : FiniteDysonSolution P ℱ B 2 I x X) (hB : BrownianFamily P ℱ B)
    (e : Fin n ≃o I) {T : Time} (hT : 0 < T)
    (φ : C_c((Fin n → ℝ),ℝ))
    (hφ : ∀ y z, |φ y-φ z| ≤ finiteRowEuclideanDistance y z)
    (z : StrictY n) (h0 : ∀ᵐ ω ∂P, (fun i => X (e i) 0 ω) = z.val) :
    HasSubgaussianMGF (fun ω => φ (fun i => X (e i) T ω) -
      ∫ ω, φ (fun i => X (e i) T ω) ∂P) T P := by
  let Z : Ω → ℝ := fun ω => φ (fun i => X (e i) T ω)
  let mZ := ∫ ω, Z ω ∂P
  have hZm : Measurable Z := φ.continuous.measurable.comp
    (Measurable.of_eval (fun i => (hX.1 _ (e i).property T).mono (ℱ.le T) le_rfl))
  have hZbound : ∀ ω, |Z ω| ≤ ‖φ.toBoundedContinuousFunction‖ :=
    fun ω => by
      rw [← Real.norm_eq_abs]
      change ‖φ.toBoundedContinuousFunction (fun i => X (e i) T ω)‖ ≤ _
      exact φ.toBoundedContinuousFunction.norm_coe_le_norm _
  have hm : mZ = finiteGaussianBackward φ T z.val := by
    have h0c : ∀ᵐ ω ∂P, finiteChamberProcess X e 0 ω = z := by
      filter_upwards [h0] with ω hω
      change strictDysonState (fun i => X (e i) 0 ω) = z
      rw [hω]
      exact Subtype.ext (strictDysonState_val z.property)
    have hmap := (hX.hasGaussianDysonTransitions hB e).map_eval_of_initial
      (hX.adapted_finiteChamberProcess e) z h0c T
    have he := finiteGaussianBackward_eq_integral_gaussianDyson φ (ne_of_gt hT) z
    rw [← hmap] at he
    have hqm : Measurable (fun q : StrictY n => φ q.val) := by fun_prop
    have hi : (∫ q : StrictY n, φ q.val ∂P.map (finiteChamberProcess X e T)) =
        ∫ ω, φ (finiteChamberProcess X e T ω).val ∂P :=
      integral_map ((hX.adapted_finiteChamberProcess e T).mono (ℱ.le T) le_rfl).aemeasurable hqm.aestronglyMeasurable
    rw [hi] at he
    apply Eq.trans _ he.symm
    apply integral_congr_ae
    filter_upwards [hX.ae_finiteChamberProcess_val e] with ω hω
    rw [hω T]
  have hcenter : AEStronglyMeasurable (fun ω => Z ω-mZ) P := (hZm.aestronglyMeasurable : AEStronglyMeasurable Z P).sub aestronglyMeasurable_const
  have hcenterBound : ∀ᵐ ω ∂P, |Z ω-mZ| ≤ ‖φ.toBoundedContinuousFunction‖+|mZ| :=
    Eventually.of_forall (fun ω => (abs_sub _ _).trans (add_le_add (hZbound ω) le_rfl))
  refine ⟨fun θ => concentration_integrable_exp_of_bounded hcenter hcenterBound θ,?_⟩
  intro θ
  have hraw := hX.integral_exp_compact_lipschitz_le hB e hT φ hφ z h0 θ
  have he (ω : Ω) : Real.exp (θ * (Z ω-mZ)) =
      Real.exp (θ * Z ω-θ ^ 2 * (T:ℝ)/2) * Real.exp (θ ^ 2 * (T:ℝ)/2-θ*mZ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  change (∫ ω, Real.exp (θ * (Z ω-mZ)) ∂P) ≤ _
  simp_rw [he]
  rw [integral_mul_const]
  apply (mul_le_mul_of_nonneg_right hraw (Real.exp_pos _).le).trans_eq
  rw [← Real.exp_add,← hm]
  congr 1
  ring

end
end InfiniteDyson
