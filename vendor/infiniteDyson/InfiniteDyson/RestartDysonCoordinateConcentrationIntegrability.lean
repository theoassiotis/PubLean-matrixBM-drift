module

public import InfiniteDyson.RestartDysonCoordinateConcentrationLimits

/-! First-moment existence from compact coordinate concentration itself.
This removes a separate moment assumption before defining the source means. -/

@[expose] public section
set_option autoImplicit false
set_option maxSynthPendingDepth 32
set_option maxRecDepth 1000
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory Function
open InterlacingDiffusions
open scoped ENNReal NNReal Topology BigOperators CompactlySupported
namespace InfiniteDyson
noncomputable section

private theorem concentration_abs_le_exp_add_exp_neg (a : ℝ) : |a| ≤ Real.exp a + Real.exp (-a) := by
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha]
    linarith [Real.add_one_le_exp a,Real.exp_pos (-a)]
  · rw [abs_of_neg (lt_of_not_ge ha)]
    linarith [Real.add_one_le_exp (-a),Real.exp_pos a]

/-- If dominated compact clamps converge and their centered MGFs share a
sub-Gaussian parameter, then the unclamped real variable is integrable.
A positive bounded-value event controls all clamp means; Fatou then applies. -/
theorem concentration_integrable_of_centered_clamps
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Zn : ℕ → Ω → ℝ} {Z : Ω → ℝ} {c : ℝ≥0}
    (hZ : Measurable Z) (hZn : ∀ N, Integrable (Zn N) P)
    (hsg : ∀ N, HasSubgaussianMGF (fun ω => Zn N ω-∫ ω, Zn N ω ∂P) c P)
    (hdom : ∀ N ω, |Zn N ω| ≤ |Z ω|)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun N => Zn N ω) atTop (𝓝 (Z ω))) : Integrable Z P := by
  classical
  let mN : ℕ → ℝ := fun N => ∫ ω, Zn N ω ∂P
  let W : ℕ → Ω → ℝ := fun N ω => Zn N ω-mN N
  obtain ⟨M,hM⟩ := exists_pos_preimage_ball Z (0:ℝ) (MeasureTheory.IsProbabilityMeasure.ne_zero P)
  let A : Set Ω := Z ⁻¹' Metric.ball 0 (M:ℝ)
  have hA : MeasurableSet A := hZ measurableSet_ball
  let p : ℝ := P.real A
  have hp : 0 < p := ENNReal.toReal_pos hM.ne' (measure_ne_top P A)
  have hbounded (N : ℕ) {ω : Ω} (hω : ω ∈ A) : |Zn N ω| ≤ (M:ℝ) := by
    have hx : |Z ω| < (M:ℝ) := by simpa only [A,mem_preimage,Metric.mem_ball,Real.dist_eq,sub_zero] using hω
    exact (hdom N ω).trans hx.le
  have hmean (N : ℕ) (s : ℝ) (hs : |s| = 1) : Real.log p-s*mN N-(M:ℝ) ≤ (c:ℝ)/2 := by
    have hsq : s^2 = 1 := by nlinarith [sq_abs s]
    have hExp : Integrable (fun ω => Real.exp (s*W N ω)) P := (hsg N).integrable_exp_mul s
    have hlower : p*Real.exp (-s*mN N-(M:ℝ)) ≤ ∫ ω in A, Real.exp (s*W N ω) ∂P := by
      calc
        _ = ∫ _ω in A, Real.exp (-s*mN N-(M:ℝ)) ∂P := by simp [p,mul_comm]
        _ ≤ _ := by
          apply integral_mono_ae (integrable_const _) hExp.integrableOn
          filter_upwards [ae_restrict_mem hA] with ω hω
          apply Real.exp_le_exp.mpr
          have habs : |s*Zn N ω| ≤ (M:ℝ) := by rw [abs_mul,hs,one_mul]; exact hbounded N hω
          have hlow := (abs_le.mp habs).1
          dsimp [W]
          nlinarith
    have hupper : (∫ ω in A, Real.exp (s*W N ω) ∂P) ≤ Real.exp ((c:ℝ)/2) := by
      apply (setIntegral_le_integral hExp (Eventually.of_forall (fun ω => (Real.exp_pos _).le))).trans
      simpa only [mgf,hsq,mul_one] using (hsg N).mgf_le s
    have he : Real.exp (Real.log p-s*mN N-(M:ℝ)) ≤ Real.exp ((c:ℝ)/2) := by
      have heq : Real.exp (Real.log p-s*mN N-(M:ℝ)) = p*Real.exp (-s*mN N-(M:ℝ)) := by
        rw [show Real.log p-s*mN N-(M:ℝ) = Real.log p+(-s*mN N-(M:ℝ)) by ring,
          Real.exp_add,Real.exp_log hp]
      rw [heq]
      exact hlower.trans hupper
    exact Real.exp_le_exp.mp he
  let D : ℝ := (M:ℝ)+(c:ℝ)/2-Real.log p
  have hmeans (N : ℕ) : |mN N| ≤ D := by
    have hplus := hmean N 1 (by norm_num)
    have hminus := hmean N (-1) (by norm_num)
    apply abs_le.mpr
    constructor <;> dsimp [D] <;> linarith
  have hAbsW (N : ℕ) : (∫ ω, |W N ω| ∂P) ≤ 2*Real.exp ((c:ℝ)/2) := by
    have hi₁ := (hsg N).integrable_exp_mul 1
    have hi₂ := (hsg N).integrable_exp_mul (-1)
    have hi₁' : Integrable (fun ω => Real.exp (W N ω)) P := by simpa only [one_mul] using hi₁
    have hi₂' : Integrable (fun ω => Real.exp (-W N ω)) P := by simpa only [neg_one_mul] using hi₂
    have hw : Integrable (fun ω => |W N ω|) P := (hsg N).integrable.abs
    have hh := integral_mono hw (hi₁'.add hi₂') (fun ω => concentration_abs_le_exp_add_exp_neg (W N ω))
    change (∫ ω, |W N ω| ∂P) ≤ ∫ ω, Real.exp (W N ω)+Real.exp (-W N ω) ∂P at hh
    rw [integral_add hi₁' hi₂'] at hh
    have hb₁ := (hsg N).mgf_le 1
    have hb₂ := (hsg N).mgf_le (-1)
    simp only [mgf,one_mul,neg_one_mul,one_pow,mul_one,neg_one_sq] at hb₁ hb₂
    linarith
  have hAbsZn (N : ℕ) : (∫ ω, |Zn N ω| ∂P) ≤ 2*Real.exp ((c:ℝ)/2)+D := by
    have hw := (hsg N).integrable.abs
    have htri : ∀ ω, |Zn N ω| ≤ |W N ω|+|mN N| := by
      intro ω
      simpa only [W,sub_add_cancel] using abs_add_le (Zn N ω-mN N) (mN N)
    have hh := integral_mono (hZn N).abs (hw.add (integrable_const |mN N|)) htri
    change (∫ ω, |Zn N ω| ∂P) ≤ ∫ ω, |W N ω|+|mN N| ∂P at hh
    rw [integral_add hw (integrable_const _)] at hh
    simp only [integral_const,probReal_univ,smul_eq_mul,one_mul] at hh
    exact hh.trans (add_le_add (hAbsW N) (hmeans N))
  have hFatou : (∫⁻ ω, ENNReal.ofReal |Z ω| ∂P) ≤ ENNReal.ofReal (2*Real.exp ((c:ℝ)/2)+D) := by
    let F : ℕ → Ω → ℝ≥0∞ := fun N ω => ENNReal.ofReal |Zn N ω|
    have hpoint : ∀ᵐ ω ∂P, liminf (fun N => F N ω) atTop = ENNReal.ofReal |Z ω| := by
      filter_upwards [hlim] with ω hω
      exact ((ENNReal.continuous_ofReal.tendsto _).comp (hω.abs)).liminf_eq
    calc
      _ = ∫⁻ ω, liminf (fun N => F N ω) atTop ∂P := lintegral_congr_ae (Filter.EventuallyEq.symm hpoint)
      _ ≤ liminf (fun N => ∫⁻ ω, F N ω ∂P) atTop :=
        lintegral_liminf_le' (fun N => (hZn N).aestronglyMeasurable.norm.aemeasurable.ennreal_ofReal)
      _ ≤ _ := by
        have hn : ∀ᶠ N : ℕ in atTop, (∫⁻ ω, F N ω ∂P) ≤ ENNReal.ofReal (2*Real.exp ((c:ℝ)/2)+D) := by
          apply Eventually.of_forall
          intro N
          change (∫⁻ ω, ENNReal.ofReal |Zn N ω| ∂P) ≤ _
          rw [← ofReal_integral_eq_lintegral_ofReal (hZn N).abs (Eventually.of_forall (fun ω => abs_nonneg _))]
          exact ENNReal.ofReal_le_ofReal (hAbsZn N)
        exact Filter.liminf_le_of_frequently_le (Filter.Eventually.frequently hn)
  refine ⟨hZ.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simpa only [Real.norm_eq_abs] using hFatou.trans_lt ENNReal.ofReal_lt_top

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration Time m} {B X : Particles Ω} {I : Finset ℤ} {x : ℤ → ℝ} {n : ℕ}

/-- Literal initial row, on a common event for every active finite label. -/
theorem FiniteDysonSolution.ae_literal_initial_row
    (hX : FiniteDysonSolution P ℱ B 2 I x X) (hB : BrownianFamily P ℱ B)
    (e : Fin n ≃o I) :
    ∀ᵐ ω ∂P, (fun i => X (e i) 0 ω) = fun i => x (e i) := by
  filter_upwards [hX.2,ae_all_iff.mpr (fun i : Fin n =>
    (hB.1 (e i)).1.toIsPreBrownianReal.eval_zero_ae_eq_zero)] with ω hω hzero
  funext i
  simpa only [hzero i,NNReal.coe_zero,intervalIntegral.integral_same,mul_zero,add_zero] using
    (hω.2.2 (e i) (e i).property 0).2

/-- Every terminal coordinate of the actual strict finite β=2 Dyson
solution is integrable. No radial or moment estimate is assumed. -/
theorem FiniteDysonSolution.integrable_coordinate_of_strict_start
    (hX : FiniteDysonSolution P ℱ B 2 I x X) (hB : BrownianFamily P ℱ B)
    (e : Fin n ≃o I) {T : Time} (hT : 0 < T)
    (hx : StrictMonoOn x (↑I:Set ℤ)) (j : Fin n) :
    Integrable (fun ω => X (e j) T ω) P := by
  let Y : Ω → Fin n → ℝ := fun ω i => X (e i) T ω
  have hYm : Measurable Y := Measurable.of_eval
    (fun i => (hX.1 _ (e i).property T).mono (ℱ.le T) le_rfl)
  let Zn : ℕ → Ω → ℝ := fun N ω => coordinateCompactClip (N:ℝ) j (Y ω)
  let z : StrictY n := ⟨fun i => x (e i),fun i k hik => hx (e i).property (e k).property (e.strictMono hik)⟩
  have hZn (N : ℕ) : Integrable (Zn N) P := by
    apply Integrable.of_bound (((coordinateCompactClip (N:ℝ) j).continuous.measurable.comp hYm).aestronglyMeasurable)
      ‖(coordinateCompactClip (N:ℝ) j).toBoundedContinuousFunction‖
    exact Eventually.of_forall (fun ω => (coordinateCompactClip (N:ℝ) j).toBoundedContinuousFunction.norm_coe_le_norm (Y ω))
  apply concentration_integrable_of_centered_clamps ((measurable_pi_apply j).comp hYm) hZn
    (fun N => hX.compact_test_hasSubgaussianMGF hB e hT (coordinateCompactClip (N:ℝ) j)
      (coordinateCompactClip_euclidean_lipschitz (N:ℝ) j) z (hX.ae_literal_initial_row hB e))
    (fun N ω => coordinateConeClip_abs_le (N:ℝ) j (Y ω))
  exact Eventually.of_forall (fun ω => coordinateCompactClip_tendsto j (Y ω))

/-- Source (6.6) for actual strict finite β=2 dynamics. The universal
constant is `c=2`; neither a moment nor a concentration premise remains. -/
theorem FiniteDysonSolution.coordinate_gaussian_tail_of_strict_start
    (hX : FiniteDysonSolution P ℱ B 2 I x X) (hB : BrownianFamily P ℱ B)
    (e : Fin n ≃o I) {T : Time} (hT : 0 < T)
    (hx : StrictMonoOn x (↑I:Set ℤ)) (j : Fin n) {r : ℝ} (hr : 0 ≤ r) :
    P {ω | r ≤ |X (e j) T ω-∫ ω, X (e j) T ω ∂P|} ≤
      ENNReal.ofReal (2*Real.exp (-(r^2)/(2*(T:ℝ)))) := by
  let z : StrictY n := ⟨fun i => x (e i),fun i k hik => hx (e i).property (e k).property (e.strictMono hik)⟩
  exact hX.coordinate_gaussian_tail hB e hT z (hX.ae_literal_initial_row hB e) j
    (hX.integrable_coordinate_of_strict_start hB e hT hx j) hr

/-- Centered coordinate MGF with every first-moment premise discharged. -/
theorem FiniteDysonSolution.coordinate_hasSubgaussianMGF_of_strict_start
    (hX : FiniteDysonSolution P ℱ B 2 I x X) (hB : BrownianFamily P ℱ B)
    (e : Fin n ≃o I) {T : Time} (hT : 0 < T)
    (hx : StrictMonoOn x (↑I:Set ℤ)) (j : Fin n) :
    HasSubgaussianMGF (fun ω => X (e j) T ω-∫ ω, X (e j) T ω ∂P) T P := by
  let z : StrictY n := ⟨fun i => x (e i),fun i k hik => hx (e i).property (e k).property (e.strictMono hik)⟩
  exact hX.coordinate_hasSubgaussianMGF hB e hT z (hX.ae_literal_initial_row hB e) j
    (hX.integrable_coordinate_of_strict_start hB e hT hx j)

end
end InfiniteDyson
