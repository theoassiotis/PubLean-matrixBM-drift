module

public import InfiniteDyson.RestartDysonCoordinateConcentrationCompact
public import Mathlib.Probability.Moments.SubGaussian
public import InfiniteDyson.RestartDysonCoordinateConcentrationApproximation

/-! Fatou closure and removal of compact coordinate clamps for the
source dimension-free ordered-coordinate Gaussian concentration (6.6). -/

@[expose] public section
set_option autoImplicit false
set_option maxSynthPendingDepth 32
set_option maxRecDepth 1000
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory Function
open InterlacingDiffusions
open scoped ENNReal NNReal Topology BigOperators CompactlySupported
namespace InfiniteDyson
noncomputable section

/-- A common sub-Gaussian MGF bound is closed under almost-sure convergence.
Fatou proves both exponential integrability and the literal MGF inequality. -/
theorem concentration_hasSubgaussianMGF_of_ae_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Zn : ℕ → Ω → ℝ} {Z : Ω → ℝ} {c : ℝ≥0}
    (hZn : ∀ N, HasSubgaussianMGF (Zn N) c P) (hZ : AEMeasurable Z P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun N => Zn N ω) atTop (𝓝 (Z ω))) :
    HasSubgaussianMGF Z c P := by
  have hbound (θ : ℝ) : (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * Z ω)) ∂P) ≤
      ENNReal.ofReal (Real.exp ((c:ℝ)*θ^2/2)) := by
    let F : ℕ → Ω → ℝ≥0∞ := fun N ω => ENNReal.ofReal (Real.exp (θ*Zn N ω))
    have hpoint : ∀ᵐ ω ∂P, liminf (fun N => F N ω) atTop = ENNReal.ofReal (Real.exp (θ*Z ω)) := by
      filter_upwards [hlim] with ω hω
      apply Tendsto.liminf_eq
      exact (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp (hω.const_mul θ))
    calc
      _ = ∫⁻ ω, liminf (fun N => F N ω) atTop ∂P := lintegral_congr_ae (Filter.EventuallyEq.symm hpoint)
      _ ≤ liminf (fun N => ∫⁻ ω, F N ω ∂P) atTop :=
        lintegral_liminf_le' (fun N => ((hZn N).integrable_exp_mul θ).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      _ ≤ _ := by
        have hn : ∀ᶠ N : ℕ in atTop, (∫⁻ ω, F N ω ∂P) ≤
            ENNReal.ofReal (Real.exp ((c:ℝ)*θ^2/2)) := by
          apply Eventually.of_forall
          intro N
          change (∫⁻ ω, ENNReal.ofReal (Real.exp (θ*Zn N ω)) ∂P) ≤ _
          rw [← ofReal_integral_eq_lintegral_ofReal ((hZn N).integrable_exp_mul θ)
            (Eventually.of_forall (fun ω => (Real.exp_pos _).le))]
          exact ENNReal.ofReal_le_ofReal ((hZn N).mgf_le θ)
        exact Filter.liminf_le_of_frequently_le (Filter.Eventually.frequently hn)
  have hm (θ : ℝ) : AEStronglyMeasurable (fun ω => Real.exp (θ*Z ω)) P :=
    ((Real.continuous_exp.measurable.comp_aemeasurable (hZ.const_mul θ))).aestronglyMeasurable
  refine ⟨?_,?_⟩
  · intro θ
    exact ⟨hm θ, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun ω => (Real.exp_pos _).le))).mpr
      ((hbound θ).trans_lt ENNReal.ofReal_lt_top)⟩
  · intro θ
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound θ)
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hh
    unfold mgf
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun ω => (Real.exp_pos _).le)) (hm θ)]
    exact hh

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration Time m} {B X : Particles Ω} {I : Finset ℤ} {x : ℤ → ℝ} {n : ℕ}

/-- Literal centered coordinate MGF for the actual finite β=2 Dyson row.
The finite coordinate's ordinary first moment is retained explicitly. -/
theorem FiniteDysonSolution.coordinate_hasSubgaussianMGF
    (hX : FiniteDysonSolution P ℱ B 2 I x X) (hB : BrownianFamily P ℱ B)
    (e : Fin n ≃o I) {T : Time} (hT : 0 < T)
    (z : StrictY n) (h0 : ∀ᵐ ω ∂P, (fun i => X (e i) 0 ω) = z.val)
    (j : Fin n) (hInt : Integrable (fun ω => X (e j) T ω) P) :
    HasSubgaussianMGF (fun ω => X (e j) T ω-∫ ω, X (e j) T ω ∂P) T P := by
  let Y : Ω → Fin n → ℝ := fun ω i => X (e i) T ω
  let Zn : ℕ → Ω → ℝ := fun N ω => coordinateCompactClip (N:ℝ) j (Y ω)
  have hYm : Measurable Y := Measurable.of_eval
    (fun i => (hX.1 _ (e i).property T).mono (ℱ.le T) le_rfl)
  have hmeans : Tendsto (fun N => ∫ ω, Zn N ω ∂P) atTop (𝓝 (∫ ω, Y ω j ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun ω => |Y ω j|)
    · exact fun N => ((coordinateCompactClip (N:ℝ) j).continuous.measurable.comp hYm).aestronglyMeasurable
    · exact hInt.abs
    · exact fun N => Eventually.of_forall (fun ω => by
        rw [Real.norm_eq_abs]
        change |coordinateConeClip (N:ℝ) j (Y ω)| ≤ _
        exact coordinateConeClip_abs_le (N:ℝ) j (Y ω))
    · exact Eventually.of_forall (fun ω => coordinateCompactClip_tendsto j (Y ω))
  apply concentration_hasSubgaussianMGF_of_ae_tendsto
    (fun N => hX.compact_test_hasSubgaussianMGF hB e hT (coordinateCompactClip (N:ℝ) j)
      (coordinateCompactClip_euclidean_lipschitz (N:ℝ) j) z h0)
    ((((measurable_pi_apply j).comp hYm).sub_const _).aemeasurable)
  exact Eventually.of_forall (fun ω => (coordinateCompactClip_tendsto j (Y ω)).sub hmeans)

/-- Source (6.6) with the universal numerical constant `c=2`, independent
of row size, coordinate, or deterministic strict initial state. -/
theorem FiniteDysonSolution.coordinate_gaussian_tail
    (hX : FiniteDysonSolution P ℱ B 2 I x X) (hB : BrownianFamily P ℱ B)
    (e : Fin n ≃o I) {T : Time} (hT : 0 < T)
    (z : StrictY n) (h0 : ∀ᵐ ω ∂P, (fun i => X (e i) 0 ω) = z.val)
    (j : Fin n) (hInt : Integrable (fun ω => X (e j) T ω) P)
    {r : ℝ} (hr : 0 ≤ r) :
    P {ω | r ≤ |X (e j) T ω-∫ ω, X (e j) T ω ∂P|} ≤
      ENNReal.ofReal (2*Real.exp (-(r^2)/(2*(T:ℝ)))) := by
  let Z : Ω → ℝ := fun ω => X (e j) T ω-∫ ω, X (e j) T ω ∂P
  have hsg : HasSubgaussianMGF Z T P := hX.coordinate_hasSubgaussianMGF hB e hT z h0 j hInt
  have hplus : P {ω | r ≤ Z ω} ≤ ENNReal.ofReal (Real.exp (-(r^2)/(2*(T:ℝ)))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal (hsg.measure_ge_le hr)
  have hminus : P {ω | r ≤ -Z ω} ≤ ENNReal.ofReal (Real.exp (-(r^2)/(2*(T:ℝ)))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal (hsg.neg.measure_ge_le hr)
  have hsubset : {ω | r ≤ |Z ω|} ⊆ {ω | r ≤ Z ω} ∪ {ω | r ≤ -Z ω} := by
    intro ω hω
    change r ≤ Z ω ∨ r ≤ -Z ω
    exact le_abs.mp hω
  apply (measure_mono hsubset).trans
  apply (measure_union_le _ _).trans
  apply (add_le_add hplus hminus).trans_eq
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  congr 1
  ring

end
end InfiniteDyson
