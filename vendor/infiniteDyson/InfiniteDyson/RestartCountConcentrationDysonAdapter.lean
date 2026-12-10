module

public import InfiniteDyson.RestartCountConcentrationLawAssembly
public import InfiniteDyson.RestartDysonCoordinateConcentrationIntegrability

/-! Checked finite Dyson coordinate concentration supplies the source
(6.6) premise of the count proof. The terminal first moments and actual
finite SDE remain visible; no Gaussian concentration assertion is assumed
by these adapters. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section

theorem FiniteDysonSolution.finiteCoordinateSubGaussian
    {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration Time m} {B X : Particles Ω} {I : Finset ℤ} {x : ℤ → ℝ} {n : ℕ}
    (hX : FiniteDysonSolution μ F B 2 I x X) (hB : BrownianFamily μ F B)
    (e : Fin n ≃o I) {T : Time} (hT : 0 < T)
    (z : StrictY n) (h0 : ∀ᵐ ω ∂μ, (fun i => X (e i) 0 ω) = z.val)
    (hInt : ∀ j, Integrable (fun ω => X (e j) T ω) μ) :
    FiniteCoordinateSubGaussian μ (fun j ω => X (e j) T ω) (2*(T:ℝ)) := by
  intro j r hr
  exact hX.coordinate_gaussian_tail hB e hT z h0 j (hInt j) hr

theorem FiniteDysonSolution.finiteCoordinateSubGaussian_of_strict_start
    {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration Time m} {B X : Particles Ω} {I : Finset ℤ} {x : ℤ → ℝ} {n : ℕ}
    (hX : FiniteDysonSolution μ F B 2 I x X) (hB : BrownianFamily μ F B)
    (e : Fin n ≃o I) {T : Time} (hT : 0 < T) (hx : StrictMonoOn x (↑I:Set ℤ)) :
    FiniteCoordinateSubGaussian μ (fun j ω => X (e j) T ω) (2*(T:ℝ)) := by
  intro j r hr
  exact hX.coordinate_gaussian_tail_of_strict_start hB e hT hx j hr

theorem FiniteDysonSolution.ae_terminal_ordered
    {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
    {F : Filtration Time m} {B X : Particles Ω} {I : Finset ℤ} {x : ℤ → ℝ} {n : ℕ} {β : ℝ}
    (hX : FiniteDysonSolution μ F B β I x X) (e : Fin n ≃o I) (T : Time) :
    ∀ᵐ ω ∂μ, Monotone (fun j => X (e j) T ω) := by
  filter_upwards [hX.2] with ω hx
  intro i j hij
  rcases lt_or_eq_of_le hij with hij | rfl
  · exact (hx.2.1 T _ _ (e i).property (e j).property (e.strictMono hij)).le
  · exact le_rfl

/-- Finite Lemma 6.11 for an actual supplied β=2 SDE and its actual DPP
one-time law. The coordinate tail itself is now discharged by the checked
finite Dyson concentration theorem. -/
theorem FiniteDysonSolution.one_sided_count_moments_of_determinantal_law
    {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration Time m} {B X : Particles Ω} {I : Finset ℤ} {x : ℤ → ℝ} {n : ℕ}
    (hX : FiniteDysonSolution μ F B 2 I x X) (hB : BrownianFamily μ F B)
    (e : Fin n ≃o I) {T : Time} (hT : 0 < T)
    (z : StrictY n) (h0 : ∀ᵐ ω ∂μ, (fun i => X (e i) 0 ω) = z.val)
    (hInt : ∀ j, Integrable (fun ω => X (e j) T ω) μ)
    {S : Set ℝ} {P : ConfigurationLaw} {K : CorrelationKernel}
    (hP : Determinantal S P K) (ht : (T:ℝ) ∈ S)
    (hLaw : HasLaw (fun ω => Configuration.ofTuple (fun j => X (e j) T ω))
      (P.map (fun x => x (T:ℝ))) μ)
    {α C : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hC : 0 < C)
    (hi : ∀ u v, IntervalIntegrable (fun y => (K T y T y).re) volume u v)
    (hpos : ∀ y, 0 ≤ (K T y T y).re)
    (hden : ∀ y, (K T y T y).re ≤ C*(1+|y|^α)) :
    ∃ D : ℝ, 0 < D ∧ ∀ (p : ℕ), 1 ≤ p → ∀ L : ℝ, 1 ≤ L → ∀ s : Bool,
      (∫⁻ ξ, ENNReal.ofReal (|restartCountDiscrepancy (ξ (T:ℝ))
        (fun y => (K T y T y).re) s L|^p) ∂P) ≤
        ENNReal.ofReal (finiteOneSidedMomentConstant p (2*(T:ℝ)) α D*L^(α*(p:ℝ))) := by
  have hmeas (j : Fin n) : Measurable (fun ω => X (e j) T ω) :=
    (hX.1 _ (e j).property T).mono (F.le T) le_rfl
  have hfirst := finiteCoordinateFirstDensity_of_determinantal_hasLaw hmeas hP ht hLaw hi hpos
  obtain ⟨D, hD, hm⟩ := finite_one_sided_moments_of_coordinate_subGaussian
    (show 0 < 2*(T:ℝ) by exact mul_pos (by norm_num) hT) hα hα1 hC hmeas
    (hX.finiteCoordinateSubGaussian hB e hT z h0 hInt) hInt (hX.ae_terminal_ordered e T)
    hfirst hi hden
  refine ⟨D, hD, ?_⟩
  intro p hp L hL s
  have hstat := measurable_restartCountMoment (fun y => (K T y T y).re) s L p
  rw [← lintegral_map hstat (measurable_pi_apply (T:ℝ)), ← hLaw.lintegral_comp hstat.aemeasurable]
  exact hm p hp L hL s





theorem FiniteSimpleDysonLaw.one_sided_count_moment_of_density
    {ξ : Configuration} {P : ConfigurationLaw} (hFinite : FiniteSimpleDysonLaw ξ P)
    {S : Set ℝ} {K : CorrelationKernel} (hP : Determinantal S P K)
    {T : Time} (hT : 0 < T) (ht : (T:ℝ) ∈ S)
    {α C R : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hC : 0 < C)
    (hR : 0 ≤ R) (hsmall : 2*Real.exp (-(R^2)/(2*(T:ℝ))) ≤ 1/2)
    (hi : ∀ u v, IntervalIntegrable (fun y => (K T y T y).re) volume u v)
    (hpos : ∀ y, 0 ≤ (K T y T y).re)
    (hden : ∀ y, (K T y T y).re ≤ C*(1+|y|^α))
    {p : ℕ} (hp : 1 ≤ p) {L : ℝ} (hL : 1 ≤ L) (s : Bool) :
    (∫⁻ η, ENNReal.ofReal (|restartCountDiscrepancy (η (T:ℝ))
      (fun y => (K T y T y).re) s L|^p) ∂P) ≤
      ENNReal.ofReal (finiteOneSidedMomentConstant p (2*(T:ℝ)) α
        (8*C*(1+R)^(1+α))*L^(α*(p:ℝ))) := by
  obtain ⟨_, _, I, x, hx, _, μ, hμ, F, X, f, hB, hX, hf, hfc, hfp⟩ := hFinite
  letI : IsProbabilityMeasure μ := hμ
  let e := I.orderIsoOfFin rfl
  have hmeas (j : Fin I.card) : Measurable (fun ω => X (e j) T ω) :=
    (hX.1 _ (e j).property T).mono (F.le T) le_rfl
  have hLaw : HasLaw (fun ω => Configuration.ofTuple (fun j => X (e j) T ω))
      (P.map (fun η => η (T:ℝ))) μ := by
    refine ⟨(measurable_finiteTupleConfiguration hmeas).aemeasurable, ?_⟩
    have he : (fun ω => Configuration.ofTuple (fun j => X (e j) T ω)) =ᵐ[μ]
        (fun ω => f ω (T:ℝ)) := by
      filter_upwards [hfc] with ω hω
      apply Configuration.ext_mass
      exact (configuration_ofTuple_mass_of_orderIso e (fun i => X i T ω)).trans (hω T).symm
    calc
      _ = μ.map (fun ω => f ω (T:ℝ)) := Measure.map_congr he
      _ = (μ.map f).map (fun η => η (T:ℝ)) :=
        (Measure.map_map (measurable_pi_apply (T:ℝ)) hf).symm
      _ = _ := hfp.map_configuration_eval (show (T:ℝ) ∈ Ici 0 from T.property)
  have hfirst := finiteCoordinateFirstDensity_of_determinantal_hasLaw hmeas hP ht hLaw hi hpos
  have hsg := hX.finiteCoordinateSubGaussian_of_strict_start hB e hT hx
  let D := 8*C*(1+R)^(1+α)
  have hD : 0 < D := by dsimp [D]; positivity
  have hpack : FiniteMeanPacking (fun j => ∫ ω, X (e j) T ω ∂μ) α D :=
    fun y d hd => finite_mean_symmetric_packing_of_subGaussian hmeas hsg hR hsmall hfirst
      hi hα hα1 hC.le hden y d hd
  have hstat := measurable_restartCountMoment (fun y => (K T y T y).re) s L p
  rw [← lintegral_map hstat (measurable_pi_apply (T:ℝ)), ← hLaw.lintegral_comp hstat.aemeasurable]
  exact finite_one_sided_count_moment (show 0 < 2*(T:ℝ) by exact mul_pos (by norm_num) hT)
    hα hD hmeas hsg (fun j => hX.integrable_coordinate_of_strict_start hB e hT hx j)
    (hX.ae_terminal_ordered e T) hpack hfirst hp hL s

end
end InfiniteDyson
