module

public import InfiniteDyson.RestartCountConcentrationDysonAdapter
public import InfiniteDyson.RestartCountConcentrationFinalEvents

/-! Source finite law concentration and the complete count-event passage
for simple finite initial data, Assiotis–Li arXiv:2609.26386v1,
Lemmas 6.11 and 6.14. The finite coordinate concentration and first moments
are proved inputs from actual finite Dyson solutions, not hypotheses. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- The exact finite even-moment premise of the source Chebyshev step,
with a common deterministic constant independent of the finite law. -/
theorem uniform_simpleDyson_count_even_moments_of_density
    (ξ : ℕ → Configuration) (P : ℕ → ConfigurationLaw) (K : ℕ → CorrelationKernel)
    (hFinite : ∀ N, FiniteSimpleDysonLaw (ξ N) (P N))
    {S : Set ℝ} (hP : ∀ N, Determinantal S (P N) (K N))
    {T : Time} (hT : 0 < T) (ht : (T:ℝ) ∈ S)
    {α C : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hC : 0 < C)
    (hi : ∀ N u v, IntervalIntegrable (fun y => (K N T y T y).re) volume u v)
    (hpos : ∀ N y, 0 ≤ (K N T y T y).re)
    (hden : ∀ N y, (K N T y T y).re ≤ C*(1+|y|^α)) :
    ∀ (k : ℕ), 1 ≤ k → ∃ Cmoment : ℝ, 0 ≤ Cmoment ∧
      ∀ N (L : ℝ), 1 ≤ L → ∀ s : Bool,
        (∫⁻ η, ENNReal.ofReal (|restartCountDiscrepancy (η (T:ℝ))
          (fun y => (K N T y T y).re) s L|^(2*k)) ∂P N) ≤
          ENNReal.ofReal (Cmoment*L^((k:ℝ)*(1+α))) := by
  obtain ⟨R, hR, hsmall⟩ := exists_subGaussian_half_radius
    (show 0 < 2*(T:ℝ) by exact mul_pos (by norm_num) hT)
  let D := 8*C*(1+R)^(1+α)
  have hD : 0 < D := by dsimp [D]; positivity
  intro k hk
  let Cmoment := finiteOneSidedMomentConstant (2*k) (2*(T:ℝ)) α D
  have hM : 0 ≤ Cmoment := finiteOneSidedMomentConstant_nonneg _ hD.le
  refine ⟨Cmoment, hM, ?_⟩
  intro N L hL s
  have hm := (hFinite N).one_sided_count_moment_of_density (hP N) hT ht hα hα1 hC hR hsmall
    (hi N) (hpos N) (hden N) (by omega : 1 ≤ 2*k) hL s
  apply hm.trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hM
  apply Real.rpow_le_rpow_of_exponent_le hL
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- Complete measurable discrepancy-event conclusion for the original
finite-plus-limit family, from actual finite simple Dyson laws, their
given first densities and one actual vaguely convergent subsequence. -/
theorem simpleDyson_count_configuration_events_of_density_and_coupling
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : Option ℕ → ConfigurationLaw) [∀ j, IsProbabilityMeasure (P j)]
    (K : Option ℕ → CorrelationKernel) (ξ : ℕ → Configuration)
    (hFinite : ∀ N, FiniteSimpleDysonLaw (ξ N) (P (some N)))
    {S : Set ℝ} (hP : ∀ j, Determinantal S (P j) (K j))
    {T : Time} (hT : 0 < T) (ht : (T:ℝ) ∈ S)
    (ns : ℕ → ℕ) (Zn : ℕ → Ω → Configuration) (Z : Ω → Configuration)
    (hLawN : ∀ N, HasLaw (Zn N) ((P (some (ns N))).map (fun x => x (T:ℝ))) μ)
    (hLaw : HasLaw Z ((P none).map (fun x => x (T:ℝ))) μ)
    (hvague : ∀ᵐ ω ∂μ, Tendsto (fun N => Zn N ω) atTop (𝓝 (Z ω)))
    (hno : ∀ z : ℝ, ∀ᵐ ω ∂μ, (Z ω).mass {z} = 0)
    {α δ C : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hδ : (1+α)/2 < δ) (hC : 0 < C)
    (hi : ∀ j u v, IntervalIntegrable (fun y => (K j T y T y).re) volume u v)
    (hpos : ∀ j y, 0 ≤ (K j T y T y).re)
    (hden : ∀ j y, (K j T y T y).re ≤ C*(1+|y|^α))
    (hmean : ∀ (n : ℕ), 1 ≤ n → ∀ s : Bool,
      Tendsto (fun N => restartOneSidedMean (fun y => (K (some (ns N)) T y T y).re) s n) atTop
        (𝓝 (restartOneSidedMean (fun y => (K none T y T y).re) s n))) :
    ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ j, ∃ E : Set Configuration, MeasurableSet E ∧
        (∀ ζ ∈ E, RestartCountDiscrepancies ζ (fun y => (K j T y T y).re) δ A L) ∧
        ((P j).map (fun x => x (T:ℝ))).real Eᶜ ≤ η := by
  apply count_configuration_events_of_finite_even_moments_and_subsequence μ P (T:ℝ)
    (fun j y => (K j T y T y).re) ns Zn Z hLawN hLaw hvague hno
    hα hα1 hδ hC.le hi hpos hden hmean
  intro k hk
  obtain ⟨Cmoment, hM, hm⟩ := uniform_simpleDyson_count_even_moments_of_density ξ
    (fun N => P (some N)) (fun N => K (some N)) hFinite (fun N => hP (some N))
    hT ht hα hα1.le hC (fun N => hi (some N)) (fun N => hpos (some N))
    (fun N => hden (some N)) k hk
  exact ⟨Cmoment, hM, fun N n hn s => hm N n (by exact_mod_cast hn) s⟩

/-- The sharper finite moment from (6.9), before relaxing its spatial
exponent to (6.5). This includes bounded densities at every positive δ. -/
theorem uniform_simpleDyson_count_moments_of_density
    (ξ : ℕ → Configuration) (P : ℕ → ConfigurationLaw) (K : ℕ → CorrelationKernel)
    (hFinite : ∀ N, FiniteSimpleDysonLaw (ξ N) (P N))
    {S : Set ℝ} (hP : ∀ N, Determinantal S (P N) (K N))
    {T : Time} (hT : 0 < T) (ht : (T:ℝ) ∈ S)
    {α C : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hC : 0 < C)
    (hi : ∀ N u v, IntervalIntegrable (fun y => (K N T y T y).re) volume u v)
    (hpos : ∀ N y, 0 ≤ (K N T y T y).re)
    (hden : ∀ N y, (K N T y T y).re ≤ C*(1+|y|^α)) :
    ∀ (p : ℕ), 1 ≤ p → ∃ Cmoment : ℝ, 0 ≤ Cmoment ∧
      ∀ N (L : ℝ), 1 ≤ L → ∀ s : Bool,
        (∫⁻ η, ENNReal.ofReal (|restartCountDiscrepancy (η (T:ℝ))
          (fun y => (K N T y T y).re) s L|^p) ∂P N) ≤
          ENNReal.ofReal (Cmoment*L^(α*p)) := by
  obtain ⟨R, hR, hsmall⟩ := exists_subGaussian_half_radius
    (show 0 < 2*(T:ℝ) by exact mul_pos (by norm_num) hT)
  let D := 8*C*(1+R)^(1+α)
  have hD : 0 < D := by dsimp [D]; positivity
  intro p hp
  refine ⟨finiteOneSidedMomentConstant p (2*(T:ℝ)) α D,
    finiteOneSidedMomentConstant_nonneg _ hD.le, ?_⟩
  intro N L hL s
  exact (hFinite N).one_sided_count_moment_of_density (hP N) hT ht hα hα1 hC hR hsmall
    (hi N) (hpos N) (hden N) hp hL s

/-- Sharp count-event form using the moment exponent αp. In particular
bounded densities allow δ=1/2, as in the spaced symmetric restart criterion. -/
theorem simpleDyson_count_configuration_events_of_density_and_coupling_sharp
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : Option ℕ → ConfigurationLaw) [∀ j, IsProbabilityMeasure (P j)]
    (K : Option ℕ → CorrelationKernel) (ξ : ℕ → Configuration)
    (hFinite : ∀ N, FiniteSimpleDysonLaw (ξ N) (P (some N)))
    {S : Set ℝ} (hP : ∀ j, Determinantal S (P j) (K j))
    {T : Time} (hT : 0 < T) (ht : (T:ℝ) ∈ S)
    (ns : ℕ → ℕ) (Zn : ℕ → Ω → Configuration) (Z : Ω → Configuration)
    (hLawN : ∀ N, HasLaw (Zn N) ((P (some (ns N))).map (fun x => x (T:ℝ))) μ)
    (hLaw : HasLaw Z ((P none).map (fun x => x (T:ℝ))) μ)
    (hvague : ∀ᵐ ω ∂μ, Tendsto (fun N => Zn N ω) atTop (𝓝 (Z ω)))
    (hno : ∀ z : ℝ, ∀ᵐ ω ∂μ, (Z ω).mass {z} = 0)
    {α δ C : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hδ : α < δ) (hC : 0 < C)
    (hi : ∀ j u v, IntervalIntegrable (fun y => (K j T y T y).re) volume u v)
    (hpos : ∀ j y, 0 ≤ (K j T y T y).re)
    (hden : ∀ j y, (K j T y T y).re ≤ C*(1+|y|^α))
    (hmean : ∀ (n : ℕ), 1 ≤ n → ∀ s : Bool,
      Tendsto (fun N => restartOneSidedMean (fun y => (K (some (ns N)) T y T y).re) s n) atTop
        (𝓝 (restartOneSidedMean (fun y => (K none T y T y).re) s n))) :
    ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ j, ∃ E : Set Configuration, MeasurableSet E ∧
        (∀ ζ ∈ E, RestartCountDiscrepancies ζ (fun y => (K j T y T y).re) δ A L) ∧
        ((P j).map (fun x => x (T:ℝ))).real Eᶜ ≤ η := by
  obtain ⟨p, hp⟩ := exists_nat_gt (max 1 (2/(δ-α)))
  have hp1 : (1:ℝ) < p := (le_max_left _ _).trans_lt hp
  have hpN : 1 ≤ p := by exact_mod_cast hp1.le
  have hpd : 2 < (p:ℝ)*(δ-α) :=
    (div_lt_iff₀ (sub_pos.mpr hδ)).mp ((le_max_right _ _).trans_lt hp)
  obtain ⟨Cmoment, hM, hm⟩ := uniform_simpleDyson_count_moments_of_density ξ
    (fun N => P (some N)) (fun N => K (some N)) hFinite (fun N => hP (some N))
    hT ht hα hα1 hC (fun N => hi (some N)) (fun N => hpos (some N))
    (fun N => hden (some N)) p hpN
  apply count_configuration_events_of_finite_moments_and_subsequence_limit μ P (T:ℝ)
    (fun j y => (K j T y T y).re) ns Zn Z hLawN hLaw hvague hno
    hα hδ.le hM hC.le hi hpos hden (q := α*p) (by nlinarith) hmean
  exact fun N n hn s => hm N n (by exact_mod_cast hn) s

end
end InfiniteDyson
