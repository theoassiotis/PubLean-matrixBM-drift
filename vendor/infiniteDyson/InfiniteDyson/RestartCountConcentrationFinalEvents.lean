module

public import InfiniteDyson.RestartCountConcentrationLawAssembly

/-! Assembly of the finite and limiting discrepancy events required by
the checked reciprocal-parameter passage in Assiotis–Li,
arXiv:2609.26386v1, Lemmas 6.14–6.17. The limiting moment is derived by
Fatou from the actual coupling, rather than supplied as concentration. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section

theorem count_configuration_events_of_finite_moments_and_coupled_limit
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : Option ℕ → ConfigurationLaw) [∀ j, IsProbabilityMeasure (P j)]
    (t : ℝ) (density : Option ℕ → ℝ → ℝ) (Z : Option ℕ → Ω → Configuration)
    (hLaw : ∀ j, HasLaw (Z j) ((P j).map (fun x => x t)) μ)
    (hvague : ∀ᵐ ω ∂μ, Tendsto (fun N => Z (some N) ω) atTop (𝓝 (Z none ω)))
    (hno : ∀ z : ℝ, ∀ᵐ ω ∂μ, (Z none ω).mass {z} = 0)
    {p : ℕ} {α δ q C D : ℝ}
    (hα : 0 ≤ α) (hαδ : α ≤ δ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hi : ∀ j a b, IntervalIntegrable (density j) volume a b)
    (hpos : ∀ j x, 0 ≤ density j x) (hden : ∀ j x, density j x ≤ D*(1+|x|^α))
    (hdecay : q-(p:ℝ)*δ < -1)
    (hmean : ∀ (n : ℕ), 1 ≤ n → ∀ s : Bool,
      Tendsto (fun N => restartOneSidedMean (density (some N)) s n) atTop
        (𝓝 (restartOneSidedMean (density none) s n)))
    (hmoment : ∀ N (n : ℕ), 1 ≤ n → ∀ s : Bool,
      (∫⁻ x, ENNReal.ofReal (|restartCountDiscrepancy (x t) (density (some N)) s n|^p) ∂P (some N)) ≤
        ENNReal.ofReal (C*(n:ℝ)^q)) :
    ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ j, ∃ E : Set Configuration, MeasurableSet E ∧
        (∀ ξ ∈ E, RestartCountDiscrepancies ξ (density j) δ A L) ∧
        ((P j).map (fun x => x t)).real Eᶜ ≤ η := by
  apply count_configuration_events_of_polynomial_moments P t density hα hαδ hC hD hi hpos hden hdecay
  intro j n hn s
  cases j with
  | some N => exact hmoment N n hn s
  | none =>
      have hm := count_moment_bound_of_coupled_vague_limit μ
        (fun N => (P (some N)).map (fun x => x t)) ((P none).map (fun x => x t))
        (fun N => Z (some N)) (Z none) (fun N => hLaw (some N)) (hLaw none)
        (fun N => density (some N)) (density none) hvague hno
        (L := n) (by positivity) s p (hmean n hn s) (fun N => by
          rw [lintegral_map (measurable_restartCountMoment (density (some N)) s n p) (measurable_pi_apply t)]
          exact hmoment N n hn s)
      rw [lintegral_map (measurable_restartCountMoment (density none) s n p) (measurable_pi_apply t)] at hm
      exact hm

/-- The source choice k(2δ−1−α)>2 is possible at every δ>(1+α)/2. -/
theorem exists_count_moment_exponent {α δ : ℝ} (hδ : (1+α)/2 < δ) :
    ∃ k : ℕ, 1 ≤ k ∧ (k:ℝ)*(1+α)-(2*k:ℕ)*δ < -1 := by
  have he : 0 < 2*δ-1-α := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (2/(2*δ-1-α)))
  have hk1 : (1:ℝ) < k := (le_max_left _ _).trans_lt hk
  have hkN : 1 ≤ k := by exact_mod_cast hk1.le
  have hke : 2 < (k:ℝ)*(2*δ-1-α) :=
    (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hk)
  refine ⟨k, hkN, ?_⟩
  push_cast
  nlinarith

/-- The exact count-good-event interface from all selected finite even
moments (6.5), the density hypotheses and an actual vague coupling. This
discharges the count-event premise in `RestartCoupledReciprocalConvergence`
for the full finite-plus-limit family, including the limiting member. -/
theorem count_configuration_events_of_finite_even_moments_and_coupling
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : Option ℕ → ConfigurationLaw) [∀ j, IsProbabilityMeasure (P j)]
    (t : ℝ) (density : Option ℕ → ℝ → ℝ) (Z : Option ℕ → Ω → Configuration)
    (hLaw : ∀ j, HasLaw (Z j) ((P j).map (fun x => x t)) μ)
    (hvague : ∀ᵐ ω ∂μ, Tendsto (fun N => Z (some N) ω) atTop (𝓝 (Z none ω)))
    (hno : ∀ z : ℝ, ∀ᵐ ω ∂μ, (Z none ω).mass {z} = 0)
    {α δ D : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hδ : (1+α)/2 < δ) (hD : 0 ≤ D)
    (hi : ∀ j a b, IntervalIntegrable (density j) volume a b)
    (hpos : ∀ j x, 0 ≤ density j x) (hden : ∀ j x, density j x ≤ D*(1+|x|^α))
    (hmean : ∀ (n : ℕ), 1 ≤ n → ∀ s : Bool,
      Tendsto (fun N => restartOneSidedMean (density (some N)) s n) atTop
        (𝓝 (restartOneSidedMean (density none) s n)))
    (hmoment : ∀ (k : ℕ), 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ N (n : ℕ), 1 ≤ n → ∀ s : Bool,
      (∫⁻ x, ENNReal.ofReal (|restartCountDiscrepancy (x t) (density (some N)) s n|^(2*k)) ∂P (some N)) ≤
        ENNReal.ofReal (C*(n:ℝ)^((k:ℝ)*(1+α)))) :
    ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ j, ∃ E : Set Configuration, MeasurableSet E ∧
        (∀ ξ ∈ E, RestartCountDiscrepancies ξ (density j) δ A L) ∧
        ((P j).map (fun x => x t)).real Eᶜ ≤ η := by
  obtain ⟨k, hk, hdecay⟩ := exists_count_moment_exponent hδ
  obtain ⟨C, hC, hm⟩ := hmoment k hk
  exact count_configuration_events_of_finite_moments_and_coupled_limit μ P t density Z hLaw hvague hno
    hα (by linarith : α ≤ δ) hC hD hi hpos hden hdecay hmean hm

/-- A single coupled subsequence suffices for the limiting Fatou estimate;
the resulting good events still cover every original finite law. -/
theorem count_configuration_events_of_finite_moments_and_subsequence_limit
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : Option ℕ → ConfigurationLaw) [∀ j, IsProbabilityMeasure (P j)]
    (t : ℝ) (density : Option ℕ → ℝ → ℝ) (ns : ℕ → ℕ)
    (Zn : ℕ → Ω → Configuration) (Z : Ω → Configuration)
    (hLawN : ∀ N, HasLaw (Zn N) ((P (some (ns N))).map (fun x => x t)) μ)
    (hLaw : HasLaw Z ((P none).map (fun x => x t)) μ)
    (hvague : ∀ᵐ ω ∂μ, Tendsto (fun N => Zn N ω) atTop (𝓝 (Z ω)))
    (hno : ∀ z : ℝ, ∀ᵐ ω ∂μ, (Z ω).mass {z} = 0)
    {p : ℕ} {α δ q C D : ℝ}
    (hα : 0 ≤ α) (hαδ : α ≤ δ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hi : ∀ j a b, IntervalIntegrable (density j) volume a b)
    (hpos : ∀ j x, 0 ≤ density j x) (hden : ∀ j x, density j x ≤ D*(1+|x|^α))
    (hdecay : q-(p:ℝ)*δ < -1)
    (hmean : ∀ (n : ℕ), 1 ≤ n → ∀ s : Bool,
      Tendsto (fun N => restartOneSidedMean (density (some (ns N))) s n) atTop
        (𝓝 (restartOneSidedMean (density none) s n)))
    (hmoment : ∀ N (n : ℕ), 1 ≤ n → ∀ s : Bool,
      (∫⁻ x, ENNReal.ofReal (|restartCountDiscrepancy (x t) (density (some N)) s n|^p) ∂P (some N)) ≤
        ENNReal.ofReal (C*(n:ℝ)^q)) :
    ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ j, ∃ E : Set Configuration, MeasurableSet E ∧
        (∀ ξ ∈ E, RestartCountDiscrepancies ξ (density j) δ A L) ∧
        ((P j).map (fun x => x t)).real Eᶜ ≤ η := by
  apply count_configuration_events_of_polynomial_moments P t density hα hαδ hC hD hi hpos hden hdecay
  intro j n hn s
  cases j with
  | some N => exact hmoment N n hn s
  | none =>
      have hm := count_moment_bound_of_coupled_vague_limit μ
        (fun N => (P (some (ns N))).map (fun x => x t)) ((P none).map (fun x => x t))
        Zn Z hLawN hLaw (fun N => density (some (ns N))) (density none) hvague hno
        (L := n) (by positivity) s p (hmean n hn s) (fun N => by
          rw [lintegral_map (measurable_restartCountMoment (density (some (ns N))) s n p) (measurable_pi_apply t)]
          exact hmoment (ns N) n hn s)
      rw [lintegral_map (measurable_restartCountMoment (density none) s n p) (measurable_pi_apply t)] at hm
      exact hm

theorem count_configuration_events_of_finite_even_moments_and_subsequence
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : Option ℕ → ConfigurationLaw) [∀ j, IsProbabilityMeasure (P j)]
    (t : ℝ) (density : Option ℕ → ℝ → ℝ) (ns : ℕ → ℕ)
    (Zn : ℕ → Ω → Configuration) (Z : Ω → Configuration)
    (hLawN : ∀ N, HasLaw (Zn N) ((P (some (ns N))).map (fun x => x t)) μ)
    (hLaw : HasLaw Z ((P none).map (fun x => x t)) μ)
    (hvague : ∀ᵐ ω ∂μ, Tendsto (fun N => Zn N ω) atTop (𝓝 (Z ω)))
    (hno : ∀ z : ℝ, ∀ᵐ ω ∂μ, (Z ω).mass {z} = 0)
    {α δ D : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hδ : (1+α)/2 < δ) (hD : 0 ≤ D)
    (hi : ∀ j a b, IntervalIntegrable (density j) volume a b)
    (hpos : ∀ j x, 0 ≤ density j x) (hden : ∀ j x, density j x ≤ D*(1+|x|^α))
    (hmean : ∀ (n : ℕ), 1 ≤ n → ∀ s : Bool,
      Tendsto (fun N => restartOneSidedMean (density (some (ns N))) s n) atTop
        (𝓝 (restartOneSidedMean (density none) s n)))
    (hmoment : ∀ (k : ℕ), 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ N (n : ℕ), 1 ≤ n → ∀ s : Bool,
      (∫⁻ x, ENNReal.ofReal (|restartCountDiscrepancy (x t) (density (some N)) s n|^(2*k)) ∂P (some N)) ≤
        ENNReal.ofReal (C*(n:ℝ)^((k:ℝ)*(1+α)))) :
    ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ j, ∃ E : Set Configuration, MeasurableSet E ∧
        (∀ ξ ∈ E, RestartCountDiscrepancies ξ (density j) δ A L) ∧
        ((P j).map (fun x => x t)).real Eᶜ ≤ η := by
  obtain ⟨k, hk, hdecay⟩ := exists_count_moment_exponent hδ
  obtain ⟨C, hC, hm⟩ := hmoment k hk
  exact count_configuration_events_of_finite_moments_and_subsequence_limit μ P t density ns Zn Z
    hLawN hLaw hvague hno hα (by linarith : α ≤ δ) hC hD hi hpos hden hdecay hmean hm

end
end InfiniteDyson
