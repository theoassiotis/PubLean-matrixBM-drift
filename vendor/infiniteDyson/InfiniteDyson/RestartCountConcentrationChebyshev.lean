module

public import InfiniteDyson.RestartCountConcentrationMoments

/-! The Chebyshev and summability step in Assiotis–Li,
arXiv:2609.26386v1, Lemma 6.14. This turns the actual centered-count
moment estimate into the exact measurable one-time count-event interface. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section

theorem measure_abs_gt_le_moment_div
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {f : Ω → ℝ}
    (hf : Measurable f) {p : ℕ} {r : ℝ} (hr : 0 < r) :
    μ {ω | r < |f ω|} ≤ (∫⁻ ω, ENNReal.ofReal (|f ω|^p) ∂μ) / ENNReal.ofReal (r^p) := by
  have hsub : {ω | r < |f ω|} ⊆ {ω | ENNReal.ofReal (r^p) ≤ ENNReal.ofReal (|f ω|^p)} := by
    intro ω hω
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.le hω.le p)
  exact (measure_mono hsub).trans (meas_ge_le_lintegral_div
    (((continuous_abs.measurable.comp hf).pow_const p).ennreal_ofReal.aemeasurable)
    (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hr p))) ENNReal.ofReal_ne_top)

/-- Uniform centered moments with polynomial exponent q imply the source
integer tail estimate. The value at zero is harmless and is bounded by one. -/
theorem integer_count_tail_le_of_polynomial_moments
    {ι : Type*} (P : ι → ConfigurationLaw) [∀ j, IsProbabilityMeasure (P j)]
    (t : ℝ) (density : ι → ℝ → ℝ) {p : ℕ} {δ q C : ℝ} (hC : 0 ≤ C)
    (hmoment : ∀ j (n : ℕ), 1 ≤ n → ∀ s : Bool,
      (∫⁻ x, ENNReal.ofReal (|restartCountDiscrepancy (x t) (density j) s n|^p) ∂P j) ≤
        ENNReal.ofReal (C*(n:ℝ)^q)) :
    ∀ j (n : ℕ) (s : Bool),
      P j {x | (n:ℝ)^δ < |restartCountDiscrepancy (x t) (density j) s n|} ≤
        ENNReal.ofReal (if n = 0 then 1 else C*(n:ℝ)^(q-(p:ℝ)*δ)) := by
  intro j n s
  by_cases hn : n = 0
  · subst n
    simp only [↓reduceIte, ENNReal.ofReal_one]
    exact prob_le_one
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hpow : 0 < (n:ℝ)^δ := Real.rpow_pos_of_pos hn0 δ
  rw [ite_eq_right hn]
  calc
    _ ≤ (∫⁻ x, ENNReal.ofReal (|restartCountDiscrepancy (x t) (density j) s n|^p) ∂P j) /
        ENNReal.ofReal (((n:ℝ)^δ)^p) :=
      measure_abs_gt_le_moment_div (P j)
        ((measurable_restartCountDiscrepancy (density j) s n).comp (measurable_pi_apply t)) hpow
    _ ≤ ENNReal.ofReal (C*(n:ℝ)^q) / ENNReal.ofReal (((n:ℝ)^δ)^p) :=
      ENNReal.div_le_div_right (hmoment j n hn1 s) _
    _ = _ := by
      rw [← ENNReal.ofReal_div_of_pos (pow_pos hpow p)]
      congr 1
      rw [← Real.rpow_natCast ((n:ℝ)^δ) p, ← Real.rpow_mul hn0.le,
        Real.rpow_sub hn0, mul_comm δ (p:ℝ)]
      ring

theorem summable_count_integer_tail {p : ℕ} {δ q C : ℝ}
    (hdecay : q-(p:ℝ)*δ < -1) :
    Summable (fun n : ℕ => if n = 0 then 1 else C*(n:ℝ)^(q-(p:ℝ)*δ)) := by
  apply (summable_nat_add_iff 1).mp
  have hs := ((Real.summable_nat_rpow.mpr hdecay).mul_left C)
  have hh := (summable_nat_add_iff 1).mpr hs
  simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] using hh

/-- A checked consumer of the source polynomial moment estimate (6.5).
The output is stated on one-time configuration laws and includes the
limiting member whenever the same moment estimate has been transported. -/
theorem count_configuration_events_of_polynomial_moments
    {ι : Type*} (P : ι → ConfigurationLaw) [∀ j, IsProbabilityMeasure (P j)]
    (t : ℝ) (density : ι → ℝ → ℝ) {p : ℕ} {α δ q C D : ℝ}
    (hα : 0 ≤ α) (hαδ : α ≤ δ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hi : ∀ j a b, IntervalIntegrable (density j) volume a b)
    (hpos : ∀ j x, 0 ≤ density j x) (hden : ∀ j x, density j x ≤ D*(1+|x|^α))
    (hdecay : q-(p:ℝ)*δ < -1)
    (hmoment : ∀ j (n : ℕ), 1 ≤ n → ∀ s : Bool,
      (∫⁻ x, ENNReal.ofReal (|restartCountDiscrepancy (x t) (density j) s n|^p) ∂P j) ≤
        ENNReal.ofReal (C*(n:ℝ)^q)) :
    ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ j, ∃ E : Set Configuration, MeasurableSet E ∧
        (∀ ξ ∈ E, RestartCountDiscrepancies ξ (density j) δ A L) ∧
        ((P j).map (fun x => x t)).real Eᶜ ≤ η := by
  apply count_discrepancy_configuration_events_of_density_and_integer_tails
    P t density hα hαδ hD hi hpos hden
    (b := fun n => if n = 0 then 1 else C*(n:ℝ)^(q-(p:ℝ)*δ))
  · intro n
    split_ifs <;> positivity
  · exact summable_count_integer_tail hdecay
  · exact integer_count_tail_le_of_polynomial_moments P t density hC hmoment

end
end InfiniteDyson
