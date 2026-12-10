module

public import InfiniteDyson.ConfigurationPathCountContainment
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-! Smooth compact tests suffice for the unchanged configuration path
compactness/tightness criteria. Uniform approximation is on a fixed spatial
window, and the approximation error is controlled by actual local counts. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology TopologicalSpace
open scoped ENNReal NNReal BigOperators CompactlySupported
namespace InfiniteDyson

/-- A fixed compactly supported smooth cutoff for the exhausting count window. -/
def configurationSmoothCutoff (n : ℕ) : C_c(ℝ, ℝ) := by
  let b : ContDiffBump (0 : ℝ) := ⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩
  exact ⟨⟨b, b.continuous⟩, b.hasCompactSupport⟩

theorem configurationSmoothCutoff_contDiff (n : ℕ) :
    ContDiff ℝ 1 (configurationSmoothCutoff n) := ContDiffBump.contDiff _

theorem configurationSmoothCutoff_nonneg (n : ℕ) (u : ℝ) :
    0 ≤ configurationSmoothCutoff n u := ContDiffBump.nonneg _

theorem configurationSmoothCutoff_one (n : ℕ) {u : ℝ}
    (hu : u ∈ Configuration.countWindow n) : configurationSmoothCutoff n u = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  change dist u 0 ≤ (n : ℝ) + 1
  simpa only [Real.dist_eq, sub_zero] using abs_le.mpr hu

/-- Every compact continuous test admits smooth compact approximations with
one common containing count window, independently of the accuracy. -/
theorem exists_compactC1_approximation_fixed_window (φ : C_c(ℝ, ℝ)) :
    ∃ m : ℕ, Function.support φ ⊆ Configuration.countWindow m ∧
      ∀ ε > 0, ∃ ψ : C_c(ℝ, ℝ), ContDiff ℝ 1 ψ ∧
        Function.support ψ ⊆ Configuration.countWindow m ∧
        ∀ u, |ψ u - φ u| ≤ ε := by
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.exists_norm_le
  obtain ⟨m, hm⟩ := exists_nat_gt R
  let b : ContDiffBump (0 : ℝ) := ⟨(m : ℝ) + 1, (m : ℝ) + 2, by positivity, by linarith⟩
  have hφb (u : ℝ) (hu : φ u ≠ 0) : b u = 1 := by
    apply b.one_of_mem_closedBall
    have h := hR u (subset_tsupport φ hu)
    change dist u 0 ≤ (m : ℝ) + 1
    have hh : |u| ≤ R := by simpa only [Real.norm_eq_abs] using h
    rw [Real.dist_eq, sub_zero]
    linarith
  refine ⟨m + 1, ?_, fun ε hε => ?_⟩
  · intro u hu
    have h := hR u (subset_tsupport φ hu)
    apply abs_le.mp
    change |u| ≤ ((m + 1 : ℕ) : ℝ) + 1
    have hh : |u| ≤ R := by simpa only [Real.norm_eq_abs] using h
    push_cast
    linarith
  · obtain ⟨g, hg, hgap⟩ := (CompactlySupportedContinuousMapClass.uniformContinuous φ).exists_contDiff_dist_le hε
    let ψ : C_c(ℝ, ℝ) := ⟨⟨fun u => b u * g u, b.continuous.mul hg.continuous⟩,
      b.hasCompactSupport.mul_right⟩
    refine ⟨ψ, (b.contDiff.mul hg).of_le (by simp), ?_, ?_⟩
    · intro u hu
      have hb : u ∈ Function.support b := by
        intro hz
        exact hu (by change b u * g u = 0; rw [hz, zero_mul])
      rw [b.support_eq] at hb
      apply abs_le.mp
      have hh : |u| < (m : ℝ) + 2 := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hb
      change |u| ≤ ((m + 1 : ℕ) : ℝ) + 1
      push_cast
      linarith
    · intro u
      have hχφ : b u * φ u = φ u := by
        by_cases hu : φ u = 0
        · simp only [hu, mul_zero]
        · rw [hφb u hu, one_mul]
      change |b u * g u - φ u| ≤ ε
      rw [← hχφ, ← mul_sub, abs_mul, abs_of_nonneg b.nonneg]
      exact (mul_le_mul b.le_one ((hgap u).le) (abs_nonneg _) zero_le_one).trans_eq (one_mul ε)

/-- A local count bound controls the error of compact test approximation. -/
theorem Configuration.abs_vagueTest_sub_le_of_window_count (ξ : Configuration)
    (φ ψ : C_c(ℝ, ℝ)) (m M : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hφ : Function.support φ ⊆ Configuration.countWindow m)
    (hψ : Function.support ψ ⊆ Configuration.countWindow m)
    (hgap : ∀ u, |φ u - ψ u| ≤ ε)
    (hcount : ξ.mass (Configuration.countWindow m) ≤ (M : ℝ≥0∞)) :
    |vagueTest φ ξ - vagueTest ψ ξ| ≤ ε * (M : ℝ) := by
  let : IsLocallyFiniteMeasure ξ.mass := ξ.locallyFinite
  have hiφ : Integrable (fun u => φ u) ξ.mass :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport (μ := ξ.mass)
  have hiψ : Integrable (fun u => ψ u) ξ.mass :=
    ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport (μ := ξ.mass)
  change |(∫ u, φ u ∂ξ.mass) - ∫ u, ψ u ∂ξ.mass| ≤ _
  rw [← integral_sub hiφ hiψ]
  have he : (∫ u in Configuration.countWindow m, φ u - ψ u ∂ξ.mass) =
      ∫ u, φ u - ψ u ∂ξ.mass :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
      have hφ0 : φ u = 0 := by by_contra h; exact hu (hφ h)
      have hψ0 : ψ u = 0 := by by_contra h; exact hu (hψ h)
      rw [hφ0, hψ0, sub_self])
  rw [← he, ← Real.norm_eq_abs]
  apply (norm_setIntegral_le_of_norm_le_const (hcount.trans_lt (by simp))
    (fun u _ => by simpa only [Real.norm_eq_abs] using hgap u)).trans
  have hm : ξ.mass.real (Configuration.countWindow m) ≤ (M : ℝ) := by
    change (ξ.mass (Configuration.countWindow m)).toReal ≤ (M : ℝ)
    simpa only [ENNReal.toReal_natCast] using
      (ENNReal.toReal_mono (by simp : (M : ℝ≥0∞) ≠ ⊤) hcount)
  exact mul_le_mul_of_nonneg_left hm hε

/-- Smooth-test modulus probabilities extend to every compact continuous
test, using the already proved compact containment to control approximation. -/
theorem compactTest_modulus_probability_of_compactC1 {ι : Type*}
    (P : ι → ConfigurationPathLaw)
    (hcount : ∀ N n : ℕ, ∀ η : ℝ, 0 < η → ∃ M : ℕ,
      ∀ i, P i (configurationPathCountBad N n M) ≤ ENNReal.ofReal η)
    (hsmooth : ∀ ψ : C_c(ℝ, ℝ), ContDiff ℝ 1 ψ → ∀ N : ℕ, ∀ ε η : ℝ,
      0 < ε → 0 < η → ∃ δ > 0, ∀ i,
        P i (pathModulusBad (fun t (x : ConfigurationPath) => vagueTest ψ (x t))
          (N : Time) δ ε) ≤ ENNReal.ofReal η)
    (φ : C_c(ℝ, ℝ)) (N : ℕ) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ i, P i (pathModulusBad (fun t (x : ConfigurationPath) => vagueTest φ (x t))
      (N : Time) δ ε) ≤ ENNReal.ofReal η := by
  obtain ⟨m, hφm, happ⟩ := exists_compactC1_approximation_fixed_window φ
  obtain ⟨M, hM⟩ := hcount N m (η / 2) (half_pos hη)
  let e : ℝ := ε / (8 * ((M : ℝ) + 1))
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨ψ, hψ, hψm, hgap⟩ := happ e he
  obtain ⟨δ, hδ, hd⟩ := hsmooth ψ hψ N (ε / 2) (η / 2) (half_pos hε) (half_pos hη)
  have hsmall : e * (M : ℝ) ≤ ε / 8 := by
    calc
      _ ≤ e * ((M : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) he.le
      _ = ε / 8 := by dsimp [e]; field_simp
  refine ⟨δ, hδ, fun i => ?_⟩
  have hsub : pathModulusBad (fun t (x : ConfigurationPath) => vagueTest φ (x t))
      (N : Time) δ ε ⊆ configurationPathCountBad N m M ∪
      pathModulusBad (fun t (x : ConfigurationPath) => vagueTest ψ (x t))
        (N : Time) δ (ε / 2) := by
    intro x hx
    by_contra hn
    have hc : x ∉ configurationPathCountBad N m M := fun h => hn (Or.inl h)
    have hm : x ∉ pathModulusBad (fun t (x : ConfigurationPath) => vagueTest ψ (x t))
        (N : Time) δ (ε / 2) := fun h => hn (Or.inr h)
    obtain ⟨s, hs, t, ht, hst, hlarge⟩ := hx
    have hcnt (u : Time) (hu : u ≤ N) : (x u).mass (Configuration.countWindow m) ≤ (M : ℝ≥0∞) :=
      le_of_not_gt fun h => hc ⟨u, hu, h⟩
    have herr (u : Time) (hu : u ≤ N) : dist (vagueTest φ (x u)) (vagueTest ψ (x u)) ≤ e * (M : ℝ) := by
      rw [Real.dist_eq]
      exact (x u).abs_vagueTest_sub_le_of_window_count φ ψ m M he.le hφm hψm
        (fun v => by simpa only [abs_sub_comm] using hgap v) (hcnt u hu)
    have hmid : dist (vagueTest ψ (x s)) (vagueTest ψ (x t)) ≤ ε / 2 :=
      le_of_not_gt fun h => hm ⟨s, hs, t, ht, hst, h⟩
    have htri := dist_triangle4 (vagueTest φ (x s)) (vagueTest ψ (x s))
      (vagueTest ψ (x t)) (vagueTest φ (x t))
    have htErr := herr t ht
    rw [dist_comm] at htErr
    linarith [herr s hs]
  calc
    _ ≤ P i (configurationPathCountBad N m M ∪
        pathModulusBad (fun t (x : ConfigurationPath) => vagueTest ψ (x t))
          (N : Time) δ (ε / 2)) := measure_mono hsub
    _ ≤ P i (configurationPathCountBad N m M) +
        P i (pathModulusBad (fun t (x : ConfigurationPath) => vagueTest ψ (x t))
          (N : Time) δ (ε / 2)) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add (hM i) (hd i)
    _ = _ := by rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le]; congr 1; ring

/-- The source's exact scalar input is sufficient: compactly supported `C¹`
fourth increment moments and uniform initial local counts imply tightness in
`C(Time, Configuration)`. No moments for nonsmooth determining tests, maximal
moment bounds, compact-containment, or Ascoli assumptions remain. -/
theorem isTight_configurationPathLaws_of_initial_counts_and_compactC1_fourthMoments {ι : Type*}
    (P : ι → ConfigurationPathLaw) [∀ i, IsFiniteMeasure (P i)] (B : ℕ → ℕ)
    (hinit : ∀ i n, ∀ᵐ x : ConfigurationPath ∂P i,
      (x 0).mass (Configuration.countWindow n) ≤ (B n : ℝ≥0∞))
    (hmom : ∀ φ : C_c(ℝ, ℝ), ContDiff ℝ 1 φ → ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      (∀ i, ∀ s ≤ (N : Time), ∀ t ≤ (N : Time), Integrable (fun x : ConfigurationPath =>
        (vagueTest φ (x t) - vagueTest φ (x s)) ^ 4) (P i)) ∧
      (∀ i, ∀ s ≤ (N : Time), ∀ t ≤ (N : Time),
        (∫ x : ConfigurationPath, (vagueTest φ (x t) - vagueTest φ (x s)) ^ 4 ∂P i) ≤
          C * dist s t ^ 2)) : IsTightMeasureSet (range P) := by
  have hsmooth (φ : C_c(ℝ, ℝ)) (hφ : ContDiff ℝ 1 φ) (N : ℕ) (ε η : ℝ)
      (hε : 0 < ε) (hη : 0 < η) : ∃ δ > 0, ∀ i,
      P i (pathModulusBad (fun t (x : ConfigurationPath) => vagueTest φ (x t))
        (N : Time) δ ε) ≤ ENNReal.ofReal η := by
    obtain ⟨C, hC, hi, hb⟩ := hmom φ hφ N
    exact scalar_configurationPath_modulus_probability_of_fourthMoments P (vagueTest φ)
      (continuous_vagueTest φ) N C hC hi hb ε η hε hη
  have hcount := configurationPath_count_probability_of_initial_counts_and_cutoff_moduli P B hinit
    configurationSmoothCutoff configurationSmoothCutoff_nonneg
    (fun n u hu => (configurationSmoothCutoff_one n hu).ge)
    (fun N n η hη => hsmooth _ (configurationSmoothCutoff_contDiff n) N 1 η zero_lt_one hη)
  apply isTight_configurationPathLaws_of_count_and_modulus_probability P hcount
  intro j N ε η hε hη
  obtain ⟨φ, hφ⟩ := countCoordinates_has_compactTest j
  simpa only [hφ] using compactTest_modulus_probability_of_compactC1 P hcount hsmooth φ N ε η hε hη

end InfiniteDyson
