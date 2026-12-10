module

public import InfiniteDyson.ConfigurationPathTightnessFromModulus

/-! Initial local counts and scalar cutoff modulus bounds imply compact
containment for the entire time prefix. The proof uses deterministic finite
chaining, so no maximal-moment or GRR assumption is hidden in the bridge. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology TopologicalSpace
open scoped ENNReal NNReal BigOperators CompactlySupported
namespace InfiniteDyson

/-- A unit local modulus bounds the total oscillation on a bounded interval
by a finite deterministic number of links. -/
theorem exists_prefix_oscillation_bound_of_unit_modulus (T : Time) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ Y : Time → ℝ,
      (∀ s ≤ T, ∀ t ≤ T, dist s t < δ → dist (Y s) (Y t) ≤ 1) →
      ∀ t ≤ T, |Y t - Y 0| ≤ (M : ℝ) := by
  let h : Time := ⟨δ / 2, by positivity⟩
  have hh : 0 < (h : ℝ) := by change 0 < δ / 2; linarith
  obtain ⟨M, hM⟩ := exists_nat_ge ((T : ℝ) / (h : ℝ))
  have hcover : T ≤ (M : Time) * h := by
    change (T : ℝ) ≤ (M : ℝ) * (h : ℝ)
    exact (div_le_iff₀ hh).mp hM
  refine ⟨M, fun Y hY t ht => ?_⟩
  let u : ℕ → Time := fun k => min ((k : Time) * h) t
  have hdist (k : ℕ) : dist (u k) (u (k + 1)) < δ := by
    have hd := fourthMoment_dist_min_le t ((k : Time) * h) (((k + 1 : ℕ) : Time) * h)
    have he : dist ((k : Time) * h) (((k + 1 : ℕ) : Time) * h) = (h : ℝ) := by
      rw [NNReal.dist_eq]
      push_cast
      rw [show (k : ℝ) * (h : ℝ) - ((k : ℝ) + 1) * (h : ℝ) = -(h : ℝ) by ring,
        abs_neg, abs_of_nonneg hh.le]
    exact (hd.trans_eq he).trans_lt (by change δ / 2 < δ; linarith)
  have hchain := dist_le_range_sum_of_dist_le (f := fun k => Y (u k)) (n := M)
    (d := fun _ => (1 : ℝ)) (fun {k} hk =>
      hY _ ((min_le_right _ _).trans ht) _ ((min_le_right _ _).trans ht) (hdist k))
  have hu0 : u 0 = 0 := by simp [u]
  have huM : u M = t := min_eq_right (ht.trans hcover)
  rw [hu0, huM] at hchain
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Real.dist_eq, abs_sub_comm] using hchain

/-- A nonnegative compact cutoff that dominates one on a window controls
its actual particle count, retaining all multiplicities. -/
theorem Configuration.mass_le_vagueTest_cutoff (ξ : Configuration) (χ : C_c(ℝ, ℝ))
    (hχ0 : ∀ u, 0 ≤ χ u) {W : Set ℝ} (hχ1 : ∀ u ∈ W, 1 ≤ χ u) :
    ξ.mass W ≤ ENNReal.ofReal (vagueTest χ ξ) := by
  let : IsLocallyFiniteMeasure ξ.mass := ξ.locallyFinite
  exact (χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport).measure_le_integral
    (Eventually.of_forall hχ0) hχ1

/-- Uniform initial local counts give a finite bound for each compact test
evaluation at time zero. No finite total mass is required. -/
theorem exists_uniform_initial_vagueTest_bound_of_counts {ι : Type*}
    (P : ι → ConfigurationPathLaw) (B : ℕ → ℕ)
    (hinit : ∀ i n, ∀ᵐ x : ConfigurationPath ∂P i,
      (x 0).mass (Configuration.countWindow n) ≤ (B n : ℝ≥0∞))
    (χ : C_c(ℝ, ℝ)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ᵐ x : ConfigurationPath ∂P i,
      vagueTest χ (x 0) ≤ C := by
  obtain ⟨R, hR⟩ := χ.hasCompactSupport.isBounded.exists_norm_le
  obtain ⟨m, hm⟩ := exists_nat_gt R
  have hsupp : Function.support χ ⊆ Configuration.countWindow m := by
    intro u hu
    have h := hR u (subset_tsupport χ hu)
    apply abs_le.mp
    change |u| ≤ (m : ℝ) + 1
    have hh : |u| ≤ R := by simpa only [Real.norm_eq_abs] using h
    linarith
  obtain ⟨D, hD⟩ := (χ.hasCompactSupport.isCompact_range χ.continuous).isBounded.exists_norm_le
  have hD0 : 0 ≤ D := (norm_nonneg (χ 0)).trans (hD _ (mem_range_self 0))
  refine ⟨D * (B m : ℝ), by positivity, fun i => ?_⟩
  filter_upwards [hinit i m] with x hx
  have hfinite : (x 0).mass (Configuration.countWindow m) < ⊤ :=
    hx.trans_lt (by simp)
  have he : (∫ u in Configuration.countWindow m, χ u ∂(x 0).mass) = vagueTest χ (x 0) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
      by_contra hh
      exact hu (hsupp hh))
  rw [← he]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  apply (norm_setIntegral_le_of_norm_le_const hfinite (fun u _ => hD _ (mem_range_self u))).trans
  exact mul_le_mul_of_nonneg_left (by
    simpa only [measureReal_def, ENNReal.toReal_natCast] using
      ENNReal.toReal_mono (by simp : (B m : ℝ≥0∞) ≠ ⊤) hx) hD0

/-- Initial local counts and scalar compact-cutoff modulus probabilities
imply compact containment for the full prefix. This discharges the count
premise of the path tightness theorem without assuming a maximal moment. -/
theorem configurationPath_count_probability_of_initial_counts_and_cutoff_moduli {ι : Type*}
    (P : ι → ConfigurationPathLaw) (B : ℕ → ℕ)
    (hinit : ∀ i n, ∀ᵐ x : ConfigurationPath ∂P i,
      (x 0).mass (Configuration.countWindow n) ≤ (B n : ℝ≥0∞))
    (χ : ℕ → C_c(ℝ, ℝ)) (hχ0 : ∀ n u, 0 ≤ χ n u)
    (hχ1 : ∀ n u, u ∈ Configuration.countWindow n → 1 ≤ χ n u)
    (hmod : ∀ N n : ℕ, ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ i,
      P i (pathModulusBad (fun t (x : ConfigurationPath) => vagueTest (χ n) (x t))
        (N : Time) δ 1) ≤ ENNReal.ofReal η) :
    ∀ N n : ℕ, ∀ η : ℝ, 0 < η → ∃ M : ℕ,
      ∀ i, P i (configurationPathCountBad N n M) ≤ ENNReal.ofReal η := by
  intro N n η hη
  obtain ⟨C, hC, hCinit⟩ := exists_uniform_initial_vagueTest_bound_of_counts P B hinit (χ n)
  obtain ⟨δ, hδ, hd⟩ := hmod N n η hη
  obtain ⟨L, hL⟩ := exists_prefix_oscillation_bound_of_unit_modulus (N : Time) hδ
  obtain ⟨M, hM⟩ := exists_nat_ge (C + (L : ℝ))
  refine ⟨M, fun i => le_trans (measure_mono_ae ?_) (hd i)⟩
  filter_upwards [hCinit i] with x hx hbad
  by_contra hnot
  obtain ⟨t, ht, hlarge⟩ := hbad
  have hunit (s : Time) (hs : s ≤ N) (t : Time) (ht : t ≤ N) (hst : dist s t < δ) :
      dist (vagueTest (χ n) (x s)) (vagueTest (χ n) (x t)) ≤ 1 := by
    apply le_of_not_gt
    intro hinc
    exact hnot ⟨s, hs, t, ht, hst, hinc⟩
  have hosc := hL (fun t => vagueTest (χ n) (x t)) hunit t ht
  have hv : vagueTest (χ n) (x t) ≤ (M : ℝ) := by
    linarith [le_abs_self (vagueTest (χ n) (x t) - vagueTest (χ n) (x 0))]
  have hmass := (x t).mass_le_vagueTest_cutoff (χ n) (hχ0 n) (hχ1 n)
  exact (not_lt_of_ge (hmass.trans (by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hv))) hlarge

/-- Initial local counts, compact-cutoff modulus probabilities and the
countable scalar-coordinate modulus probabilities imply path tightness.
Every compact-containment and Ascoli obligation is proved internally. -/
theorem isTight_configurationPathLaws_of_initial_counts_and_scalar_moduli {ι : Type*}
    (P : ι → ConfigurationPathLaw) (B : ℕ → ℕ)
    (hinit : ∀ i n, ∀ᵐ x : ConfigurationPath ∂P i,
      (x 0).mass (Configuration.countWindow n) ≤ (B n : ℝ≥0∞))
    (χ : ℕ → C_c(ℝ, ℝ)) (hχ0 : ∀ n u, 0 ≤ χ n u)
    (hχ1 : ∀ n u, u ∈ Configuration.countWindow n → 1 ≤ χ n u)
    (hcut : ∀ N n : ℕ, ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ i,
      P i (pathModulusBad (fun t (x : ConfigurationPath) => vagueTest (χ n) (x t))
        (N : Time) δ 1) ≤ ENNReal.ofReal η)
    (hmod : ∀ j : CountTestIndex, ∀ N : ℕ, ∀ ε η : ℝ, 0 < ε → 0 < η →
      ∃ δ > 0, ∀ i, P i (pathModulusBad
        (fun t (x : ConfigurationPath) => countCoordinates (x t) j) (N : Time) δ ε) ≤ ENNReal.ofReal η) :
    IsTightMeasureSet (range P) :=
  isTight_configurationPathLaws_of_count_and_modulus_probability P
    (configurationPath_count_probability_of_initial_counts_and_cutoff_moduli P B hinit χ hχ0 hχ1 hcut) hmod

/-- A continuous scalar configuration statistic with common fourth increment
moments supplies the needed prefix modulus probabilities automatically. -/
theorem scalar_configurationPath_modulus_probability_of_fourthMoments {ι : Type*}
    (P : ι → ConfigurationPathLaw) [∀ i, IsFiniteMeasure (P i)]
    (f : Configuration → ℝ) (hf : Continuous f) (N : ℕ)
    (C : ℝ) (hC : 0 ≤ C)
    (hi : ∀ i, ∀ s ≤ (N : Time), ∀ t ≤ (N : Time),
      Integrable (fun x : ConfigurationPath => (f (x t) - f (x s)) ^ 4) (P i))
    (hb : ∀ i, ∀ s ≤ (N : Time), ∀ t ≤ (N : Time),
      (∫ x : ConfigurationPath, (f (x t) - f (x s)) ^ 4 ∂P i) ≤ C * dist s t ^ 2)
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ i, P i (pathModulusBad (fun t (x : ConfigurationPath) => f (x t))
      (N : Time) δ ε) ≤ ENNReal.ofReal η := by
  have hc (i) : ∀ᵐ x : ConfigurationPath ∂P i, ContinuousOn
      (fun t : Time => f (x t)) (Icc 0 (N : Time)) :=
    Eventually.of_forall fun x => (hf.comp x.continuous).continuousOn
  obtain ⟨δ, hδ, hd⟩ := uniform_path_modulus_in_probability_of_fourthMoment P
    (fun _ t x => f (x t)) (N : Time) C hC hc hi hb ε η hε hη
  exact ⟨δ, hδ, fun i => (hd i).le⟩

/-- Uniform initial local counts and the verified scalar fourth moments
imply tightness of continuous configuration paths. The constants may depend
on the statistic and the time horizon, uniformly over the law family. -/
theorem isTight_configurationPathLaws_of_initial_counts_and_fourthMoments {ι : Type*}
    (P : ι → ConfigurationPathLaw) [∀ i, IsFiniteMeasure (P i)] (B : ℕ → ℕ)
    (hinit : ∀ i n, ∀ᵐ x : ConfigurationPath ∂P i,
      (x 0).mass (Configuration.countWindow n) ≤ (B n : ℝ≥0∞))
    (χ : ℕ → C_c(ℝ, ℝ)) (hχ0 : ∀ n u, 0 ≤ χ n u)
    (hχ1 : ∀ n u, u ∈ Configuration.countWindow n → 1 ≤ χ n u)
    (hcutMom : ∀ N n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      (∀ i, ∀ s ≤ (N : Time), ∀ t ≤ (N : Time), Integrable (fun x : ConfigurationPath =>
        (vagueTest (χ n) (x t) - vagueTest (χ n) (x s)) ^ 4) (P i)) ∧
      (∀ i, ∀ s ≤ (N : Time), ∀ t ≤ (N : Time),
        (∫ x : ConfigurationPath, (vagueTest (χ n) (x t) - vagueTest (χ n) (x s)) ^ 4 ∂P i) ≤
          C * dist s t ^ 2))
    (hcoordMom : ∀ j : CountTestIndex, ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      (∀ i, ∀ s ≤ (N : Time), ∀ t ≤ (N : Time), Integrable (fun x : ConfigurationPath =>
        (countCoordinates (x t) j - countCoordinates (x s) j) ^ 4) (P i)) ∧
      (∀ i, ∀ s ≤ (N : Time), ∀ t ≤ (N : Time),
        (∫ x : ConfigurationPath, (countCoordinates (x t) j - countCoordinates (x s) j) ^ 4 ∂P i) ≤
          C * dist s t ^ 2)) : IsTightMeasureSet (range P) := by
  apply isTight_configurationPathLaws_of_initial_counts_and_scalar_moduli P B hinit χ hχ0 hχ1
  · intro N n η hη
    obtain ⟨C, hC, hi, hb⟩ := hcutMom N n
    exact scalar_configurationPath_modulus_probability_of_fourthMoments P (vagueTest (χ n))
      (continuous_vagueTest _) N C hC hi hb 1 η zero_lt_one hη
  · intro j N ε η hε hη
    obtain ⟨C, hC, hi, hb⟩ := hcoordMom j N
    exact scalar_configurationPath_modulus_probability_of_fourthMoments P
      (fun ξ => countCoordinates ξ j) (continuous_countCoordinates_eval j) N C hC hi hb ε η hε hη

end InfiniteDyson
