module

public import InfiniteDyson.ConfigurationPathInitialData
public import InfiniteDyson.ConfigurationPathMomentTransfer
public import InfiniteDyson.ConfigurationPathSmoothTests
public import InfiniteDyson.ConfigurationPathWeakIdentification
public import InfiniteDyson.FiniteDysonContinuousVersion

/-! Tightness and passage from finite truncations in Theorem 4.1. -/

@[expose] public section

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal ENNReal CompactlySupported Topology

namespace InfiniteDyson

private theorem time_dist_of_le {s t : Time} (hst : s ≤ t) :
    dist s t = ((t - s : Time) : ℝ) := by
  rw [dist_comm, NNReal.dist_eq, NNReal.coe_sub hst,
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hst))]

theorem isTight_configurationPathLaws_of_continuousVersions
    {ι : Type*} (P : ι → ConfigurationLaw) (Q : ι → ConfigurationPathLaw)
    (η : ι → Configuration) (K : ι → CorrelationKernel)
    (hQ : ∀ i, ContinuousVersion (P i) (Q i) (η i))
    (hP : ∀ i, Determinantal (Ioi 0) (P i) (K i))
    (B : ℕ → ℕ) (hB : ∀ i n, (η i).mass (Configuration.countWindow n) ≤ (B n : ℝ≥0∞))
    (hMom : ∀ (φ : C_c(ℝ, ℝ)), ContDiff ℝ 1 φ → ∀ T : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ i (s t : Time), s ≤ t → t ≤ T →
        (∫ x, |finiteSourceStatistic (η i) φ t x - finiteSourceStatistic (η i) φ s x| ^ 4 ∂P i) ≤
          C * ((t - s : Time) : ℝ) ^ 2) :
    IsTightMeasureSet (range Q) := by
  have (i : ι) : IsProbabilityMeasure (Q i) := (hQ i).1
  apply isTight_configurationPathLaws_of_initial_counts_and_compactC1_fourthMoments Q B
  · intro i n
    filter_upwards [(hQ i).2.1] with x hx
    rw [hx]
    exact hB i n
  · intro φ hφ T
    obtain ⟨C, hC, hbound⟩ := hMom φ hφ T
    have heven : Even 4 := ⟨2, by decide⟩
    have hf (i : ι) (s t : Time) :
        Integrable (fun x : ConfigurationPath => (vagueTest φ (x t) - vagueTest φ (x s)) ^ 4) (Q i) := by
      have hi := (hQ i).integrable_statistic_increment_abs_pow_iff φ s t 4 |>.mpr
        ((hP i).integrable_finiteSourceStatistic_increment_pow (η i) φ s t
          (fun hs => by exact_mod_cast pos_iff_ne_zero.mpr hs)
          (fun ht => by exact_mod_cast pos_iff_ne_zero.mpr ht) (by decide))
      simpa only [heven.pow_abs] using hi
    have hg (i : ι) (s t : Time) (hst : s ≤ t) (ht : t ≤ T) :
        (∫ x : ConfigurationPath, (vagueTest φ (x t) - vagueTest φ (x s)) ^ 4 ∂Q i) ≤
          C * dist s t ^ 2 := by
      have he : (∫ x : ConfigurationPath, (vagueTest φ (x t) - vagueTest φ (x s)) ^ 4 ∂Q i) =
          ∫ x : ConfigurationPath, |vagueTest φ (x t) - vagueTest φ (x s)| ^ 4 ∂Q i :=
        integral_congr_ae (Eventually.of_forall fun x => (heven.pow_abs _).symm)
      rw [he, (hQ i).integral_statistic_increment_abs_pow φ s t 4, time_dist_of_le hst]
      exact hbound i s t hst ht
    refine ⟨C, hC, fun i s _ t _ => hf i s t, ?_⟩
    intro i s hs t ht
    rcases le_total s t with hst | hts
    · exact hg i s t hst ht
    · have he (x : ConfigurationPath) : (vagueTest φ (x t) - vagueTest φ (x s)) ^ 4 =
          (vagueTest φ (x s) - vagueTest φ (x t)) ^ 4 := by
        rw [← heven.pow_abs, abs_sub_comm, heven.pow_abs]
      simp_rw [he, dist_comm s t]
      exact hg i t s hts hs

private theorem ExtendedInitial.times_eq_all_positive {b : ℝ} (w : ExtendedInitial b)
    (hz : w.gamma2 = 0) : w.times = Ioi 0 := by
  ext t
  simp [ExtendedInitial.times, hz]

/-- A positive-cutoff spatial truncation of simple roots has the actual
continuous finite Dyson path version of its prescribed-parameter law. -/
theorem TheoremAConstruction.exists_continuousVersion_spatialTruncate
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi) {b L : ℝ} (hb : 0 < b) (hL : b < L)
    (w : ExtendedInitial b) (hsimple : w.rootConfiguration.Simple) :
    ∃ Q : ConfigurationPathLaw,
      ContinuousVersion (Xi b (w.spatialTruncate L)) Q (w.spatialTruncate L).rootConfiguration := by
  let wL := w.spatialTruncate L
  apply hXi.exists_continuousVersion_of_finite_simple_embedding hb wL
    wL.rootConfiguration (w.spatialTruncate_finite_rootMeasure hb hL)
    (fun x => ((w.rootMeasure_spatialTruncate_le L) {x}).trans (hsimple x)) wL.gamma1
  exact ⟨rfl, rfl, w.spatialTruncate_gamma2 L⟩

/-- The construction of A(i) satisfies the full continuous path conclusion
of A(iii), including approximants with infinitely many initial points. -/
theorem TheoremAConstruction.theoremAPaths {Xi : DysonFamily}
    (hXi : TheoremAConstruction Xi) : TheoremAPaths Xi := by
  intro b v u ξ ξN r hdata h hroot hsimple hInfinite hsep
  have hb : 0 < b := (hdata 0).2.1.1
  have hsN (n : ℕ) : (ξN n).Simple := (hdata n).1
  have hemb (n : ℕ) : (u n).IsEmbedding (ξN n).mass (r n) := (hdata n).2.2.2
  have hvzero := gamma2_eq_zero_of_uniformSquareSeparation hemb h hroot hInfinite hsep
  have hg2 (w : ExtendedInitial b) (hw : w = v ∨ ∃ n, w = u n) : w.gamma2 = 0 := by
    rcases hw with rfl | ⟨n, rfl⟩
    · exact hvzero
    · exact (hemb n).2.2
  have hrootV : v.rootConfiguration = ξ := Configuration.ext_mass hroot
  have hrootN (n : ℕ) : (u n).rootConfiguration = ξN n := Configuration.ext_mass (hemb n).1
  have hsimpleW (w : ExtendedInitial b) (hw : w = v ∨ ∃ n, w = u n) :
      w.rootConfiguration.Simple := by
    rcases hw with rfl | ⟨n, rfl⟩
    · rw [hrootV]
      exact hsimple
    · rw [hrootN n]
      exact hsN n
  have hD (w : ExtendedInitial b) (hz : w.gamma2 = 0) :
      Determinantal (Ioi 0) (Xi b w) (extendedKernel w) := by
    rw [← w.times_eq_all_positive hz]
    exact (hXi b hb w).1
  choose B hB using h.uniform_initial_rootWindowCounts
  have hwindow (ζ : Configuration) (n : ℕ) :
      ζ.mass (Configuration.countWindow n) = (ζ.count (Configuration.countWindow n) : ℝ≥0∞) :=
    ζ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _)
  have hMom (φ : C_c(ℝ, ℝ)) (hφ : ContDiff ℝ 1 φ) (T : ℕ) :=
    hXi.uniform_linearStatistic_evenMoment hb hemb h hroot hInfinite hsN hsimple hsep
      (T : Time) φ hφ (m := 2) (by decide)
  have hVersion (w : ExtendedInitial b) (hw : w = v ∨ ∃ n, w = u n) :
      ∃ Q : ConfigurationPathLaw, ContinuousVersion (Xi b w) Q w.rootConfiguration := by
    let L (n : ℕ) : ℝ := b + (n : ℝ) + 1
    have hL (n : ℕ) : b < L n := by
      dsimp [L]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hLlim : Tendsto L atTop atTop := by
      apply tendsto_atTop.mpr
      intro R
      obtain ⟨n, hn⟩ := exists_nat_gt (R - (b + 1))
      filter_upwards [eventually_ge_atTop n] with k hk
      dsimp [L]
      linarith [show (n : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
    let W (n : ℕ) : ExtendedInitial b := w.spatialTruncate (L n)
    have hfin (n : ℕ) : ∃ Q : ConfigurationPathLaw,
        ContinuousVersion (Xi b (W n)) Q (W n).rootConfiguration :=
      hXi.exists_continuousVersion_spatialTruncate hb (hL n) w (hsimpleW w hw)
    choose QN hQN using hfin
    have htight : IsTightMeasureSet (range QN) := by
      apply isTight_configurationPathLaws_of_continuousVersions
        (fun n => Xi b (W n)) QN (fun n => (W n).rootConfiguration)
        (fun n => extendedKernel (W n)) hQN (fun n => hD _ (w.spatialTruncate_gamma2 _)) B
      · intro n k
        rw [hwindow]
        exact_mod_cast (hB k w hw).2 (L n)
      · intro φ hφ T
        obtain ⟨C, hC, hbound⟩ := hMom φ hφ T
        refine ⟨C, hC, fun n s t hst ht => ?_⟩
        exact (hbound w hw s t hst ht).2 (L n) (hL n)
    have hγ := hg2 w hw
    have hFDD : MarginalsConverge atTop (Ioi 0) (fun n => Xi b (W n)) (Xi b w) := by
      rw [← w.times_eq_all_positive hγ]
      exact ((hXi b hb w).2.2.2 W (w.spatialTruncate_converges hγ hLlim)).2
    obtain ⟨Q, hQ, _⟩ := exists_continuousVersion_of_tight_marginals hQN (hD w hγ).1
      htight (w.tendsto_rootConfiguration_spatialTruncate hb hLlim) hFDD
    exact ⟨Q, hQ⟩
  obtain ⟨Q, hQ⟩ := hVersion v (Or.inl rfl)
  choose QN hQN using fun n => hVersion (u n) (Or.inr ⟨n, rfl⟩)
  have htight : IsTightMeasureSet (range QN) := by
    apply isTight_configurationPathLaws_of_continuousVersions
      (fun n => Xi b (u n)) QN (fun n => (u n).rootConfiguration)
      (fun n => extendedKernel (u n)) hQN (fun n => hD _ (hemb n).2.2) B
    · intro n k
      rw [hwindow]
      exact_mod_cast (hB k (u n) (Or.inr ⟨n, rfl⟩)).1
    · intro φ hφ T
      obtain ⟨C, hC, hbound⟩ := hMom φ hφ T
      exact ⟨C, hC, fun n s t hst ht => (hbound (u n) (Or.inr ⟨n, rfl⟩) s t hst ht).1⟩
  have hFDD : MarginalsConverge atTop (Ioi 0) (fun n => Xi b (u n)) (Xi b v) := by
    rw [← v.times_eq_all_positive hvzero]
    exact ((hXi b hb v).2.2.2 u h).2
  refine ⟨hvzero, Q, QN, ?_, ?_, ContinuousVersion.weakLimit_of_tight_marginals hQN hQ htight hFDD⟩
  · simpa only [hrootV] using hQ
  · intro n
    simpa only [hrootN n] using hQN n

/-- The constructed family satisfies the first three clauses of Theorem A. -/
theorem exists_theoremAConstruction_affine_and_paths :
    ∃ Xi : DysonFamily, TheoremAConstruction Xi ∧ TheoremAAffine Xi ∧ TheoremAPaths Xi := by
  obtain ⟨Xi, hConstruction, hAffine⟩ := exists_theoremAConstruction_and_affine
  exact ⟨Xi, hConstruction, hAffine, hConstruction.theoremAPaths⟩

end InfiniteDyson
