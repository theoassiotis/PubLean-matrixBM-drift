module

public import InfiniteDyson.DeterminantalConstruction
public import InfiniteDyson.RelaxationHeat
public import InfiniteDyson.SymmetricNaturalData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The law passage in Assiotis–Li, arXiv:2609.26386v1, Theorem 7.1
and Theorem A(v). The saddle analysis is retained as one explicit analytic
kernel-limit input; affine transport and the real-parameter law limit are derived. -/

@[expose] public section

open Filter Set MeasureTheory
open scoped NNReal Topology

namespace InfiniteDyson

noncomputable section

/-- Reindexing locally uniform convergence along any convergent parameter sequence. -/
theorem locallyUniform_comp_index {α β ι κ : Type*} [TopologicalSpace α] [UniformSpace β]
    {F : ι → α → β} {f : α → β} {l : Filter ι} {k : Filter κ}
    (h : TendstoLocallyUniformly F f l) {u : κ → ι} (hu : Tendsto u k l) :
    TendstoLocallyUniformly (fun n => F (u n)) f k := by
  intro V hV x
  obtain ⟨A, hA, he⟩ := h V hV x
  exact ⟨A, hA, hu.eventually he⟩

/-- A constant family converges locally uniformly, regardless of the function's regularity. -/
theorem locallyUniform_constant {α β ι : Type*} [TopologicalSpace α] [UniformSpace β]
    (f : α → β) (l : Filter ι) : TendstoLocallyUniformly (fun _ : ι => f) f l := by
  intro V hV x
  exact ⟨univ, univ_mem, Eventually.of_forall fun n y hy => refl_mem_uniformity hV⟩

/-- The sequential determinantal limit input yields convergence for the full
real parameter, not just for a selected sequence. -/
theorem exists_real_parameter_determinantal_limit
    (hLimit : DeterminantalKernelLimitInput) (P : ℝ → ConfigurationLaw)
    (KN : ℝ → CorrelationKernel) (K : CorrelationKernel)
    (hDom : ∀ J : Finset ℝ, ∀ᶠ T : ℝ in atTop, Determinantal (↑J) (P T) (KN T))
    (hKc : ∀ s t : ℝ, Continuous (fun p : ℝ × ℝ => K s p.1 t p.2))
    (hK : ∀ s t : ℝ, TendstoLocallyUniformly
      (fun T (p : ℝ × ℝ) => KN T s p.1 t p.2) (fun p => K s p.1 t p.2) atTop) :
    ∃ Q : ConfigurationLaw, Determinantal univ Q K ∧
      (∀ R, Determinantal univ R K → SameLawOn univ R Q) ∧
      MarginalsConverge atTop univ P Q := by
  have hex (u : ℕ → ℝ) (hu : Tendsto u atTop atTop) :
      ∃ Q : ConfigurationLaw, Determinantal univ Q K ∧
        (∀ R, Determinantal univ R K → SameLawOn univ R Q) ∧
        MarginalsConverge atTop univ (fun N => P (u N)) Q := by
    apply hLimit univ (fun N => P (u N)) (fun N => KN (u N)) K
    · exact fun J hJ => hu.eventually (hDom J)
    · exact fun s hs t ht => hKc s t
    · exact fun J hJ s hs t ht =>
        locallyUniform_comp_index (hK s t) hu
  obtain ⟨Q, hQ, hU, hM⟩ := hex Nat.cast tendsto_natCast_atTop_atTop
  refine ⟨Q, hQ, hU, ?_⟩
  intro J hJ f
  apply tendsto_iff_seq_tendsto.mpr
  intro u hu
  obtain ⟨R, hR, _, hMR⟩ := hex u hu
  exact (hMR.congr_limit_law (hU R hR)) J hJ f

/-- Time translation leaves the extended Sine kernel unchanged. -/
theorem sineKernel_timeTranslate (ρ h s x t y : ℝ) :
    sineKernel ρ (s + h) x (t + h) y = sineKernel ρ s x t y := by
  unfold sineKernel backwardHeat
  simp only [add_sub_add_right_eq_sub, add_lt_add_iff_right]

/-- A determinantal law with a time-invariant kernel is stationary whenever
its finite-time determinantal laws are unique. -/
theorem stationary_of_determinantal_unique {P : ConfigurationLaw} {K : CorrelationKernel}
    (hP : Determinantal univ P K)
    (hU : ∀ Q, Determinantal univ Q K → SameLawOn univ Q P)
    (hK : ∀ h s x t y : ℝ, K (s + h) x (t + h) y = K s x t y) : Stationary P := by
  intro h
  let θ : ℝ ≃ ℝ := (Homeomorph.addRight h).toEquiv
  let F := configurationAffinePathEquiv θ (fun _ => 1) (fun _ => 0)
  have hD : Determinantal univ (P.map F) K := by
    apply (hP.affinePathEquiv θ (fun _ => 1) (fun _ => 0)
      (mapsTo_univ _ _) (by intro t ht; norm_num)).congrKernel
    intro s hs t ht x y
    simp only [affineTransportKernel, Complex.ofReal_one, inv_one, one_mul, sub_zero, div_one]
    exact (hK h s x t y).symm
  have hF : (F : (ℝ → Configuration) → ℝ → Configuration) = fun x t => x (t + h) := by
    funext x t
    apply Configuration.ext_mass
    rw [configurationAffinePathEquiv_mass θ (fun _ => 1) (fun _ => 0) x (by norm_num)]
    simp only [one_mul, add_zero]
    exact Measure.map_id
  simpa only [hF] using hU (P.map F) hD

/-- A total affine time permutation for the Brownian relaxation scale. -/
def relaxationTimeEquiv (a : ℕ → ℝ) (T : ℝ) : ℝ ≃ ℝ :=
  if hσ : 0 < sigma a T then
    (positiveAffineHomeomorph (sigma a T ^ 2) T (sq_pos_of_pos hσ)).toEquiv else Equiv.refl ℝ

theorem relaxationTimeEquiv_apply (a : ℕ → ℝ) (T t : ℝ) (hσ : 0 < sigma a T) :
    relaxationTimeEquiv a T t = relaxationTime a T t := by
  simp only [relaxationTimeEquiv, dite_eq_left hσ]
  change sigma a T ^ 2 * t + T = T + sigma a T ^ 2 * t
  ring

/-- The actual globally defined affine pushforward used in the relaxation limit. -/
def scaledConfigurationLaw (P : ConfigurationLaw) (a : ℕ → ℝ) (T : ℝ) : ConfigurationLaw :=
  P.map (configurationAffinePathEquiv (relaxationTimeEquiv a T)
    (fun _ => (sigma a T)⁻¹) (fun _ => 0))

theorem affineTransportKernel_relaxation {b : ℝ} (v : ExtendedInitial b)
    (a : ℕ → ℝ) (T : ℝ) (hσ : 0 < sigma a T) :
    affineTransportKernel (relaxationTimeEquiv a T) (fun _ => (sigma a T)⁻¹)
      (fun _ => 0) (extendedKernel v) = longTimeKernel v a T := by
  funext s x t y
  simp only [affineTransportKernel, longTimeKernel,
    relaxationTimeEquiv_apply a T s hσ, relaxationTimeEquiv_apply a T t hσ,
    Complex.ofReal_inv, inv_inv, sub_zero, div_inv_eq_mul]
  simp only [relaxationTime, mul_comm x (sigma a T), mul_comm y (sigma a T)]

/-- The rescaled process carries exactly the spatial Lebesgue Jacobian `σ`. -/
theorem scaledConfigurationLaw_determinantal {b : ℝ} {v : ExtendedInitial b}
    {P : ConfigurationLaw} (hP : Determinantal v.times P (extendedKernel v))
    (hg : v.gamma2 = 0) (a : ℕ → ℝ) (T : ℝ) (hσ : 0 < sigma a T) :
    Determinantal {t : ℝ | 0 < relaxationTime a T t}
      (scaledConfigurationLaw P a T) (longTimeKernel v a T) := by
  have hθ : MapsTo (relaxationTimeEquiv a T)
      {t : ℝ | 0 < relaxationTime a T t} v.times := by
    intro t ht
    rw [relaxationTimeEquiv_apply a T t hσ]
    exact ⟨ht, by rw [hg, zero_mul]; norm_num⟩
  have h := hP.affinePathEquiv (relaxationTimeEquiv a T)
    (fun _ => (sigma a T)⁻¹) (fun _ => 0) hθ (fun _ _ => inv_pos.mpr hσ)
  rwa [affineTransportKernel_relaxation v a T hσ] at h

/-- The pushforward is realized by a measurable map of actual configuration paths. -/
theorem scaledConfigurationLaw_pushLaw (P : ConfigurationLaw) (a : ℕ → ℝ)
    (T : ℝ) (hσ : 0 < sigma a T) :
    PushLaw P (fun t => T + sigma a T ^ 2 * t) (fun _ x => x / sigma a T)
      (scaledConfigurationLaw P a T) {t | 0 < T + sigma a T ^ 2 * t} := by
  let F := configurationAffinePathEquiv (relaxationTimeEquiv a T)
    (fun _ => (sigma a T)⁻¹) (fun _ => 0)
  refine ⟨F, F.measurable, Eventually.of_forall (fun x t ht => ?_), fun J hJ => rfl⟩
  have hm := configurationAffinePathEquiv_mass (relaxationTimeEquiv a T)
    (fun _ => (sigma a T)⁻¹) (fun _ => 0) x (t := t) (inv_pos.mpr hσ)
  rw [relaxationTimeEquiv_apply a T t hσ] at hm
  simpa only [F, relaxationTime, add_zero, div_eq_mul_inv, mul_comm (sigma a T)⁻¹] using hm

theorem PowerCounting.eventually_sigma_pos {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) : ∀ᶠ T : ℝ in atTop, 0 < sigma a T := by
  filter_upwards [h.eventually_relaxationLength_bounds] with T hT
  exact Real.sqrt_pos.mpr (div_pos hT.1 (by exact_mod_cast hT.2.1))

theorem PowerCounting.eventually_relaxationTime_pos {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) (t : ℝ) :
    ∀ᶠ T : ℝ in atTop, 0 < relaxationTime a T t := by
  filter_upwards [h.eventually_relaxationTime_ge_half |t|, eventually_gt_atTop (0 : ℝ)]
    with T hT hpos
  exact (half_pos hpos).trans_le (hT t le_rfl)

/-- Every fixed finite set of rescaled times is eventually admissible. -/
theorem PowerCounting.eventually_determinantal_scaled_finite_times
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c)
    {b : ℝ} {v : ExtendedInitial b} {P : ConfigurationLaw}
    (hP : Determinantal v.times P (extendedKernel v)) (hg : v.gamma2 = 0)
    (J : Finset ℝ) : ∀ᶠ T : ℝ in atTop,
      Determinantal (↑J) (scaledConfigurationLaw P a T) (longTimeKernel v a T) := by
  have hJ : ∀ᶠ T : ℝ in atTop, ∀ t ∈ J, 0 < relaxationTime a T t :=
    (eventually_all_finset J).mpr fun t ht => h.eventually_relaxationTime_pos t
  filter_upwards [h.eventually_sigma_pos, hJ] with T hσ hT
  exact (scaledConfigurationLaw_determinantal hP hg a T hσ).mono_time
    (fun t ht => hT t ht)

/-- The single remaining analytic input from the saddle analysis of §7,
in exactly the four-variable difference form of Theorem 7.1. -/
def RelaxationKernelLimitInput : Prop :=
  ∀ (ξ : Configuration) (ε : Bool) (a : ℕ → ℝ) (q c : ℝ),
    PowerCounting a q c → ξ.mass = symmetricRootMeasure ε a →
    ∀ (b : ℝ) (v : ExtendedInitial b), NaturalData ξ v →
      TendstoLocallyUniformly (fun T (p : (ℝ × ℝ) × (ℝ × ℝ)) =>
        longTimeKernel v a T p.1.1 p.1.2 p.2.1 p.2.2 -
          sineKernel (sineDensity q) p.1.1 p.1.2 p.2.1 p.2.2)
        (fun _ => 0) atTop

/-- The difference-form analytic limit gives ordinary spatial kernel convergence
at each fixed pair of rescaled times. -/
theorem longTimeKernel_slice_limit {b : ℝ} {v : ExtendedInitial b} {a : ℕ → ℝ} {ρ : ℝ}
    (h : TendstoLocallyUniformly (fun T (p : (ℝ × ℝ) × (ℝ × ℝ)) =>
      longTimeKernel v a T p.1.1 p.1.2 p.2.1 p.2.2 -
        sineKernel ρ p.1.1 p.1.2 p.2.1 p.2.2) (fun _ => 0) atTop)
    (s t : ℝ) :
    TendstoLocallyUniformly (fun T (p : ℝ × ℝ) => longTimeKernel v a T s p.1 t p.2)
      (fun p => sineKernel ρ s p.1 t p.2) atTop := by
  have hs := h.comp (fun p : ℝ × ℝ => ((s, p.1), (t, p.2))) (by fun_prop)
  have hadd := hs.fun_add
    (locallyUniform_constant (fun p : ℝ × ℝ => sineKernel ρ s p.1 t p.2) (atTop : Filter ℝ))
  have hnew := hadd.congr (G := fun T (p : ℝ × ℝ) => longTimeKernel v a T s p.1 t p.2)
    (fun T p => by
      change (longTimeKernel v a T s p.1 t p.2 - sineKernel ρ s p.1 t p.2) +
        sineKernel ρ s p.1 t p.2 = longTimeKernel v a T s p.1 t p.2
      exact sub_add_cancel _ _)
  exact hnew.congr_right (fun p => by simp only [Function.comp_apply, zero_add])

theorem continuous_longTimeKernel_fixed_times {b : ℝ} (hb : 0 < b)
    (v : ExtendedInitial b) (a : ℕ → ℝ) (T s t : ℝ)
    (hs : relaxationTime a T s ∈ v.times) (ht : relaxationTime a T t ∈ v.times) :
    Continuous (fun p : ℝ × ℝ => longTimeKernel v a T s p.1 t p.2) := by
  have hc := continuous_extendedKernel_fixed_times hb v hs ht
  have hscale : Continuous (fun p : ℝ × ℝ => (sigma a T * p.1, sigma a T * p.2)) := by
    fun_prop
  change Continuous (fun p : ℝ × ℝ => (sigma a T : ℂ) *
    extendedKernel v (relaxationTime a T s) (sigma a T * p.1)
      (relaxationTime a T t) (sigma a T * p.2))
  apply Continuous.mul continuous_const
  change Continuous ((fun p : ℝ × ℝ => extendedKernel v (relaxationTime a T s) p.1
    (relaxationTime a T t) p.2) ∘
      (fun p : ℝ × ℝ => (sigma a T * p.1, sigma a T * p.2)))
  exact hc.comp hscale

/-- Spatial continuity of the limiting Sine kernel follows from the checked
continuous finite-time slices and the analytic difference limit. -/
theorem continuous_sineKernel_of_relaxation_limit
    {a : ℕ → ℝ} {q c : ℝ} (ha : PowerCounting a q c)
    {b : ℝ} (hb : 0 < b) (v : ExtendedInitial b) (hg : v.gamma2 = 0) {ρ : ℝ}
    (h : TendstoLocallyUniformly (fun T (p : (ℝ × ℝ) × (ℝ × ℝ)) =>
      longTimeKernel v a T p.1.1 p.1.2 p.2.1 p.2.2 -
        sineKernel ρ p.1.1 p.1.2 p.2.1 p.2.2) (fun _ => 0) atTop)
    (s t : ℝ) : Continuous (fun p : ℝ × ℝ => sineKernel ρ s p.1 t p.2) := by
  apply (longTimeKernel_slice_limit h s t).continuous
  apply Filter.Eventually.frequently
  filter_upwards [ha.eventually_relaxationTime_pos s, ha.eventually_relaxationTime_pos t]
    with T hs ht
  apply continuous_longTimeKernel_fixed_times hb v a T s t
  · exact ⟨hs, by rw [hg, zero_mul]; norm_num⟩
  · exact ⟨ht, by rw [hg, zero_mul]; norm_num⟩



theorem theoremARelaxation_of_construction_and_kernel_limit
    (Xi : DysonFamily) (hConstruction : TheoremAConstruction Xi)
    (hLimit : DeterminantalKernelLimitInput) (hAnalytic : RelaxationKernelLimitInput) :
    TheoremARelaxation Xi := by
  intro ξ ε a q c ha hξ
  refine ⟨ha.exists_symmetric_naturalData ξ ε hξ, ?_⟩
  intro b v hNat
  have hb : 0 < b := hNat.1.1
  have hg : v.gamma2 = 0 := hNat.2.2.1.2.2
  have hbase := (hConstruction b hb v).1
  have hdiff := hAnalytic ξ ε a q c ha hξ b v hNat
  have hslices := longTimeKernel_slice_limit hdiff
  obtain ⟨sine, hSine, hUnique, hConverges⟩ :=
    exists_real_parameter_determinantal_limit hLimit
      (scaledConfigurationLaw (Xi b v) a) (longTimeKernel v a)
      (sineKernel (sineDensity q))
      (ha.eventually_determinantal_scaled_finite_times hbase hg)
      (continuous_sineKernel_of_relaxation_limit ha hb v hg hdiff) hslices
  refine ⟨ha.eventually_isGreatest_criticalIndex, sine,
    scaledConfigurationLaw (Xi b v) a, hSine, ?_, ?_, hConverges, hdiff⟩
  · exact stationary_of_determinantal_unique hSine hUnique
      (fun h s x t y => sineKernel_timeTranslate _ h s x t y)
  · filter_upwards [ha.eventually_sigma_pos] with T hσ
    have : IsProbabilityMeasure (Xi b v) := hbase.1
    refine ⟨?_, scaledConfigurationLaw_pushLaw (Xi b v) a T hσ⟩
    unfold scaledConfigurationLaw
    infer_instance

end
end InfiniteDyson
