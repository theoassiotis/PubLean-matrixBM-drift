module
public import MatrixBMDrift.AppendixAGlobalArbitraryUniquenessChart

/-! # Compact-prefix and global uniqueness for arbitrary local-canonical paths -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- An arbitrary actual local-canonical equation agrees with a compact chart
through their genuine closed exits. No moments of the arbitrary path occur. -/
theorem AppendixChartSystem.eq_localCanonical_until_exit
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {B : Fin n → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {ℱ : Filtration Time mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {b₀ σ₀ : Row n → Row n} {K : Set (Row n)} {ξ : Ω → Row n}
    (S : AppendixChartSystem B hB ℱ hBa hind b₀ σ₀ K ξ)
    (hK : IsCompact K) (hξK : ∀ᵐ ω ∂P, ξ ω ∈ K)
    {Y : Time → Ω → Row n}
    (hY : IsAppendixLocalCanonicalSolution B hB ℱ hBa hind b₀ σ₀ ξ Y) (T : Time) :
    ∀ᵐ ω ∂P, appendixCompactExit K S.Y T ω = appendixCompactExit K Y T ω ∧
      ∀ t ≤ appendixCompactExit K S.Y T ω, S.Y t ω = Y t ω := by
  let f := fun t ω => min (Metric.infDist (S.Y t ω) Kᶜ) (Metric.infDist (Y t ω) Kᶜ)
  have hX := S.localCanonical
  have hfa : StronglyAdapted ℱ f := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable
      (((Metric.continuous_infDist_pt Kᶜ).comp_stronglyMeasurable (hX.adapted t)).prodMk
        ((Metric.continuous_infDist_pt Kᶜ).comp_stronglyMeasurable (hY.adapted t)))
  have hfc : ∀ᵐ ω ∂P, Continuous (fun t => f t ω) := by
    filter_upwards [hX.continuous,hY.continuous] with ω hx hy
    exact ((Metric.continuous_infDist_pt Kᶜ).comp hx).min ((Metric.continuous_infDist_pt Kᶜ).comp hy)
  have hstay : ∀ᵐ ω ∂P, ∀ s ≤ boundedClosedExitTime f T ω, S.Y s ω ∈ K ∧ Y s ω ∈ K := by
    filter_upwards [hX.continuous,hY.continuous,hX.initial,hY.initial,hξK] with ω hx hy hx0 hy0 hξ s hs
    rw [appendix_boundedExit_min] at hs
    exact ⟨appendixCompactExit_prefix K hK.isClosed S.Y T ω hx (hx0 ▸ hξ) s (hs.trans (min_le_left _ _)),
      appendixCompactExit_prefix K hK.isClosed Y T ω hy (hy0 ▸ hξ) s (hs.trans (min_le_right _ _))⟩
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun x : Row n => x) K)
  have hbound : ∀ᵐ ω ∂P, ∀ s ≤ boundedClosedExitTime f T ω, ∀ i,
      ‖S.Y s ω i‖ ≤ (C.toNNReal:ℝ) ∧ ‖Y s ω i‖ ≤ (C.toNNReal:ℝ) := by
    filter_upwards [hstay] with ω hω s hs i
    exact ⟨((norm_le_pi_norm _ i).trans (hC _ (hω s hs).1)).trans (Real.le_coe_toNNReal C),
      ((norm_le_pi_norm _ i).trans (hC _ (hω s hs).2)).trans (Real.le_coe_toNNReal C)⟩
  have hcoeff : ∀ᵐ ω ∂P, ∀ s ≤ boundedClosedExitTime f T ω,
      S.b (S.Y s ω) = S.b (S.Y s ω) ∧ b₀ (Y s ω) = S.b (Y s ω) ∧
      S.σ (S.Y s ω) = S.σ (S.Y s ω) ∧ σ₀ (Y s ω) = S.σ (Y s ω) := by
    filter_upwards [hstay] with ω hω s hs
    exact ⟨rfl,(S.b_eq (hω s hs).2).symm,rfl,(S.σ_eq (hω s hs).2).symm⟩
  have he := appendix_localCanonical_stopped_uniqueness B hB ℱ hBa hind
    S.b S.σ b₀ σ₀ S.b S.σ S.Cσ S.σ_bound S.Lb S.Lσ S.b_lipschitz S.σ_lipschitz
    ξ S.Y Y hX hY f hfa hfc T C.toNNReal hbound hcoeff
  filter_upwards [he,hX.continuous,hY.continuous] with ω he hx hy
  apply appendixCompactExit_eq_and_prefix K S.Y Y T ω hx hy
  intro s hs
  apply he s
  rw [appendix_boundedExit_min]
  exact hs

/-- A continuous path staying in the chart interior up to its deterministic
cap reaches that cap before its closed exit. -/
lemma appendixCompactExit_eq_cap_of_prefix_interior
    {Ω : Type*} {n : ℕ} (K : Set (Row n)) (hKc : Kᶜ.Nonempty)
    (Y : Time → Ω → Row n) (T : Time) (ω : Ω)
    (hc : Continuous (fun t => Y t ω)) (hstay : ∀ t ≤ T, Y t ω ∈ interior K) :
    appendixCompactExit K Y T ω = T := by
  apply le_antisymm (appendixCompactExit_le K Y T ω)
  by_contra! hlt
  exact appendixCompactExit_notMem_interior K hKc Y T ω hc hlt
    (hstay _ (appendixCompactExit_le K Y T ω))

/-- Every arbitrary global chamber solution of the actual local-canonical
SDE agrees, at all times, with the constructed maximal path. The proof uses
compact images of prefixes and derives equality on each actual chart exit. -/
theorem AppendixMaximalLocalSDE.eq_of_localCanonical_chamber
    {D : DiffusionFamily} {n : ℕ} {rate x : Row n}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin n → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {ℱ : Filtration Time mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    (S : AppendixMaximalLocalSDE D rate x B hB ℱ hBa hind) (hn : 0<n)
    {Y : Time → Ω → Row n}
    (hY : IsAppendixLocalCanonicalSolution B hB ℱ hBa hind
      (appendixSingularDrift D rate) (appendixDiffusionCoefficient D) (fun _ => x) Y)
    (hchamber : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ positiveChamber n) :
    ∀ᵐ ω ∂P, ∀ t : Time, S.path t ω = Y t ω := by
  have hprefix (T : Time) : ∀ᵐ ω ∂P, ∀ t ≤ T, S.path t ω = Y t ω := by
    have he (k : ℕ) := (S.system k).eq_localCanonical_until_exit
      (isCompact_appendixCompactChart n (S.k₀+k))
      (ae_of_all _ (fun _ => S.initial_all_charts k)) hY T
    filter_upwards [ae_all_iff.mpr he,hY.continuous,hchamber,S.chart_localization hn]
      with ω he hc hch hlocal
    let K := (fun t => Y t ω) '' Icc (0:Time) T
    have hK : IsCompact K := isCompact_Icc.image hc
    have hKP : K ⊆ positiveChamber n := by rintro _ ⟨t,ht,rfl⟩; exact hch t
    obtain ⟨N,hN⟩ := appendixCompactChart_eventually_contains_compact hK hKP
    let k := N+⌈(T:ℝ)⌉₊
    have hNk : N ≤ S.k₀+k := by dsimp [k]; omega
    have hcap : T ≤ (k+1:Time) := by
      have hceil := Nat.le_ceil (T:ℝ)
      have hk : (⌈(T:ℝ)⌉₊:ℝ) ≤ k := by exact_mod_cast (show ⌈(T:ℝ)⌉₊ ≤ k by dsimp [k]; omega)
      exact_mod_cast (show (T:ℝ) ≤ (k:ℝ)+1 by linarith)
    have hqY : appendixCompactExit (appendixCompactChart n (S.k₀+k)) Y T ω = T :=
      appendixCompactExit_eq_cap_of_prefix_interior _ (appendixCompactChart_compl_nonempty hn _)
        Y T ω hc (fun t ht => hN _ hNk ⟨t,⟨bot_le,ht⟩,rfl⟩)
    have hqX : appendixCompactExit (appendixCompactChart n (S.k₀+k)) (S.system k).Y T ω = T :=
      (he k).1.trans hqY
    have hclock : T ≤ S.clock k ω := by
      have hq := boundedClosedExitTime_eq_min_of_le
        (fun t ω => Metric.infDist ((S.system k).Y t ω) (appendixCompactChart n (S.k₀+k))ᶜ) hcap ω
      change appendixCompactExit _ _ T ω = min (S.clock k ω) T at hq
      rw [hqX] at hq
      exact hq.le.trans (min_le_left _ _)
    intro t ht
    exact (hlocal k t (ht.trans hclock)).1.trans ((he k).2 t (by rw [hqX]; exact ht))
  filter_upwards [ae_all_iff.mpr (fun N : ℕ => hprefix (N:Time))] with ω hω t
  obtain ⟨N,hN⟩ := exists_nat_gt t
  exact hω N t hN.le

/-- The actual retained noise is also the candidate's genuine local-canonical
Itô integral. Thus uniqueness includes the stochastic integral, without any
raw-state L² hypothesis. Infinite lifetime is the separately proved input. -/
theorem AppendixMaximalLocalSDE.noise_eq_localCanonical_of_lifetime_eq_top
    {D : DiffusionFamily} {n : ℕ} {rate x : Row n}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin n → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {ℱ : Filtration Time mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    (S : AppendixMaximalLocalSDE D rate x B hB ℱ hBa hind) (hn : 0<n)
    (hglobal : ∀ᵐ ω ∂P, S.lifetime ω = ⊤)
    {Y : Time → Ω → Row n}
    (hY : IsAppendixLocalCanonicalSolution B hB ℱ hBa hind
      (appendixSingularDrift D rate) (appendixDiffusionCoefficient D) (fun _ => x) Y)
    (hchamber : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ positiveChamber n) :
    ∀ᵐ ω ∂P, ∀ t i, S.noise t ω i =
      continuousLocalIto (hB i) ℱ (hBa i) (hind i)
        (fun s ω => appendixDiffusionCoefficient D (Y s ω) i)
        (hY.diffusion_adapted i) (hY.diffusion_continuous i) t ω := by
  have hpath := S.eq_of_localCanonical_chamber hn hY hchamber
  have heq := S.global_equation_of_lifetime_eq_top hn hglobal
  have hfixed (i : Fin n) (T : Time) : (fun ω => S.noise T ω i) =ᵐ[P]
      continuousLocalIto (hB i) ℱ (hBa i) (hind i)
        (fun s ω => appendixDiffusionCoefficient D (Y s ω) i)
        (hY.diffusion_adapted i) (hY.diffusion_continuous i) T := by
    filter_upwards [hpath,heq,hY.equation i T,hY.initial] with ω hp he hy hz
    obtain ⟨k,hk,hprefix,hs⟩ := he.2.2.2 T
    have hs := hs i
    have hint : (∫ r in Ioc (0:ℝ) (T:ℝ), appendixSingularDrift D rate (S.path r.toNNReal ω) i) =
        ∫ r in Ioc (0:ℝ) (T:ℝ), appendixSingularDrift D rate (Y r.toNNReal ω) i := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r _
      dsimp only
      rw [hp r.toNNReal]
    rw [hp T,hint] at hs
    rw [hz] at hy
    linarith only [hs,hy]
  have hall (i : Fin n) := continuous_process_indistinguishable
    (fun t ω => S.noise t ω i)
    (continuousLocalIto (hB i) ℱ (hBa i) (hind i)
      (fun s ω => appendixDiffusionCoefficient D (Y s ω) i)
      (hY.diffusion_adapted i) (hY.diffusion_continuous i))
    (heq.mono (fun _ h => (continuous_apply i).comp h.2.1))
    (continuousLocalIto_spec (hB i) ℱ (hBa i) (hind i)
      (fun s ω => appendixDiffusionCoefficient D (Y s ω) i)
      (hY.diffusion_adapted i) (hY.diffusion_continuous i)).2.1 (hfixed i)
  filter_upwards [ae_all_iff.mpr hall] with ω hω t i
  exact hω i t

/-- Along-path coefficient continuity in the natural local-canonical class
is automatic for the paper's smooth positive-chamber coefficients. -/
theorem DiffusionFamily.IsAdmissible.appendix_coefficients_along_chamber_continuous
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hI : D.interval = Ioi 0)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b) {n : ℕ} (rate : Row n)
    (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (Y : Time → Ω → Row n) (hc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hchamber : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ positiveChamber n) :
    ∀ᵐ ω ∂P, Continuous (fun t => appendixSingularDrift D rate (Y t ω)) ∧
      Continuous (fun t => appendixDiffusionCoefficient D (Y t ω)) := by
  have hcoef := hD.appendix_coefficients_contDiffOn rate hr
  have hsub := hD.positiveChamber_subset_appendixRegularDomain hI hentrance rate horder hr
  filter_upwards [hc,hchamber] with ω hc hp
  exact ⟨hcoef.1.continuousOn.comp_continuous hc (fun t => hsub (hp t)),
    hcoef.2.continuousOn.comp_continuous hc (fun t => hsub (hp t))⟩

end MatrixBMDrift
