module
public import MatrixBMDrift.AppendixAGlobalConditionedBayesExtension

/-! # The actual conditioned compact-chart tensor generator mean -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- The actual eternally conditioned law satisfies the stopped generator mean
for every compact smooth scalar tensor on every genuine joint compact chamber
chart. The density is sampled at the exit by checked optional approximation,
and its running integral is transported by deterministic conditional Fubini. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_stopped_tensor_generator_mean
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x l u : Row n) (hlu : ∀ i, l i ≤ u i) (hseg : ∀ i, Icc (l i) (u i) ⊆ D.interval)
    (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKbox : ∀ y ∈ K, ∀ i, y i ∈ Icc (l i) (u i))
    (hKreg : K ⊆ appendixRegularDomain D rate) (hKch : K ⊆ orderedIn D.interval n)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (f i))
    (hcompact : ∀ i, HasCompactSupport (f i)) (T : Time) :
    let P := independentLaw (fun i => D.paths (rate i)) x
    let Q := ProbabilityTheory.cond P (noCollision D.interval)
    let q := appendixCompactExit K observe T
    let Z := fun w => appendixTensorTest f (observe (q w) w) - appendixTensorTest f x -
      ∫ r in (0 : ℝ)..(q w : ℝ), appendixSingularTensorGenerator D rate f (observe r.toNNReal w)
    Integrable Z Q ∧ (∫ w, Z w ∂Q) = 0 := by
  dsimp only
  classical
  let P := independentLaw (fun i => D.paths (rate i)) x
  let Q := ProbabilityTheory.cond P (noCollision D.interval)
  let q := appendixCompactExit K observe T
  let A := fun w => appendixTensorTest f (observe (q w) w)
  let c := appendixTensorTest f x
  let I := fun w => ∫ r in (0 : ℝ)..(q w : ℝ), appendixSingularTensorGenerator D rate f (observe r.toNNReal w)
  have hx := hKch hxK
  let := independentLaw_isProbabilityMeasure hD hr hx.1
  let := hD.appendixConditioned_probability hAO rate horder hr x hx
  have hb (i) : ∃ C : ℝ, ∀ z, ‖f i z‖ ≤ C := by
    obtain ⟨C,hC⟩ := ((hcompact i).isCompact_range (hf i).continuous).isBounded.exists_norm_le
    exact ⟨C,fun z => hC _ (mem_range_self z)⟩
  choose Cf hCf using hb
  obtain ⟨hAi,hWAi,hAE⟩ := hD.appendixConditioned_compact_exit_integral hAO rate horder hr
    x K hK hxK hKch (appendixTensorTest f) (continuous_appendixTensorTest f (fun i => (hf i).continuous))
      (∏ i, Cf i) (norm_appendixTensorTest_le f Cf hCf) T
  obtain ⟨G,hGc,⟨C,hCb⟩,hGe⟩ := appendix_exists_bounded_continuous_extension K hK
    (appendixSingularTensorGenerator D rate f)
      ((hD.appendixSingularTensorGenerator_continuousOn rate hr f hf).mono hKreg)
  obtain ⟨H,hHc,⟨B,hBb⟩,hHe⟩ := appendix_exists_bounded_continuous_extension K hK
    (fun y => survivalQuotient D rate y / survivalQuotient D rate x)
      (((hD.survivalQuotient_continuousOn_regular rate hr).mono hKreg).div_const _)
  obtain ⟨hIGi,hIHGi,hIE⟩ := hD.appendixConditioned_compact_exit_running_integral hAO rate horder hr
    x K hK hxK hKch G H hGc hHc C B hCb hBb hHe T
  let IG := fun w => ∫ r in (0 : ℝ)..(q w : ℝ), G (observe r.toNNReal w)
  let IHG := fun w => ∫ r in (0 : ℝ)..(q w : ℝ), H (observe r.toNNReal w)*G (observe r.toNNReal w)
  have hstartP : ∀ᵐ w ∂P, observe 0 w = x := independentLaw_ae_start hD hr hx.1
  have hstartQ : ∀ᵐ w ∂Q, observe 0 w = x :=
    hstartP.filter_mono ProbabilityTheory.cond_absolutelyContinuous.ae_le
  have hIGeq : IG =ᵐ[Q] I := by
    filter_upwards [hstartQ] with w hw
    have hstay := appendixCompactExit_prefix K hK.isClosed observe T w
      (continuous_pi (fun i => (w i).property)) (hw ▸ hxK)
    apply intervalIntegral.integral_congr
    intro r hrr
    rw [uIcc_of_le (q w).coe_nonneg] at hrr
    have hrt : r.toNNReal ≤ q w := by
      simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hrr.2
    exact hGe (hstay _ hrt)
  have hIi : Integrable I Q := hIGi.congr hIGeq
  have hq0 : survivalQuotient D rate x ≠ 0 := div_ne_zero (hKreg hxK).2
    (Finset.prod_ne_zero_iff.mpr (fun i _ => ((hD.2 _ (hr i)).2.2.1 _ (hx.1 i)).ne'))
  have hZeq : (fun w => appendixPhysicalWeightedTensorCompensator D rate x f (q w) w) =ᵐ[P]
      (fun w => appendixPhysicalSurvivalLikelihood D rate x (q w) w * A w - c - IHG w) := by
    filter_upwards [hstartP] with w hw
    have hstay := appendixCompactExit_prefix K hK.isClosed observe T w
      (continuous_pi (fun i => (w i).property)) (hw ▸ hxK)
    have hW (s : Time) (hs : s ≤ q w) : appendixPhysicalSurvivalLikelihood D rate x s w =
        survivalQuotient D rate (observe s w) / survivalQuotient D rate x :=
      indicator_of_mem (show w ∈ chamberSurvival D.interval s from fun r hr => hKch (hstay r (hr.trans hs))) _
    have hW0 : appendixPhysicalSurvivalLikelihood D rate x 0 w = 1 := by
      rw [hW 0 bot_le,hw,div_self hq0]
    unfold appendixPhysicalWeightedTensorCompensator
    rw [hW0,one_mul,hw]
    change _ - c - _ = _ - c - IHG w
    congr 1
    apply intervalIntegral.integral_congr
    intro r hrr
    rw [uIcc_of_le (q w).coe_nonneg] at hrr
    have hrt : r.toNNReal ≤ q w := by
      simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hrr.2
    dsimp only
    rw [hHe (hstay _ hrt),hGe (hstay _ hrt),hW _ hrt]
  obtain ⟨_,hZM⟩ := hD.appendixIndependent_stopped_physical_weighted_tensor_mean rate x l u hr hlu hseg
    K hK hxK hKbox hKreg hKch f hf T
  have hPE : (∫ w, appendixPhysicalSurvivalLikelihood D rate x (q w) w * A w ∂P) - c -
      (∫ w, IHG w ∂P) = 0 := by
    rw [integral_congr_ae hZeq,integral_sub (f := fun w => appendixPhysicalSurvivalLikelihood D rate x (q w) w*A w-c)
      (hWAi.sub (integrable_const c)) hIHGi,integral_sub hWAi (integrable_const c),integral_const,probReal_univ,one_smul] at hZM
    exact hZM
  refine ⟨(hAi.sub (integrable_const c)).sub hIi,?_⟩
  rw [integral_sub (f := fun w => A w-c) (hAi.sub (integrable_const c)) hIi,
    integral_sub hAi (integrable_const c),integral_const,probReal_univ,one_smul]
  rw [← integral_congr_ae hIGeq,hIE,hAE]
  exact hPE

end MatrixBMDrift
