module
public import MatrixBMDrift.AppendixAGlobalMaximalSDE

/-! # Uniqueness of the maximal same-basis glued equation and its lifetime -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
namespace MatrixBMDrift.AppendixMaximalLocalSDE
variable {D : DiffusionFamily} {n : ℕ} {rate x : Row n}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin n → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {ℱ : Filtration Time mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    (S R : AppendixMaximalLocalSDE D rate x B hB ℱ hBa hind)

lemma cross_chart_consistency : ∀ᵐ ω ∂P, ∀ k l : ℕ,
    if S.k₀+k ≤ R.k₀+l then
      ∀ t ≤ S.clock k ω, (S.system k).Y t ω = (R.system l).Y t ω
    else ∀ t ≤ R.clock l ω, (R.system l).Y t ω = (S.system k).Y t ω := by
  have he (k l : ℕ) : ∀ᵐ ω ∂P,
      if S.k₀+k ≤ R.k₀+l then
        ∀ t ≤ S.clock k ω, (S.system k).Y t ω = (R.system l).Y t ω
      else ∀ t ≤ R.clock l ω, (R.system l).Y t ω = (S.system k).Y t ω := by
    by_cases hkl : S.k₀+k ≤ R.k₀+l
    · simpa only [if_pos hkl,clock] using
        ((S.system k).nested_consistency (R.system l) (isCompact_appendixCompactChart n _)
          (monotone_appendixCompactChart n hkl) (ae_of_all _ (fun _ => S.initial_all_charts k))
          (k+1)).mono (fun _ h => h.2)
    · simpa only [if_neg hkl,clock] using
        ((R.system l).nested_consistency (S.system k) (isCompact_appendixCompactChart n _)
          (monotone_appendixCompactChart n (le_of_not_ge hkl)) (ae_of_all _ (fun _ => R.initial_all_charts l))
          (l+1)).mono (fun _ h => h.2)
  exact ae_all_iff.mpr (fun k => ae_all_iff.mpr (he k))

/-- Any two choices of compact extensions on the same Brownian basis produce
the same path while both maximal equations are alive. -/
theorem path_eq_before_lifetimes (hn : 0 < n) : ∀ᵐ ω ∂P, ∀ t : Time,
    (t:ℝ≥0∞) < S.lifetime ω → (t:ℝ≥0∞) < R.lifetime ω → S.path t ω = R.path t ω := by
  filter_upwards [S.chart_localization hn,R.chart_localization hn,S.cross_chart_consistency R] with ω hs hr hc t htS htR
  obtain ⟨k,hk⟩ := (lt_appendixLifetime_iff S.clock ω t).mp htS
  obtain ⟨l,hl⟩ := (lt_appendixLifetime_iff R.clock ω t).mp htR
  have hSk := (hs k t hk.le).1
  have hRl := (hr l t hl.le).1
  rw [hSk,hRl]
  by_cases hkl : S.k₀+k ≤ R.k₀+l
  · have hh := hc k l
    rw [if_pos hkl] at hh
    exact hh t hk.le
  · have hh := hc k l
    rw [if_neg hkl] at hh
    exact (hh t hl.le).symm

/-- A smaller finite lifetime contradicts the other solution's chart bound
and the proved explosion alternative. Thus maximal lifetimes are intrinsic. -/
lemma not_lifetime_lt (hn : 0 < n) : ∀ᵐ ω ∂P, ¬ S.lifetime ω < R.lifetime ω := by
  filter_upwards [S.path_eq_before_lifetimes R hn,S.explosion_alternative hn,R.chart_localization hn]
    with ω he hescape hr hlt
  have hfinite : S.lifetime ω ≠ ⊤ := ne_top_of_lt hlt
  let T : Time := (S.lifetime ω).toNNReal
  have hTeq : (T:ℝ≥0∞) = S.lifetime ω := ENNReal.coe_toNNReal hfinite
  have hTR : (T:ℝ≥0∞) < R.lifetime ω := hTeq.trans_lt hlt
  obtain ⟨l,hl⟩ := (lt_appendixLifetime_iff R.clock ω T).mp hTR
  obtain ⟨t,ht,hnot⟩ := hescape T hTeq.symm.le (R.k₀+l)
  have htT : t < T := ENNReal.coe_lt_coe.mp (ht.trans_eq hTeq.symm)
  have hm := (hr l t (htT.le.trans hl.le)).2.2
  have heq := he t ht (ht.trans hlt)
  apply hnot
  rw [heq]
  exact monotone_appendixCompactChart n (by omega : R.k₀+l ≤ S.k₀+(R.k₀+l)) hm

theorem lifetime_eq (hn : 0 < n) : S.lifetime =ᵐ[P] R.lifetime := by
  filter_upwards [S.not_lifetime_lt R hn,R.not_lifetime_lt S hn] with ω hsr hrs
  exact le_antisymm (le_of_not_gt hrs) (le_of_not_gt hsr)

/-- Maximal pathwise uniqueness includes equality of the actual lifetimes
and of the retained canonical noise process before that lifetime. -/
theorem maximal_pathwise_unique (hn : 0 < n) : ∀ᵐ ω ∂P,
    S.lifetime ω = R.lifetime ω ∧ ∀ t : Time, (t:ℝ≥0∞) < S.lifetime ω →
      S.path t ω = R.path t ω ∧ S.noise t ω = R.noise t ω := by
  filter_upwards [S.lifetime_eq R hn,S.path_eq_before_lifetimes R hn,S.local_equation,R.local_equation]
    with ω hlife he hs hr
  refine ⟨hlife,?_⟩
  intro t ht
  have htR : (t:ℝ≥0∞) < R.lifetime ω := ht.trans_eq hlife
  have heq := he t ht htR
  refine ⟨heq,?_⟩
  obtain ⟨k,hk,hkp,hke⟩ := hs.2 t ht
  obtain ⟨l,hl,hlp,hle⟩ := hr.2 t htR
  funext i
  have h1 := hke i
  have h2 := hle i
  have hint : (∫ r in Ioc (0:ℝ) (t:ℝ), appendixSingularDrift D rate (S.path r.toNNReal ω) i) =
      ∫ r in Ioc (0:ℝ) (t:ℝ), appendixSingularDrift D rate (R.path r.toNNReal ω) i := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hri
    have hrt : (r.toNNReal:ℝ≥0∞) < S.lifetime ω :=
      (ENNReal.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hri.2)).trans_lt ht
    exact congrArg (fun x => appendixSingularDrift D rate x i) (he _ hrt (hrt.trans_eq hlife))
  rw [hint,congrFun heq i] at h1
  exact add_left_cancel (h1.symm.trans h2)

end MatrixBMDrift.AppendixMaximalLocalSDE
