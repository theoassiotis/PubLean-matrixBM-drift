module

public import InfiniteDyson.FiniteLinearStatisticMoment
public import InfiniteDyson.RootGaussianSummability
public import InfiniteDyson.SourceInterpolationContinuity

/-! Common finite spatial-truncation moments in Theorem 4.1. -/

@[expose] public section

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal ENNReal CompactlySupported Topology

namespace InfiniteDyson

theorem ExtendedInitial.exists_naturalData_of_finite_roots {b : ℝ}
    (w : ExtendedInitial b) (hb : 0 < b) (hw : w.rootMeasure univ < ⊤) :
    ∃ v : ExtendedInitial b, NaturalData w.rootConfiguration v := by
  obtain ⟨hp, hn⟩ := w.eventually_zero_of_rootMeasure_univ_lt_top hw
  let p := (∑' j, w.posTail.value j) - ∑' j, w.negTail.value j
  refine ⟨w.withScalars p 0 (le_refl 0), w.rootConfiguration_cutoff hb,
    w.squareTail_rootConfiguration_lt_top hb, ⟨rfl, rfl, w.gamma2_withScalars p 0 _⟩, ?_⟩
  exact w.tendsto_reciprocalPartial_rootConfiguration hb hp hn

theorem ExtendedInitial.spatialTruncate_finite_rootMeasure {b : ℝ}
    (w : ExtendedInitial b) (hb : 0 < b) {L : ℝ} (hL : b < L) :
    IsFiniteMeasure (w.spatialTruncate L).rootMeasure := by
  rw [w.rootMeasure_spatialTruncate hb hL]
  have hsub : {x : ℝ | |x| < L} ⊆ Icc (-L) L := fun x hx => (abs_le.mp hx.le)
  have hcompact : IsFiniteMeasureOnCompacts w.rootMeasure := w.rootMeasure_isFiniteMeasureOnCompacts
  exact ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono hsub).trans_lt (isCompact_Icc.measure_lt_top (μ := w.rootMeasure))⟩

/-- The finite path statistics of every spatially truncated approximant and
limit share one constant. The initial statistic is that of each truncated
configuration, and the same raw root data occur in its finite kernel. -/
theorem TheoremAConstruction.uniform_finiteTruncation_linearStatistic_evenMoment
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi) {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    {ξN : ℕ → Configuration} {ξ : Configuration} {r : ℕ → ℝ}
    (hemb : ∀ n, (u n).IsEmbedding (ξN n).mass (r n))
    (h : ExtendedInitial.Converges u v) (hroot : v.rootMeasure = ξ.mass)
    (hInfinite : ξ.Infinite) (hsimpleN : ∀ n, (ξN n).Simple) (hsimple : ξ.Simple)
    (hsep : UniformSquareSeparation ξN)
    (T : Time) (φ : C_c(ℝ, ℝ)) (hφ : ContDiff ℝ 1 φ) {m : ℕ} (hm : 0 < m) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ w : ExtendedInitial b, (w = v ∨ ∃ n, w = u n) →
      ∀ L : ℝ, b < L → ∀ s t : Time, s ≤ t → t ≤ T →
        let wL := w.spatialTruncate L
        (∫ x, |finiteSourceStatistic wL.rootConfiguration φ t x -
          finiteSourceStatistic wL.rootConfiguration φ s x| ^ (2*m) ∂Xi b wL) ≤
            A * ((t - s : Time) : ℝ) ^ m := by
  obtain ⟨η₀, d, hη₀, hd, hMoment⟩ := exists_finiteSource_linearStatistic_evenMoment_bound T φ hφ hm
  obtain ⟨C, hC, hGrowth⟩ := uniform_sourceRootInterpolation_four_families_bound_of_squareSeparation
    hb hemb h hroot hInfinite hsimpleN hsimple hsep hη₀
  obtain ⟨M, hM, hGaussian⟩ := h.uniform_integral_gaussian_le hd
  obtain ⟨A, hA, hbound⟩ := hMoment C hC.le
  refine ⟨A * M ^ (2*m), by positivity, ?_⟩
  intro w hw L hL s t hst ht wL
  let ξL := wL.rootConfiguration
  have hcutoff : wL.rootMeasure ≤ w.rootMeasure := w.rootMeasure_spatialTruncate_le L
  have hsimpleW : ∀ x, w.rootMeasure {x} ≤ 1 := by
    rcases hw with rfl | ⟨i, rfl⟩
    · rw [hroot]; exact hsimple
    · rw [(hemb i).1]; exact hsimpleN i
  have hsimpleL : ξL.Simple := fun x => (hcutoff {x}).trans (hsimpleW x)
  let : IsFiniteMeasure ξL.mass := w.spatialTruncate_finite_rootMeasure hb hL
  obtain ⟨n, hn⟩ := ξL.exists_hasCardinality_of_isFiniteMeasure
  obtain ⟨I, a, ha, haMass⟩ := ξL.exists_ordered_countingMeasure_of_hasCardinality hsimpleL hn
  let e := I.orderIsoOfFin rfl
  have hmass : wL.rootMeasure = ∑ j, Measure.dirac (a (e j)) := by
    change ξL.mass = _
    rw [haMass, countingMeasure, ← Finset.sum_coe_sort I]
    exact (Equiv.sum_comp e.toEquiv (fun i : I => Measure.dirac (a i))).symm
  obtain ⟨vL, hNat⟩ := wL.exists_naturalData_of_finite_roots hb (measure_ne_top ξL.mass univ).lt_top
  have hEmb : wL.IsEmbedding ξL.mass wL.gamma1 := ⟨rfl, rfl, w.spatialTruncate_gamma2 L⟩
  have hP := (hXi b hb wL).1
  let hi (j : Fin I.card) := finiteRoot_atom_of_measure wL (fun k => a (e k)) hmass j
  have hG j z : ‖sourceRootInterpolation wL (a (e j)) (hi j) z‖ ≤
      C * Real.exp (η₀ * (‖z‖ ^ 2 + (a (e j)) ^ 2)) :=
    (hGrowth w hw z).2 L (hb.trans hL) (a (e j)) (hi j)
  have hMomentL := hbound e ha vL ξL hNat haMass wL wL.gamma1 hEmb hP hi hG s t hst ht
  have hGaussianL : (∑ j, Real.exp (-d * (a (e j)) ^ 2)) ≤ M := by
    have heq := integral_gaussian_eq_finite_sum Finset.univ (fun j => a (e j)) hmass d
    rw [← heq]
    exact (hGaussian _ (by
      rcases hw with rfl | ⟨i, rfl⟩
      · exact Or.inl hcutoff
      · exact Or.inr ⟨i, hcutoff⟩)).2
  refine hMomentL.trans ?_
  calc
    _ ≤ A * ((t - s : Time) : ℝ) ^ m * M ^ (2*m) := by gcongr
    _ = _ := by ring

end InfiniteDyson
