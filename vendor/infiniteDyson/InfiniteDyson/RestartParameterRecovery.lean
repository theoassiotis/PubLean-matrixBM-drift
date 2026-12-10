module

public import InfiniteDyson.RestartVagueAnnuli

/-! Scalar and finite-degree recovery components of Assiotis–Li v1 Lemma 6.16.
The four ordered root-coordinate arrays are not assumed recovered here. -/

@[expose] public section
open Filter Set MeasureTheory
open scoped Topology ENNReal BigOperators
namespace InfiniteDyson
noncomputable section

/-- Natural data identify the linear coordinate with the genuine Borel
principal-value statistic. -/
theorem NaturalData.gamma1_eq_restartPrincipalValue
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (h : NaturalData ξ v) :
    v.gamma1 = restartPrincipalValue ξ b := h.2.2.2.limUnder_eq.symm

/-- Zero defect identifies the quadratic coordinate with the actual
reciprocal-square statistic of the configuration. -/
theorem NaturalData.delta_eq_squareTail_toReal
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (h : NaturalData ξ v) :
    v.delta = (squareTail ξ b).toReal := by
  have hmass : ξ = v.rootConfiguration := Configuration.ext_mass h.2.2.1.1.symm
  have hts : 0 ≤ v.tailSquares := add_nonneg (tsum_nonneg fun j => sq_nonneg _)
    (tsum_nonneg fun j => sq_nonneg _)
  rw [hmass, v.squareTail_rootConfiguration h.1.1, ENNReal.toReal_ofReal hts]
  exact sub_eq_zero.mp h.2.2.1.2.2

/-- The two scalar convergences in Lemma 6.16 recover the literal scalar
coordinates of every supplied natural encoding. -/
theorem NaturalData.scalar_convergence_of_statistics
    {b : ℝ} {ξn : ℕ → Configuration} {ξ : Configuration}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (hn : ∀ n, NaturalData (ξn n) (u n)) (h : NaturalData ξ v)
    (hp : Tendsto (fun n => restartPrincipalValue (ξn n) b) atTop
      (𝓝 (restartPrincipalValue ξ b)))
    (hs : Tendsto (fun n => (squareTail (ξn n) b).toReal) atTop
      (𝓝 (squareTail ξ b).toReal)) :
    Tendsto (fun n => (u n).gamma1) atTop (𝓝 v.gamma1) ∧
      Tendsto (fun n => (u n).delta) atTop (𝓝 v.delta) := by
  simpa only [(hn _).gamma1_eq_restartPrincipalValue, h.gamma1_eq_restartPrincipalValue,
    (hn _).delta_eq_squareTail_toReal, h.delta_eq_squareTail_toReal] using And.intro hp hs


private theorem tail_countingMeasure_eq_zero_inside {b : ℝ} (a : ReciprocalTail b)
    (hb : 0 < b) {sign : ℝ} (hsign : |sign| = 1) {A : Set ℝ} (_hA : MeasurableSet A)
    (hAb : ∀ x ∈ A, |x| ≤ b) : a.countingMeasure sign A = 0 := by
  rw [ReciprocalTail.countingMeasure, Measure.sum_apply_of_countable]
  apply ENNReal.tsum_eq_zero.mpr
  intro j
  by_cases hj : 0 < a.value j
  · have hn : sign*(a.value j)⁻¹ ∉ A := by
      intro hx
      have hh := hAb _ hx
      rw [a.abs_root hsign] at hh
      exact not_lt_of_ge hh (a.cutoff_lt_inv hb hj)
    simp [hj, Measure.dirac_apply, hn]
  · simp [hj]

/-- Exact finite positive inner degree, including the zero multiplicity,
as the mass of the positive half of the cutoff interval. -/
theorem ExtendedInitial.rootMeasure_Ico_zero_cutoff {b : ℝ} (v : ExtendedInitial b) (hb : 0 < b) :
    v.rootMeasure (Ico 0 b) = (v.posInner.degree : ℝ≥0∞) := by
  have hP := tail_countingMeasure_eq_zero_inside v.posTail hb (sign := 1) (by norm_num)
    measurableSet_Ico (fun x hx => by rw [abs_of_nonneg hx.1]; exact hx.2.le)
  have hN := tail_countingMeasure_eq_zero_inside v.negTail hb (sign := -1) (by norm_num)
    measurableSet_Ico (fun x hx => by rw [abs_of_nonneg hx.1]; exact hx.2.le)
  simp only [ReciprocalTail.countingMeasure, one_mul, neg_one_mul] at hP hN
  have hp : (∑ j ∈ v.posInner.indices, Measure.dirac (v.posInner.value j)) (Ico 0 b) =
      (v.posInner.indices.card : ℝ≥0∞) := by
    rw [Measure.finsetSum_apply]
    calc
      _ = ∑ j ∈ v.posInner.indices, (1 : ℝ≥0∞) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact Measure.dirac_apply_of_mem ⟨v.posInner.nonneg j,
          (v.posInner.ordered (Nat.zero_le j)).trans_lt v.posInner.belowCutoff⟩
      _ = _ := by simp

  have hn : (∑ j ∈ v.negInner.indices, Measure.dirac (-v.negInner.value j)) (Ico 0 b) = 0 := by
    rw [Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro j hj
    have hjp : 0 < v.negInner.value j := by simpa only [InnerRoots.indices, Set.Finite.mem_toFinset, mem_ofPred_eq] using hj
    have hn : -v.negInner.value j ∉ Ico 0 b := by
      intro hx
      linarith [hx.1]
    simp [hn]
  unfold rootMeasure
  rw [Measure.add_apply, Measure.add_apply, Measure.add_apply, Measure.add_apply,
    hP, hN, hp, hn, Measure.smul_apply, Measure.dirac_apply_of_mem (show (0:ℝ) ∈ Ico 0 b from ⟨le_rfl, hb⟩)]
  simp only [smul_eq_mul, mul_one, add_zero, v.zeroConvention, InnerRoots.degree,
    Nat.cast_add]
  exact add_comm _ _


 
theorem ExtendedInitial.rootMeasure_Ioo_neg_cutoff_zero {b : ℝ} (v : ExtendedInitial b) (hb : 0 < b) :
    v.rootMeasure (Ioo (-b) 0) = (v.negInner.degree : ℝ≥0∞) := by
  have hAb (x : ℝ) (hx : x ∈ Ioo (-b) 0) : |x| ≤ b := by
    rw [abs_of_neg hx.2]
    linarith [hx.1]
  have hP := tail_countingMeasure_eq_zero_inside v.posTail hb (sign := 1) (by norm_num)
    measurableSet_Ioo hAb
  have hN := tail_countingMeasure_eq_zero_inside v.negTail hb (sign := -1) (by norm_num)
    measurableSet_Ioo hAb
  simp only [ReciprocalTail.countingMeasure, one_mul, neg_one_mul] at hP hN
  have hp : (∑ j ∈ v.posInner.indices, Measure.dirac (v.posInner.value j)) (Ioo (-b) 0) = 0 := by
    rw [Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro j hj
    have hn : v.posInner.value j ∉ Ioo (-b) 0 := by
      intro hx
      exact not_lt_of_ge (v.posInner.nonneg j) hx.2
    simp [hn]
  have hn : (∑ j ∈ v.negInner.indices, Measure.dirac (-v.negInner.value j)) (Ioo (-b) 0) =
      (v.negInner.indices.card : ℝ≥0∞) := by
    rw [Measure.finsetSum_apply]
    calc
      _ = ∑ j ∈ v.negInner.indices, (1 : ℝ≥0∞) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjp : 0 < v.negInner.value j := by
          simpa only [InnerRoots.indices, Set.Finite.mem_toFinset, mem_ofPred_eq] using hj
        apply Measure.dirac_apply_of_mem
        constructor
        · have := (v.negInner.ordered (Nat.zero_le j)).trans_lt v.negInner.belowCutoff
          linarith
        · linarith
      _ = _ := by simp
  unfold rootMeasure
  rw [Measure.add_apply, Measure.add_apply, Measure.add_apply, Measure.add_apply,
    hP, hN, hp, hn, Measure.smul_apply]
  have hz : (Measure.dirac (0:ℝ)) (Ioo (-b) 0) = 0 := by simp
  rw [hz]
  simp only [smul_eq_mul, mul_zero, zero_add, add_zero, InnerRoots.degree, v.zeroConvention]

/-- The finite-degree clause of Lemma 6.16 follows from vague convergence
alone, at a limit with no atom at zero; the cutoff is already atom-free
by NaturalData. -/
theorem NaturalData.eventually_inner_degrees_eq_of_vague
    {b : ℝ} {ξn : ℕ → Configuration} {ξ : Configuration}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (hn : ∀ n, NaturalData (ξn n) (u n)) (h : NaturalData ξ v)
    (hvague : Tendsto ξn atTop (𝓝 ξ)) (hzero : ξ.mass {0} = 0) :
    ∀ᶠ n in atTop, (u n).posInner.degree = v.posInner.degree ∧
      (u n).negInner.degree = v.negInner.degree := by
  have hp := eventually_interval_mass_eq_of_vague hvague hzero h.1.2.1
    (S := Ico 0 b) measurableSet_Ico Ioo_subset_Ico_self Ico_subset_Icc_self
  have hm := eventually_interval_mass_eq_of_vague hvague h.1.2.2 hzero
    (S := Ioo (-b) 0) measurableSet_Ioo Subset.rfl Ioo_subset_Icc_self
  filter_upwards [hp, hm] with n hpn hmn
  have hpp := (u n).rootMeasure_Ico_zero_cutoff (hn n).1.1
  have hpm := v.rootMeasure_Ico_zero_cutoff h.1.1
  have hnp := (u n).rootMeasure_Ioo_neg_cutoff_zero (hn n).1.1
  have hnm := v.rootMeasure_Ioo_neg_cutoff_zero h.1.1
  rw [(hn n).2.2.1.1] at hpp hnp
  rw [h.2.2.1.1] at hpm hnm
  constructor
  · exact_mod_cast hpp.symm.trans (hpn.trans hpm)
  · exact_mod_cast hnp.symm.trans (hmn.trans hnm)






theorem NaturalData.converges_of_root_coordinates_and_statistics
    {b : ℝ} {ξn : ℕ → Configuration} {ξ : Configuration}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (hn : ∀ n, NaturalData (ξn n) (u n)) (h : NaturalData ξ v)
    (hvague : Tendsto ξn atTop (𝓝 ξ)) (hzero : ξ.mass {0} = 0)
    (hp : Tendsto (fun n => restartPrincipalValue (ξn n) b) atTop
      (𝓝 (restartPrincipalValue ξ b)))
    (hs : Tendsto (fun n => (squareTail (ξn n) b).toReal) atTop
      (𝓝 (squareTail ξ b).toReal))
    (hpt : ∀ j, Tendsto (fun n => (u n).posTail.value j) atTop (𝓝 (v.posTail.value j)))
    (hnt : ∀ j, Tendsto (fun n => (u n).negTail.value j) atTop (𝓝 (v.negTail.value j)))
    (hpi : ∀ j, Tendsto (fun n => (u n).posInner.value j) atTop (𝓝 (v.posInner.value j)))
    (hni : ∀ j, Tendsto (fun n => (u n).negInner.value j) atTop (𝓝 (v.negInner.value j))) :
    ExtendedInitial.Converges u v := by
  obtain ⟨hγ, hδ⟩ := NaturalData.scalar_convergence_of_statistics hn h hp hs
  exact ⟨hpt, hnt, hpi, hni, NaturalData.eventually_inner_degrees_eq_of_vague hn h hvague hzero, hγ, hδ⟩

end
end InfiniteDyson
