module

public import MatrixBMDrift.Section5DegenerateArrayLinks

/-! Physical support of the actual normalized unperturbed initial Gibbs
product, independently of any supplied dynamics. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
namespace MatrixBMDrift

private theorem same_support {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (m : ℕ)
    (y : Row (m+1)) (hy : y ∈ positiveChamber (m+1)) :
    ∀ᵐ x ∂degenerateArraySameLink a b m y,
      x ∈ positiveChamber (m+1) ∧ MatrixBMDrift.equalInterlaces x y := by
  let z : interiorStrictChamber (Ioi 0) (m+1) :=
    ⟨y,positiveChamber_eq_interiorStrictChamber (m+1) ▸ hy⟩
  rw [show y = z.val from rfl,degenerateArraySameLink_coe]
  have hf : Measurable (fun q : DegenerateEqualPair m => (liveYProjection q).val) :=
    measurable_subtype_coe.comp measurable_liveYProjection
  have hset : MeasurableSet {x : Row (m+1) | x ∈ positiveChamber (m+1) ∧ MatrixBMDrift.equalInterlaces x y} :=
    (measurableSet_positiveChamber _).inter (by
      have H := ((isClosed_equalInterlacing (m+1)).measurableSet.preimage
        (show Measurable (fun x : Row (m+1) => (y,x)) from measurable_const.prodMk measurable_id))
      convert H using 1
      ext x
      exact equalInterlaces_iff_upstream x y)
  apply (ae_map_iff hf.aemeasurable hset).mpr
  have hFibre := ae_normalizedPhysicalWeightedFibreKernel_upper isOpen_Ioi
    (isClosed_equalInterlacing (m+1)) (measurable_degenerateSpeed R)
    (fun _ => ENNReal.ofReal_ne_top)
    ((measurable_degeneratePrimalWeight a b m).comp measurable_liveYProjection) z
  filter_upwards [hFibre] with q hq
  refine ⟨?_,?_⟩
  · rw [positiveChamber_eq_interiorStrictChamber]
    exact (liveYProjection q).property
  · apply (equalInterlaces_iff_upstream _ _).mpr
    have h : InterlacingDiffusions.equalInterlaces q.val.1 q.val.2 := q.property.1
    rw [hq] at h
    exact h

private theorem grow_support {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (m : ℕ)
    (y : Row (m+2)) (hy : y ∈ positiveChamber (m+2)) :
    ∀ᵐ x ∂degenerateArrayGrowLink a b m y,
      x ∈ positiveChamber (m+1) ∧ MatrixBMDrift.unequalInterlaces x y := by
  let z : interiorStrictChamber (Ioi 0) (m+2) :=
    ⟨y,positiveChamber_eq_interiorStrictChamber (m+2) ▸ hy⟩
  rw [show y = z.val from rfl,degenerateArrayGrowLink_coe]
  have hf : Measurable (fun q : DegenerateUnequalPair m => (liveYProjection q).val) :=
    measurable_subtype_coe.comp measurable_liveYProjection
  have hset : MeasurableSet {x : Row (m+1) | x ∈ positiveChamber (m+1) ∧ MatrixBMDrift.unequalInterlaces x y} :=
    (measurableSet_positiveChamber _).inter
      ((isClosed_unequalInterlacing (m+1)).measurableSet.preimage (measurable_const.prodMk measurable_id))
  apply (ae_map_iff hf.aemeasurable hset).mpr
  have hFibre := ae_normalizedPhysicalWeightedFibreKernel_upper isOpen_Ioi
    (isClosed_unequalInterlacing (m+1)) (measurable_degenerateScale R)
    (fun _ => ENNReal.ofReal_ne_top)
    ((measurable_degenerateDualWeight a b m).comp measurable_liveYProjection) z
  filter_upwards [hFibre] with q hq
  refine ⟨?_,?_⟩
  · rw [positiveChamber_eq_interiorStrictChamber]
    exact (liveYProjection q).property
  · apply (unequalInterlaces_iff_upstream _ _).mpr
    have h : InterlacingDiffusions.unequalInterlaces q.val.1 q.val.2 := q.property.1
    rw [hq] at h
    exact h

/-- The normalized link product has physical interlacing support and its
literal prescribed top, without any SDE or noncollision premise. -/
theorem degenerateArrayGibbsKernel_support {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    {n : ℕ} (hn : 0 < n) (z : Row n) (hz : z ∈ positiveChamber n) :
    ∀ᵐ x ∂degenerateArrayGibbsKernel R hE hn z,
      InHalfArray x ∧ topRow hn x = z := by
  letI : ∀ m, IsMarkovKernel (degenerateArraySameLink a b m) := degenerateArraySameLink_markov R hE
  letI : ∀ m, IsMarkovKernel (degenerateArrayGrowLink a b m) := degenerateArrayGrowLink_markov R hE
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  induction m with
  | zero =>
    rw [degenerateArrayGibbsKernel,alternatingHalfArrayKernel_one]
    exact (ae_dirac_iff ((measurableSet_InHalfArray _).inter
      (measurableSet_eq_fun (measurable_topRow hn) measurable_const))).mpr
      ⟨singletonHalfArray_mem hz,topRow_singletonHalfArray z⟩
  | succ m ih =>
    let Good : Set (HalfArray (m+2)) := {x | InHalfArray x ∧ topRow hn x = z}
    have hGood : MeasurableSet Good := (measurableSet_InHalfArray _).inter
      (measurableSet_eq_fun (measurable_topRow hn) measurable_const)
    rw [ae_iff]
    change degenerateArrayGibbsKernel R hE hn z Goodᶜ = 0
    rw [← lintegral_indicator_one hGood.compl,degenerateArrayGibbsKernel]
    rw [lintegral_alternatingHalfArrayKernel_step m (degenerateArraySameLink a b)
      (degenerateArrayGrowLink a b) z (Goodᶜ.indicator (1 : HalfArray (m+2) → ℝ≥0∞))
        (measurable_const.indicator hGood.compl)]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [grow_support R m z hz] with y hy
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [same_support R m y hy.1] with u hu
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ih (by omega) u hu.1] with x hx
    have hm : 0 < m+1 := by omega
    have hIn : InHalfArray (appendHalfArray hm x y z) :=
      (inHalfArray_append_iff hm x y z).mpr
        ⟨hx.1,hy.1,hz,hx.2 ▸ hu.2,hy.2⟩
    have hg : appendHalfArray hm x y z ∈ Good :=
      ⟨hIn,topRow_appendHalfArray hm x y z⟩
    simp only [indicator_of_notMem (show appendHalfArray hm x y z ∉ Goodᶜ from not_not_intro hg),Pi.zero_apply]

/-- A strict positive top law gives a strict positive interlacing full
initial Gibbs array, independently of any supplied path process. -/
theorem degenerateArrayGibbsLaw_support {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    {n : ℕ} (hn : 0 < n) (M : Measure (Row n))
    (hM : M (positiveChamber n)ᶜ = 0) :
    ∀ᵐ x ∂degenerateArrayGibbsLaw R hE hn M, InHalfArray x := by
  rw [ae_iff]
  change (M.bind (degenerateArrayGibbsKernel R hE hn)) {x | InHalfArray x}ᶜ = 0
  rw [Measure.bind_apply (measurableSet_InHalfArray n).compl (Kernel.aemeasurable _)]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [show ∀ᵐ z ∂M, z ∈ positiveChamber n from ae_iff.mpr hM] with z hz
  exact ae_iff.mp ((degenerateArrayGibbsKernel_support R hE hn z hz).mono fun _ h => h.1)

end MatrixBMDrift
