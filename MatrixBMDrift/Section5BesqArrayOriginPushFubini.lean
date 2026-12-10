module
public import MatrixBMDrift.Section5BesqArrayOriginPushIntegrals
public import Mathlib.MeasureTheory.Integral.Pi

/-! Finite nonnegative tensor products and the actual paired BESQ factors. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set Filter MeasureTheory InterlacingDiffusions
open InterlacingDiffusions.Stochastic LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- Nonnegative finite-product Fubini, including functions with infinite mass. -/
theorem lintegral_fin_prod_eq_prod {n : ℕ} {E : Fin n → Type*}
    [∀ i, MeasurableSpace (E i)] (μ : (i : Fin n) → Measure (E i)) [∀ i, SigmaFinite (μ i)]
    (f : (i : Fin n) → E i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : (i : Fin n) → E i, ∏ i, f i (x i) ∂Measure.pi μ) =
      ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ∫⁻ x : E 0 × ((i : Fin n) → E i.succ),
          f 0 x.1 * ∏ i : Fin n, f i.succ (x.2 i)
          ∂((μ 0).prod (Measure.pi fun i => μ i.succ)) := by
        rw [((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_map_equiv]
        simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
          Fin.prod_univ_succ,Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.cons_succ,
          Fin.zero_succAbove,cast_eq,Fin.cons_zero]
      _ = (∫⁻ x, f 0 x ∂μ 0) * ∏ i : Fin n, ∫⁻ x, f i.succ x ∂μ i.succ := by
        have hg : Measurable (fun x : (i : Fin n) → E i.succ => ∏ i, f i.succ (x i)) :=
          Finset.measurable_prod Finset.univ (fun i _ => (hf i.succ).comp (measurable_pi_apply i))
        rw [lintegral_prod_mul (f := f 0) (g := fun x : (i : Fin n) → E i.succ => ∏ i, f i.succ (x i))
          (hf 0).aemeasurable hg.aemeasurable]
        rw [ih _ _ (fun i => hf i.succ)]
      _ = _ := by rw [Fin.prod_univ_succ]

/-- Arbitrary finite-index version of nonnegative product Fubini. -/
theorem lintegral_finite_prod_eq_prod {I : Type*} [Fintype I] {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] (μ : (i : I) → Measure (E i)) [∀ i, SigmaFinite (μ i)]
    (f : (i : I) → E i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : (i : I) → E i, ∏ i, f i (x i) ∂Measure.pi μ) =
      ∏ i, ∫⁻ x, f i x ∂μ i := by
  let e := (Fintype.equivFin I).symm
  rw [(measurePreserving_piCongrLeft _ e).lintegral_map_equiv]
  simp_rw [← e.prod_comp,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
  exact lintegral_fin_prod_eq_prod _ _ (fun i => hf _)

/-- An actual scalar Gibbs pair, extended by zero outside its full positive
interlacing triangle and a maximum-coordinate box. -/
def besqGibbsPairBoxWeight (ν r s R : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  if 0<p.1 ∧ p.1<p.2 ∧ p.2<R then ENNReal.ofReal (besqGibbsScalarPairWeight ν r s p.1 p.2) else 0

lemma measurable_besqGibbsPairBoxWeight {ν : ℝ} (hν : 0 ≤ ν) (r s R : ℝ) :
    Measurable (besqGibbsPairBoxWeight ν r s R) := by
  let S : Set (ℝ × ℝ) := {p | 0<p.1 ∧ p.1<p.2 ∧ p.2<R}
  have hS : MeasurableSet S := by dsimp [S]; measurability
  let f (p : ℝ × ℝ) := besselPhi ν s p.1*besselPhi ν r p.1*
    ((1/2:ℝ)*Real.exp (Real.log p.1*ν)) *
    (besselPhi ν s p.2)⁻¹^2 * Real.exp (Real.log p.2*(-ν-1))
  have hψ (t : ℝ) : Measurable (besselPhi ν t) := (contDiff_besselPhi hν t).continuous.measurable
  have he1 : Measurable (fun p : ℝ × ℝ => Real.exp (Real.log p.1*ν)) :=
    ((Real.measurable_log.comp measurable_fst).mul_const ν).exp
  have he2 : Measurable (fun p : ℝ × ℝ => Real.exp (Real.log p.2*(-ν-1))) :=
    ((Real.measurable_log.comp measurable_snd).mul_const (-ν-1)).exp
  have hfm : Measurable f :=
    (((((hψ s).comp measurable_fst).mul ((hψ r).comp measurable_fst)).mul
      (measurable_const.mul he1)).mul (((hψ s).comp measurable_snd).inv.pow_const 2)).mul he2
  have hm := hfm.ennreal_ofReal.indicator hS
  convert hm using 1
  funext p
  change (if p ∈ S then ENNReal.ofReal (besqGibbsScalarPairWeight ν r s p.1 p.2) else 0) =
    S.indicator (fun p => ENNReal.ofReal (f p)) p
  by_cases hp : p ∈ S
  · rw [if_pos hp,indicator_of_mem hp]
    have hx : 0<p.1 := hp.1
    have hy : 0<p.2 := hx.trans hp.2.1
    dsimp [f,besqGibbsScalarPairWeight]
    rw [speedDensity_bessel hx,scaleDensity_bessel hy,Real.rpow_def_of_pos hx,Real.rpow_def_of_pos hy]
  · rw [if_neg hp,indicator_of_notMem hp]

/-- Literal two-dimensional Fubini on the independent-pair triangle. -/
theorem lintegral_besq_pairBox_mul {ν : ℝ} (hν : 0 ≤ ν) (r s R : ℝ)
    (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, besqGibbsPairBoxWeight ν r s R p*F p ∂(volume.prod volume)) =
      ∫⁻ y in Ioo 0 R, ∫⁻ x in Ioo 0 y, ENNReal.ofReal (besqGibbsScalarPairWeight ν r s x y)*F (x,y) := by
  have hm : Measurable (fun p => besqGibbsPairBoxWeight ν r s R p*F p) :=
    (measurable_besqGibbsPairBoxWeight hν r s R).mul hF
  rw [lintegral_prod_symm' (fun p => besqGibbsPairBoxWeight ν r s R p*F p) hm]
  rw [← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ Ioo 0 R
  · rw [indicator_of_mem hy,← lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ Ioo 0 y
    · rw [indicator_of_mem hx]
      simp [besqGibbsPairBoxWeight,hx.1,hx.2,hy.2]
    · rw [indicator_of_notMem hx]
      have he : ¬(0<x ∧ x<y ∧ y<R) := fun h => hx ⟨h.1,h.2.1⟩
      simp [besqGibbsPairBoxWeight,he]

  · have he (x : ℝ) : ¬(0<x ∧ x<y ∧ y<R) := by
      intro hx
      exact hy ⟨hx.1.trans hx.2.1,hx.2.2⟩
    simp [besqGibbsPairBoxWeight,he,hy]

/-- The full independent-pair box has finite mass of the expected spatial
power. All rate dependence is eliminated from the numerical upper bound. -/
theorem lintegral_besq_pairBox_le {ν r s R : ℝ} (hν : 0 ≤ ν)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hR : 0 < R) :
    (∫⁻ p, besqGibbsPairBoxWeight ν r s R p ∂(volume.prod volume)) ≤
      ENNReal.ofReal (1/(2*(ν+1)))*ENNReal.ofReal R := by
  have he := lintegral_besq_pairBox_mul hν r s R (fun _ => 1) measurable_const
  simp only [mul_one] at he
  rw [he]
  apply (setLIntegral_mono' measurableSet_Ioo (fun y hy => lintegral_besq_gibbs_scalar_pair_le hν hr hrs hy.1)).trans_eq
  rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero]

/-- Tensorized mass bound for every finite family of actual independent
BESQ pairs; this is the receiver for dropping additional interlacing walls. -/
theorem lintegral_besq_independent_pairs_le {I : Type*} [Fintype I]
    {ν R : ℝ} (hν : 0 ≤ ν) (r s : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hrs : ∀ i, r i ≤ s i) (hR : 0 < R) :
    (∫⁻ p : I → ℝ × ℝ, ∏ i, besqGibbsPairBoxWeight ν (r i) (s i) R (p i)
      ∂Measure.pi (fun _ => volume.prod volume)) ≤
      (ENNReal.ofReal (1/(2*(ν+1)))*ENNReal.ofReal R)^Fintype.card I := by
  rw [lintegral_finite_prod_eq_prod _ _ (fun i => measurable_besqGibbsPairBoxWeight hν (r i) (s i) R)]
  apply (Finset.prod_le_prod (fun i _ => lintegral_besq_pairBox_le hν (hr i) (hrs i) hR)).trans_eq
  simp only [Finset.prod_const,Finset.card_univ]

lemma measurable_besqGapHalfCurvatureCost (ε : ℝ) (hε : 0 < ε) :
    Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (besqGapHalfCurvatureCost ε p.1 p.2)) := by
  apply Measurable.ennreal_ofReal
  unfold besqGapHalfCurvatureCost
  exact (measurable_const.mul ((continuous_softAbsoluteCurvature ε hε).measurable.comp
    (measurable_fst.sub measurable_snd))).mul
    ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))

/-- Contact between the two coordinates of one actual pair costs at most
4R after integrating the entire independent pair box. -/
theorem lintegral_besq_pairBox_own_contact_le {ν r s R ε : ℝ}
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hR : 0 < R) (hε : 0 < ε) :
    (∫⁻ p, besqGibbsPairBoxWeight ν r s R p*
      ENNReal.ofReal (besqGapHalfCurvatureCost ε p.1 p.2) ∂volume.prod volume) ≤
      4*ENNReal.ofReal R := by
  rw [lintegral_besq_pairBox_mul hν r s R _ (measurable_besqGapHalfCurvatureCost ε hε)]
  calc
    _ ≤ ∫⁻ _y in Ioo 0 R, (4:ℝ≥0∞) := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro y hy
      have he : (∫⁻ x in Ioo 0 y, ENNReal.ofReal (besqGibbsScalarPairWeight ν r s x y)*
          ENNReal.ofReal (besqGapHalfCurvatureCost ε x y)) =
          ∫⁻ x in Ioo 0 y, ENNReal.ofReal (besqGapHalfCurvatureCost ε x y*besqGibbsScalarPairWeight ν r s x y) := by
        apply setLIntegral_congr_fun measurableSet_Ioo
        intro x hx
        dsimp only
        rw [ENNReal.ofReal_mul (besqGapHalfCurvatureCost_nonneg ε hx.1.le hy.1.le),mul_comm]
      rw [he]
      exact lintegral_besq_gibbs_pair_contact_le_four hν hr hrs hy.1 hε
    _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero]

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000

/-- A contact between the even coordinate and any fixed particle in the
box has the across-pair bound, after both pair coordinates are integrated. -/
theorem lintegral_besq_pairBox_cross_contact_le {ν r s R z ε : ℝ}
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hR : 0 < R)
    (hz : z ∈ Icc 0 R) (hε : 0 < ε) :
    (∫⁻ p, besqGibbsPairBoxWeight ν r s R p*
      ENNReal.ofReal (besqGapHalfCurvatureCost ε p.2 z) ∂volume.prod volume) ≤
      ENNReal.ofReal (8*R)*ENNReal.ofReal (1/(2*(ν+1))) := by
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (besqGapHalfCurvatureCost ε p.2 z)) := by
    apply Measurable.ennreal_ofReal
    unfold besqGapHalfCurvatureCost
    exact (measurable_const.mul ((continuous_softAbsoluteCurvature ε hε).measurable.comp
      (measurable_snd.sub measurable_const))).mul
      ((measurable_const.mul measurable_snd).add measurable_const)
  calc
    _ = ∫⁻ y in Ioo 0 R, ∫⁻ x in Ioo 0 y, ENNReal.ofReal
        (besqGapHalfCurvatureCost ε y z*besqGibbsScalarPairWeight ν r s x y) := by
      rw [lintegral_besq_pairBox_mul hν r s R _ hm]
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro y hy
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro x hx
      dsimp only
      rw [ENNReal.ofReal_mul (besqGapHalfCurvatureCost_nonneg ε hy.1.le hz.1),mul_comm]
    _ ≤ _ := lintegral_besq_gibbs_pair_cross_contact_le hν hr hrs hR hz hε

set_option maxHeartbeats 600000

/-- Tensorizing a marked single-pair contact bound gives the correct
maximum-coordinate polynomial degree: one power R per independent pair. -/
theorem lintegral_besq_independent_pairs_marked_le {I : Type*} [Fintype I]
    {ν R : ℝ} (hν : 0 ≤ ν) (r s : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hrs : ∀ i, r i ≤ s i) (hR : 0 < R)
    (j : I) (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F)
    (hLocal : (∫⁻ p, besqGibbsPairBoxWeight ν (r j) (s j) R p*F p ∂volume.prod volume) ≤
      4*ENNReal.ofReal R) :
    (∫⁻ p : I → ℝ × ℝ, F (p j)*∏ i, besqGibbsPairBoxWeight ν (r i) (s i) R (p i)
      ∂Measure.pi (fun _ => volume.prod volume)) ≤
      (4*ENNReal.ofReal R)^Fintype.card I := by
  classical
  let f (i : I) (p : ℝ × ℝ) := (if i=j then F p else 1)*besqGibbsPairBoxWeight ν (r i) (s i) R p
  have hm (i : I) : Measurable (f i) := by
    have hWi := measurable_besqGibbsPairBoxWeight hν (r i) (s i) R
    dsimp only [f]
    by_cases hi : i=j
    · simp only [hi,ite_true]
      exact hF.mul (measurable_besqGibbsPairBoxWeight hν (r j) (s j) R)
    · simp only [hi,ite_false,one_mul]
      exact hWi
  have he (p : I → ℝ × ℝ) : F (p j)*∏ i, besqGibbsPairBoxWeight ν (r i) (s i) R (p i) =
      ∏ i, f i (p i) := by
    change _ = ∏ i, (if i=j then F (p i) else 1)*besqGibbsPairBoxWeight ν (r i) (s i) R (p i)
    rw [Finset.prod_mul_distrib,Finset.prod_ite_eq_of_mem' Finset.univ j (fun i => F (p i)) (Finset.mem_univ j)]
  have hbound (i : I) : (∫⁻ p, f i p ∂volume.prod volume) ≤ 4*ENNReal.ofReal R := by
    by_cases hi : i=j
    · subst i
      simpa only [f,ite_true,mul_comm] using hLocal
    · simp only [f,hi,ite_false,one_mul]
      apply (lintegral_besq_pairBox_le hν (hr i) (hrs i) hR).trans
      apply mul_le_mul' _ le_rfl
      have hb : 1/(2*(ν+1)) ≤ (4:ℝ) := by
        apply (div_le_iff₀ (by positivity : (0:ℝ)<2*(ν+1))).mpr
        linarith
      exact (ENNReal.ofReal_le_ofReal hb).trans_eq (by norm_num)
  simp_rw [he]
  rw [lintegral_finite_prod_eq_prod _ _ hm]
  exact (Finset.prod_le_prod (fun i _ => hbound i)).trans_eq (by simp)

end MatrixBMDrift
