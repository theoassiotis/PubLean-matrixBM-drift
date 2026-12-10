module
public import MatrixBMDrift.Section5BesqArrayOriginPushFubini

/-! The uniform conditional pair bound tensorizes even when the contact
point is a measurable coordinate of another independent pair. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 300000
open Set Filter MeasureTheory InterlacingDiffusions
open InterlacingDiffusions.Stochastic LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- A marked pair can be integrated first, leaving the exact product of
the ordinary masses of every other independent pair. -/
theorem lintegral_marked_pair_rest_le
    {I E : Type*} [Fintype I] [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] (W : E → ℝ≥0∞) (hW : Measurable W)
    (V : I → E → ℝ≥0∞) (hV : ∀ i, Measurable (V i))
    (F : E × (I → E) → ℝ≥0∞) (hF : Measurable F)
    (D C : ℝ≥0∞) (hD : D ≠ ⊤)
    (hInner : ∀ q, (∫⁻ p, W p*F (p,q) ∂μ) ≤ D)
    (hMass : ∀ i, (∫⁻ p, V i p ∂μ) ≤ C) :
    (∫⁻ pq : E × (I → E), W pq.1*F pq*(∏ i, V i (pq.2 i))
      ∂μ.prod (Measure.pi fun _ => μ)) ≤ D*C^Fintype.card I := by
  have hm : Measurable (fun pq : E × (I → E) => W pq.1*F pq*(∏ i, V i (pq.2 i))) :=
    ((hW.comp measurable_fst).mul hF).mul
      (Finset.measurable_prod Finset.univ (fun i _ => (hV i).comp ((measurable_pi_apply i).comp measurable_snd)))
  rw [lintegral_prod_symm' _ hm]
  calc
    _ = ∫⁻ q : I → E, (∫⁻ p, W p*F (p,q) ∂μ)*(∏ i, V i (q i)) ∂Measure.pi (fun _ => μ) := by
      apply lintegral_congr
      intro q
      have hsec : Measurable (fun p : E => W p*F (p,q)) :=
        hW.mul (hF.comp (measurable_id.prodMk measurable_const))
      dsimp only
      exact lintegral_mul_const _ hsec
    _ ≤ ∫⁻ q : I → E, D*(∏ i, V i (q i)) ∂Measure.pi (fun _ => μ) :=
      lintegral_mono (fun q => mul_le_mul' (hInner q) le_rfl)
    _ = D*(∏ i, ∫⁻ p, V i p ∂μ) := by
      rw [lintegral_const_mul' _ _ hD,lintegral_finite_prod_eq_prod _ _ hV]
    _ ≤ _ := mul_le_mul' le_rfl ((Finset.prod_le_prod (fun i _ => hMass i)).trans_eq (by simp))

/-- Actual across-pair contact estimate with the other particle allowed
to depend measurably on every remaining pair coordinate. -/
theorem lintegral_besq_pairs_cross_contact_le
    {I : Type*} [Fintype I] {ν r₀ s₀ R ε : ℝ}
    (hν : 0 ≤ ν) (hr₀ : 0 ≤ r₀) (hrs₀ : r₀ ≤ s₀)
    (r s : I → ℝ) (hr : ∀ i, 0 ≤ r i) (hrs : ∀ i, r i ≤ s i)
    (hR : 0 < R) (hε : 0 < ε)
    (z : (I → ℝ × ℝ) → ℝ) (hzm : Measurable z) (hz : ∀ q, z q ∈ Icc 0 R) :
    (∫⁻ pq : (ℝ × ℝ) × (I → ℝ × ℝ),
      besqGibbsPairBoxWeight ν r₀ s₀ R pq.1 *
        ENNReal.ofReal (besqGapHalfCurvatureCost ε pq.1.2 (z pq.2)) *
        (∏ i, besqGibbsPairBoxWeight ν (r i) (s i) R (pq.2 i))
      ∂(volume.prod volume).prod (Measure.pi fun _ => volume.prod volume)) ≤
    (ENNReal.ofReal (8*R)*ENNReal.ofReal (1/(2*(ν+1)))) *
      (ENNReal.ofReal (1/(2*(ν+1)))*ENNReal.ofReal R)^Fintype.card I := by
  have hF : Measurable (fun pq : (ℝ × ℝ) × (I → ℝ × ℝ) =>
      ENNReal.ofReal (besqGapHalfCurvatureCost ε pq.1.2 (z pq.2))) := by
    apply Measurable.ennreal_ofReal
    unfold besqGapHalfCurvatureCost
    have hy : Measurable (fun pq : (ℝ × ℝ) × (I → ℝ × ℝ) => pq.1.2) := measurable_snd.comp measurable_fst
    have hz' := hzm.comp (measurable_snd : Measurable (Prod.snd : (ℝ × ℝ) × (I → ℝ × ℝ) → _))
    exact (measurable_const.mul ((continuous_softAbsoluteCurvature ε hε).measurable.comp
      (hy.sub hz'))).mul ((measurable_const.mul hy).add (measurable_const.mul hz'))
  apply lintegral_marked_pair_rest_le (volume.prod volume)
    (besqGibbsPairBoxWeight ν r₀ s₀ R) (measurable_besqGibbsPairBoxWeight hν r₀ s₀ R)
    (fun i => besqGibbsPairBoxWeight ν (r i) (s i) R)
    (fun i => measurable_besqGibbsPairBoxWeight hν (r i) (s i) R)
    (fun pq => ENNReal.ofReal (besqGapHalfCurvatureCost ε pq.1.2 (z pq.2)))
    hF
    _ _ (by finiteness)
  · intro q
    dsimp only
    exact lintegral_besq_pairBox_cross_contact_le hν hr₀ hrs₀ hR (hz q) hε
  · intro i
    exact lintegral_besq_pairBox_le hν (hr i) (hrs i) hR

/-- A convenient rate- and index-uniform polynomial budget for assembly. -/
theorem lintegral_besq_pairs_cross_contact_le_simple
    {I : Type*} [Fintype I] {ν r₀ s₀ R ε : ℝ}
    (hν : 0 ≤ ν) (hr₀ : 0 ≤ r₀) (hrs₀ : r₀ ≤ s₀)
    (r s : I → ℝ) (hr : ∀ i, 0 ≤ r i) (hrs : ∀ i, r i ≤ s i)
    (hR : 0 < R) (hε : 0 < ε)
    (z : (I → ℝ × ℝ) → ℝ) (hzm : Measurable z) (hz : ∀ q, z q ∈ Icc 0 R) :
    (∫⁻ pq : (ℝ × ℝ) × (I → ℝ × ℝ),
      besqGibbsPairBoxWeight ν r₀ s₀ R pq.1 *
        ENNReal.ofReal (besqGapHalfCurvatureCost ε pq.1.2 (z pq.2)) *
        (∏ i, besqGibbsPairBoxWeight ν (r i) (s i) R (pq.2 i))
      ∂(volume.prod volume).prod (Measure.pi fun _ => volume.prod volume)) ≤
      ENNReal.ofReal (8*R)*(ENNReal.ofReal R)^Fintype.card I := by
  apply (lintegral_besq_pairs_cross_contact_le hν hr₀ hrs₀ r s hr hrs hR hε z hzm hz).trans
  have hc : ENNReal.ofReal (1/(2*(ν+1))) ≤ 1 := by
    apply (ENNReal.ofReal_le_ofReal (show 1/(2*(ν+1)) ≤ (1:ℝ) from ?_)).trans_eq (by norm_num)
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2*(ν+1))).mpr
    linarith
  exact mul_le_mul' (mul_le_of_le_one_right' hc)
    (pow_le_pow_left' (mul_le_of_le_one_left' hc) _)

theorem lintegral_besq_pairs_cross_contact_le_four
    {I : Type*} [Fintype I] {ν r₀ s₀ R ε : ℝ}
    (hν : 0 ≤ ν) (hr₀ : 0 ≤ r₀) (hrs₀ : r₀ ≤ s₀)
    (r s : I → ℝ) (hr : ∀ i, 0 ≤ r i) (hrs : ∀ i, r i ≤ s i)
    (hR : 0 < R) (hε : 0 < ε)
    (z : (I → ℝ × ℝ) → ℝ) (hzm : Measurable z) (hz : ∀ q, z q ∈ Icc 0 R) :
    (∫⁻ pq : (ℝ × ℝ) × (I → ℝ × ℝ),
      besqGibbsPairBoxWeight ν r₀ s₀ R pq.1 *
        ENNReal.ofReal (besqGapHalfCurvatureCost ε pq.1.2 (z pq.2)) *
        (∏ i, besqGibbsPairBoxWeight ν (r i) (s i) R (pq.2 i))
      ∂(volume.prod volume).prod (Measure.pi fun _ => volume.prod volume)) ≤
      ENNReal.ofReal (4*R)*(ENNReal.ofReal R)^Fintype.card I := by
  apply (lintegral_besq_pairs_cross_contact_le hν hr₀ hrs₀ r s hr hrs hR hε z hzm hz).trans
  have hh : ENNReal.ofReal (1/(2*(ν+1))) ≤ ENNReal.ofReal (1/2:ℝ) := by
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2*(ν+1))).mpr
    linarith
  have hc : ENNReal.ofReal (1/(2*(ν+1))) ≤ 1 := hh.trans (by norm_num)
  have hD : ENNReal.ofReal (8*R)*ENNReal.ofReal (1/(2*(ν+1))) ≤ ENNReal.ofReal (4*R) := by
    calc
      _ ≤ ENNReal.ofReal (8*R)*ENNReal.ofReal (1/2:ℝ) := mul_le_mul' le_rfl hh
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity : (0:ℝ)≤8*R)]; congr 1; ring
  exact mul_le_mul' hD (pow_le_pow_left' (mul_le_of_le_one_left' hc) _)

end MatrixBMDrift
