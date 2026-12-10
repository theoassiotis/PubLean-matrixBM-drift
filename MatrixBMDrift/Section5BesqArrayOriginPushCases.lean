module
public import MatrixBMDrift.Section5BesqArrayOriginPushSlots

/-! The three concrete independent-pair contact cases have one common budget. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 400000
open Set Filter MeasureTheory InterlacingDiffusions
open InterlacingDiffusions.Stochastic LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

theorem lintegral_besq_full_slots_own_contact_le_pow {I : Type*} [Fintype I]
    {ν R ε : ℝ} (hν : 0 ≤ ν) (r s : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hrs : ∀ i, r i ≤ s i) (hR : 0 < R) (hε : 0 < ε) (j : I) :
    (∫⁻ p : I → ℝ × ℝ, ENNReal.ofReal (besqGapHalfCurvatureCost ε (p j).1 (p j).2)*
      (∏ i, besqGibbsPairBoxWeight ν (r i) (s i) R (p i))
      ∂Measure.pi (fun _ => volume.prod volume)) ≤ (4*ENNReal.ofReal R)^Fintype.card I := by
  exact lintegral_besq_independent_pairs_marked_le hν r s hr hrs hR j _
    (measurable_besqGapHalfCurvatureCost ε hε)
    (lintegral_besq_pairBox_own_contact_le hν (hr j) (hrs j) hR hε)

theorem lintegral_besq_pairBox_top_contact_le_four {ν r s R z ε : ℝ}
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hR : 0 < R)
    (hz : z ∈ Icc 0 R) (hε : 0 < ε) :
    (∫⁻ p : ℝ × ℝ, besqGibbsPairBoxWeight ν r s R p*
      ENNReal.ofReal (besqGapHalfCurvatureCost ε p.2 z) ∂volume.prod volume) ≤ 4*ENNReal.ofReal R := by
  have hh : ENNReal.ofReal (1/(2*(ν+1))) ≤ ENNReal.ofReal (1/2:ℝ) := by
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2*(ν+1))).mpr
    linarith
  apply (lintegral_besq_pairBox_cross_contact_le hν hr hrs hR hz hε).trans
  calc
    _ ≤ ENNReal.ofReal (8*R)*ENNReal.ofReal (1/2:ℝ) := mul_le_mul' le_rfl hh
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity : (0:ℝ)≤8*R)]
      rw [show 8*R*(1/2:ℝ)=4*R by ring,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),ENNReal.ofReal_ofNat]

theorem lintegral_besq_full_slots_top_contact_le_pow {I : Type*} [Fintype I]
    {ν R z ε : ℝ} (hν : 0 ≤ ν) (r s : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hrs : ∀ i, r i ≤ s i) (hR : 0 < R)
    (hz : z ∈ Icc 0 R) (hε : 0 < ε) (j : I) :
    (∫⁻ p : I → ℝ × ℝ, ENNReal.ofReal (besqGapHalfCurvatureCost ε (p j).2 z)*
      (∏ i, besqGibbsPairBoxWeight ν (r i) (s i) R (p i))
      ∂Measure.pi (fun _ => volume.prod volume)) ≤ (4*ENNReal.ofReal R)^Fintype.card I := by
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (besqGapHalfCurvatureCost ε p.2 z)) := by
    apply Measurable.ennreal_ofReal
    unfold besqGapHalfCurvatureCost
    exact (measurable_const.mul ((continuous_softAbsoluteCurvature ε hε).measurable.comp
      (measurable_snd.sub measurable_const))).mul
      ((measurable_const.mul measurable_snd).add measurable_const)
  exact lintegral_besq_independent_pairs_marked_le hν r s hr hrs hR j _ hm
    (lintegral_besq_pairBox_top_contact_le_four hν (hr j) (hrs j) hR hz hε)

end MatrixBMDrift
