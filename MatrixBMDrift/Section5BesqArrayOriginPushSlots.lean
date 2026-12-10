module
public import MatrixBMDrift.Section5BesqArrayOriginPushJoint
public import MatrixBMDrift.Section5BesqArrayOriginPushCross

/-! Exact single-slot separation for independent BESQ pair integrations. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 400000
open Set Filter MeasureTheory InterlacingDiffusions
open InterlacingDiffusions.Stochastic LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- Separate one pair slot while retaining the original labels of every
remaining independent pair. -/
def besqPairSlotSplit {I : Type*} [DecidableEq I] (j : I) :
    (I → ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × ({i : I // i ≠ j} → ℝ × ℝ) := by
  letI : Unique {i : I // i=j} :=
    { default := ⟨j,rfl⟩, uniq := fun i => Subtype.ext i.property }
  exact (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => ℝ × ℝ) (fun i => i=j)).trans
    ((MeasurableEquiv.piUnique (fun _ : {i : I // i=j} => ℝ × ℝ)).prodCongr (MeasurableEquiv.refl _))

lemma besqPairSlotSplit_fst {I : Type*} [DecidableEq I] (j : I) (p : I → ℝ × ℝ) :
    (besqPairSlotSplit j p).1=p j := rfl
lemma besqPairSlotSplit_snd {I : Type*} [DecidableEq I] (j : I) (p : I → ℝ × ℝ)
    (i : {i : I // i ≠ j}) : (besqPairSlotSplit j p).2 i=p i.val := rfl

lemma measurePreserving_besqPairSlotSplit {I : Type*} [Fintype I] [DecidableEq I] (j : I) :
    MeasurePreserving (besqPairSlotSplit j)
      (Measure.pi fun _ => (volume : Measure ℝ).prod volume)
      (((volume : Measure ℝ).prod volume).prod (Measure.pi fun _ : {i : I // i ≠ j} => volume.prod volume)) := by
  letI : Unique {i : I // i=j} :=
    { default := ⟨j,rfl⟩, uniq := fun i => Subtype.ext i.property }
  letI : Fintype {i : I // i=j} := Subtype.fintype _
  exact ((measurePreserving_piUnique (fun _ : {i : I // i=j} => (volume : Measure ℝ).prod volume)).prod
    (MeasurePreserving.id (Measure.pi fun _ : {i : I // i ≠ j} => (volume : Measure ℝ).prod volume))).comp
      (measurePreserving_piEquivPiSubtypeProd (α := fun _ : I => ℝ × ℝ) (fun _ : I => (volume : Measure ℝ).prod volume) (fun i => i=j))

lemma besqPairSlotSplit_prod {I : Type*} [Fintype I] [DecidableEq I]
    (j : I) (W : I → (ℝ × ℝ) → ℝ≥0∞) (p : I → ℝ × ℝ) :
    (∏ i, W i (p i)) = W j (besqPairSlotSplit j p).1 *
      ∏ i : {i : I // i ≠ j}, W i.val ((besqPairSlotSplit j p).2 i) := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : I => i=j) (fun i => W i (p i))]
  congr 1
  · letI : Unique {i : I // i=j} :=
      { default := ⟨j,rfl⟩, uniq := fun i => Subtype.ext i.property }
    simp only [Fintype.prod_unique,besqPairSlotSplit_fst]
    rfl

/-- Full-slot across-pair contact bound: the selected even coordinate and
a different slot's odd coordinate, with no added support or density premise. -/
theorem lintegral_besq_full_slots_cross_contact_le {I : Type*} [Fintype I] [DecidableEq I]
    {ν R ε : ℝ} (hν : 0 ≤ ν) (r s : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hrs : ∀ i, r i ≤ s i) (hR : 0 < R) (hε : 0 < ε)
    (j k : I) (hkj : k ≠ j) :
    (∫⁻ p : I → ℝ × ℝ, ENNReal.ofReal (besqGapHalfCurvatureCost ε (p j).2 (p k).1)*
      (∏ i, besqGibbsPairBoxWeight ν (r i) (s i) R (p i))
      ∂Measure.pi (fun _ => volume.prod volume)) ≤
      ENNReal.ofReal (4*R)*(ENNReal.ofReal R)^Fintype.card {i : I // i ≠ j} := by
  classical
  let W (i : I) := besqGibbsPairBoxWeight ν (r i) (s i) R
  let z (q : {i : I // i ≠ j} → ℝ × ℝ) := max 0 (min R (q ⟨k,hkj⟩).1)
  have hzm : Measurable z := measurable_const.max
    (measurable_const.min (measurable_fst.comp (measurable_pi_apply (⟨k,hkj⟩ : {i : I // i ≠ j}))))
  have hz (q : {i : I // i ≠ j} → ℝ × ℝ) : z q ∈ Icc 0 R :=
    ⟨le_max_left _ _,max_le hR.le (min_le_left _ _)⟩
  have hclamp (p : I → ℝ × ℝ) :
      ENNReal.ofReal (besqGapHalfCurvatureCost ε (p j).2 (p k).1)*(∏ i, W i (p i)) =
      ENNReal.ofReal (besqGapHalfCurvatureCost ε (p j).2 (max 0 (min R (p k).1)))*(∏ i, W i (p i)) := by
    by_cases hp : (∏ i, W i (p i))=0
    · simp only [hp,mul_zero]
    · have hk : W k (p k) ≠ 0 := by
        intro hk
        exact hp (Finset.prod_eq_zero (Finset.mem_univ k) hk)
      have hbox : 0<(p k).1 ∧ (p k).1<(p k).2 ∧ (p k).2<R := by
        by_contra hc
        exact hk (by simp [W,besqGibbsPairBoxWeight,hc])
      rw [min_eq_right (hbox.2.1.trans hbox.2.2).le,max_eq_right hbox.1.le]
  change (∫⁻ p : I → ℝ × ℝ, ENNReal.ofReal (besqGapHalfCurvatureCost ε (p j).2 (p k).1)*
    (∏ i, W i (p i)) ∂Measure.pi (fun _ => volume.prod volume)) ≤ _
  rw [show (∫⁻ p : I → ℝ × ℝ, ENNReal.ofReal (besqGapHalfCurvatureCost ε (p j).2 (p k).1)*
    (∏ i, W i (p i)) ∂Measure.pi (fun _ => volume.prod volume)) =
    (∫⁻ p : I → ℝ × ℝ, ENNReal.ofReal (besqGapHalfCurvatureCost ε (p j).2 (max 0 (min R (p k).1)))*
    (∏ i, W i (p i)) ∂Measure.pi (fun _ => volume.prod volume)) from lintegral_congr hclamp]
  have hmp := (measurePreserving_besqPairSlotSplit j).symm (besqPairSlotSplit j)
  rw [hmp.lintegral_map_equiv]
  have hbound := lintegral_besq_pairs_cross_contact_le_four hν (hr j) (hrs j)
    (fun i : {i : I // i ≠ j} => r i.val) (fun i : {i : I // i ≠ j} => s i.val)
    (fun i => hr i.val) (fun i => hrs i.val) hR hε z hzm hz
  apply le_trans (le_of_eq _) hbound
  apply lintegral_congr
  intro pq
  have he := (besqPairSlotSplit j).apply_symm_apply pq
  have hj : ((besqPairSlotSplit j).symm pq) j=pq.1 := by
    simpa only [besqPairSlotSplit_fst] using congrArg Prod.fst he
  have hk : ((besqPairSlotSplit j).symm pq) k=pq.2 ⟨k,hkj⟩ := by
    simpa only [besqPairSlotSplit_snd] using congrArg (fun w => w.2 ⟨k,hkj⟩) he
  rw [besqPairSlotSplit_prod j W,he,hj,hk]
  dsimp only [W,z]
  ac_rfl

theorem lintegral_besq_full_slots_cross_contact_le_pow {I : Type*} [Fintype I] [DecidableEq I]
    {ν R ε : ℝ} (hν : 0 ≤ ν) (r s : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hrs : ∀ i, r i ≤ s i) (hR : 0 < R) (hε : 0 < ε)
    (j k : I) (hkj : k ≠ j) :
    (∫⁻ p : I → ℝ × ℝ, ENNReal.ofReal (besqGapHalfCurvatureCost ε (p j).2 (p k).1)*
      (∏ i, besqGibbsPairBoxWeight ν (r i) (s i) R (p i))
      ∂Measure.pi (fun _ => volume.prod volume)) ≤
      (4*ENNReal.ofReal R)^Fintype.card I := by
  apply (lintegral_besq_full_slots_cross_contact_le hν r s hr hrs hR hε j k hkj).trans
  have hn : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨j⟩
  have hc : Fintype.card {i : I // i ≠ j}+1=Fintype.card I := by
    rw [Fintype.card_subtype_compl (fun i : I => i=j),Fintype.card_subtype_eq]
    omega
  have hR4 : ENNReal.ofReal R ≤ 4*ENNReal.ofReal R := le_mul_of_one_le_left' (by norm_num)
  rw [← hc]
  calc
    _ = (4*ENNReal.ofReal R)*(ENNReal.ofReal R)^Fintype.card {i : I // i ≠ j} := by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),ENNReal.ofReal_ofNat]
    _ ≤ (4*ENNReal.ofReal R)*(4*ENNReal.ofReal R)^Fintype.card {i : I // i ≠ j} :=
      mul_le_mul' le_rfl (pow_le_pow_left' hR4 _)
    _ = _ := by rw [pow_succ,mul_comm]

end MatrixBMDrift
