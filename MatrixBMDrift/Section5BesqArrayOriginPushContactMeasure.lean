module

public import MatrixBMDrift.Section5BesqArrayOriginPushGeometry
public import MatrixBMDrift.Section5BesqArrayOriginPushTerminalUniform
public import MatrixBMDrift.Section5BesqArrayOriginPushDensity
public import MatrixBMDrift.Section5BesqArrayOriginPushFubini

/-! Reduction of an actual zero-entrance Gibbs contact expectation to
independent lower pair integrals and the finite top determinant budget. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

open Set MeasureTheory Filter ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology

namespace MatrixBMDrift.AppendixB

/-- The rate-zero pair box is the bare speed/scale majorant, extended
by zero off its positive strict triangle. -/
theorem besqGibbsPairBoxWeight_zero_eq_power {ν x y R : ℝ} (hν : 0 ≤ ν)
    (hx : 0 < x) (hxy : x < y) (hyR : y < R) :
    besqGibbsPairBoxWeight ν 0 0 R (x,y) = ENNReal.ofReal
      (speedDensity (fun z => 2*z) (fun _ => 2*(ν+1)) x *
        scaleDensity (fun z => 2*z) (fun _ => 2*(ν+1)) y) := by
  rw [besqGibbsPairBoxWeight,ite_eq_left ⟨hx,hxy,hyR⟩]
  congr 1
  unfold besqGibbsScalarPairWeight
  have he : besselPhi ν 0 x = besselPhi ν 0 y := by simp [besselPhi]
  rw [he]
  field_simp [(besselPhi_pos hν le_rfl (hx.trans hxy).le).ne']

/-- A measurable nonnegative cost with the lower-pair moment estimate has
a uniform expectation bound on the actual positive-time zero-entrance
Gibbs array. The majorant is the checked terminal-block envelope. -/
theorem lintegral_zeroEntranceArrayLaw_le_of_pair_cost
    (j : ℕ) (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber (j+1)) (hμ : StrictMono μ.val)
    {t : Time} (ht : 0 < t) (ht1 : t ≤ 1)
    (G : Row (j+1) × (BesqOriginPairSlot j → ℝ × ℝ) → ℝ≥0∞) (hG : Measurable G)
    (C : ℝ≥0∞)
    (hW : Measurable (fun yz : Row (j+1) × (BesqOriginPairSlot j → ℝ × ℝ) =>
      ∏ p : BesqOriginPairSlot j, besqGibbsPairBoxWeight (δ/2-1) 0 0 (2*yz.1 (Fin.last j)) (yz.2 p)))
    (hInner : ∀ y : Row (j+1), y ∈ positiveChamber (j+1) →
      (∫⁻ z : BesqOriginPairSlot j → ℝ × ℝ,
        G (y,z) * ∏ p, besqGibbsPairBoxWeight (δ/2-1) 0 0 (2*y (Fin.last j)) (z p)) ≤
        C * ENNReal.ofReal ((y (Fin.last j))^(∑ i : Fin (j+1), i.val))) :
    (∫⁻ x, G (besqOriginArrayPairEquiv j x) ∂zeroEntranceArrayLaw (Nat.succ_pos j) δ μ t) ≤
      ENNReal.ofReal ((∏ i : Fin (j+1), (1/2 : ℝ)^i.val) /
        (∏ i : Fin (j+1), doubleBesselZeroCoefficient (δ/2-1) i.val)) *
      C * (∫⁻ y in positiveChamber (j+1),
        ENNReal.ofReal (besqArrayTerminalMomentEnvelope (δ/2-1) (μ.val (Fin.last j)/2)
          (∑ i : Fin (j+1), i.val) y)) := by
  classical
  let hn := Nat.succ_pos j
  let ν := δ/2-1
  let θ := μ.val (Fin.last j)/2
  let m := ∑ i : Fin (j+1), i.val
  let S := positiveChamber (j+1)
  let e := besqOriginArrayPairEquiv j
  let A : ℝ := (∏ i : Fin (j+1), (1/2 : ℝ)^i.val) /
    (∏ i : Fin (j+1), doubleBesselZeroCoefficient ν i.val)
  let T (y : Row (j+1)) : ℝ := |(Matrix.of fun i k : Fin (j+1) =>
    besqArrayTerminalScalar ν θ t i.val (y k)).det|
  let H := S.indicator (fun y => ENNReal.ofReal (T y))
  let W (yz : Row (j+1) × (BesqOriginPairSlot j → ℝ × ℝ)) :=
    ∏ p : BesqOriginPairSlot j, besqGibbsPairBoxWeight ν 0 0 (2*yz.1 (Fin.last j)) (yz.2 p)
  let B (y : Row (j+1)) := ENNReal.ofReal ((y (Fin.last j))^m)
  let ρ := zeroEntranceArrayLebesgueDensity hn δ μ t
  have hν : 0 ≤ ν := by dsimp [ν]; linarith
  have hθ : 0 ≤ θ := div_nonneg (μ.property.1 _) (by norm_num)
  have hA : 0 ≤ A := div_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
    (Finset.prod_nonneg fun i _ => (doubleBesselZeroCoefficient_pos hν i.val).le)
  have hH : Measurable H := measurable_besqArrayTerminal_abs_indicator hν ht
  have hB : Measurable B := ((measurable_pi_apply (Fin.last j)).pow_const _).ennreal_ofReal
  have hS : MeasurableSet S := measurableSet_positiveChamber _
  have hDom : ∀ᵐ x : HalfArray (j+1) ∂volume, ρ x ≤ ENNReal.ofReal A * H (e x).1 * W (e x) := by
    filter_upwards [ae_arrayAdjacentSeparated (j+1)] with x hsep
    by_cases hx : InHalfArray x
    · have hTop : topRow hn x ∈ S := topRow_mem_positiveChamber hn hx.1
      have hTopE : (e x).1 = topRow hn x := besqOriginArrayPairEquiv_top j x
      have hTop' := hTopE ▸ hTop
      have hTopPos : 0 < (e x).1 (Fin.last j) := hTop'.1 _
      have hR : (e x).1 (Fin.last j) < 2*(e x).1 (Fin.last j) := by linarith only [hTopPos]
      have hWeights : W (e x) =
          ENNReal.ofReal (∏ k ∈ Finset.range j, besqGibbsPowerLayerWeight ν x k) := by
        rw [besqOriginArrayPairEquiv_power]
        unfold W
        have hPair (p : BesqOriginPairSlot j) := besqOriginArrayPairEquiv_pairBox j hx p
        have hxy (p : BesqOriginPairSlot j) : ((e x).2 p).1 < ((e x).2 p).2 := by
          have he := (hsep p.1.val (by simpa only [Nat.add_sub_cancel] using p.1.isLt)).1 p.2 p.2
          apply lt_of_le_of_ne (hPair p).2.1
          simpa only [e,besqOriginArrayPairEquiv_pairs, arrayOddRow,arrayEvenRow] using he
        let w (p : BesqOriginPairSlot j) :=
          speedDensity (fun z => 2*z) (fun _ => 2*(ν+1)) ((e x).2 p).1 *
          scaleDensity (fun z => 2*z) (fun _ => 2*(ν+1)) ((e x).2 p).2
        calc
          _ = ∏ p, ENNReal.ofReal (w p) := Finset.prod_congr rfl fun p _ =>
            besqGibbsPairBoxWeight_zero_eq_power hν (hPair p).1 (hxy p) ((hPair p).2.2.trans_lt hR)
          _ = _ := by
            rw [ENNReal.ofReal_prod_of_nonneg]
            intro p _
            apply mul_nonneg
            · unfold speedDensity
              exact inv_nonneg.mpr (mul_nonneg (by linarith only [(hPair p).1]) (scaleDensity_pos _ _ _).le)
            · exact (scaleDensity_pos _ _ _).le
      have hρ : ρ x = ENNReal.ofReal (zeroEntranceArrayDensity hn δ μ.val t x) := by
        unfold ρ zeroEntranceArrayLebesgueDensity zeroEntranceArrayDensity
        rw [indicator_of_mem hTop,indicator_of_mem (show x ∈ {x : HalfArray (j+1) | InHalfArray x} from hx)]
        exact (ENNReal.ofReal_mul (driftSpectralDensity_zero_nonneg_of_strict hν μ hμ t ht hTop)).symm
      have hBasic := zeroEntranceArrayDensity_abs_le_power hn δ hδ μ.val hμ μ.property.1 t hx
      have hTrow : T (e x).1 = |zeroEntranceArrayTerminal hn δ μ.val t x| := by
        unfold T
        rw [hTopE,zeroEntranceArrayTerminal_eq_terminalScalar]
        rfl
      rw [hρ,hWeights,show H (e x).1 = ENNReal.ofReal (T (e x).1) from indicator_of_mem hTop' _,
        hTrow,← ENNReal.ofReal_mul hA,← ENNReal.ofReal_mul (mul_nonneg hA (abs_nonneg _))]
      apply ENNReal.ofReal_le_ofReal
      exact (le_abs_self _).trans hBasic
    · have hρ : ρ x = 0 := by
        simp [ρ,zeroEntranceArrayLebesgueDensity,hx]
      rw [hρ]
      exact zero_le
  let U (yz : Row (j+1) × (BesqOriginPairSlot j → ℝ × ℝ)) := G yz * W yz
  have hU : Measurable U := hG.mul hW
  rw [zeroEntranceArrayLaw_eq_withDensity hn δ hδ μ hμ t ht]
  have hGe : Measurable (fun x : HalfArray (j+1) => G (e x)) := hG.comp e.measurable
  rw [lintegral_withDensity_eq_lintegral_mul volume
      (measurable_zeroEntranceArrayLebesgueDensity hn δ hδ μ hμ t ht) hGe]
  calc
    _ ≤ ∫⁻ x : HalfArray (j+1), ENNReal.ofReal A * (H (e x).1 * U (e x)) := by
      apply lintegral_mono_ae
      filter_upwards [hDom] with x hx
      refine (mul_le_mul' hx (le_refl (G (e x)))).trans_eq ?_
      dsimp only [U]
      ac_rfl
    _ = ∫⁻ yz : Row (j+1) × (BesqOriginPairSlot j → ℝ × ℝ), ENNReal.ofReal A * (H yz.1 * U yz) :=
      ((measurePreserving_besqOriginArrayPairEquiv j).lintegral_map_equiv
        (fun yz => ENNReal.ofReal A * (H yz.1 * U yz))).symm
    _ = ENNReal.ofReal A * ∫⁻ y : Row (j+1), H y * ∫⁻ z, U (y,z) := by
      have hm : Measurable (fun yz : Row (j+1) × (BesqOriginPairSlot j → ℝ × ℝ) => H yz.1 * U yz) :=
        (hH.comp measurable_fst).mul hU
      rw [lintegral_const_mul _ hm]
      change ENNReal.ofReal A * (∫⁻ yz, H yz.1 * U yz ∂volume.prod volume) = _
      rw [lintegral_prod _ hm.aemeasurable]
      congr 1
      apply lintegral_congr
      intro y
      have hm' : Measurable (fun z : BesqOriginPairSlot j → ℝ × ℝ => U (y,z)) :=
        hU.comp (measurable_const.prodMk measurable_id)
      exact lintegral_const_mul (H y) hm'
    _ ≤ ENNReal.ofReal A * ∫⁻ y : Row (j+1), H y * (C * B y) := by
      apply mul_le_mul' le_rfl
      apply lintegral_mono
      intro y
      change H y * (∫⁻ z, U (y,z)) ≤ H y * (C * B y)
      by_cases hy : y ∈ S
      · exact mul_le_mul' le_rfl (hInner y hy)
      · rw [show H y = 0 from indicator_of_notMem hy _,zero_mul,zero_mul]
    _ = ENNReal.ofReal A * C * ∫⁻ y in S, ENNReal.ofReal (T y * (y (Fin.last j))^m) := by
      have he : (fun y : Row (j+1) => H y * (C * B y)) =
          fun y => C * (H y * B y) := by funext y; ac_rfl
      have hm : Measurable (fun y => H y * B y) := hH.mul hB
      have hw : (∫⁻ y, H y * B y) = ∫⁻ y in S, ENNReal.ofReal (T y * (y (Fin.last j))^m) := by
        rw [← lintegral_indicator hS]
        apply lintegral_congr
        intro y
        change H y * B y = S.indicator (fun z => ENNReal.ofReal (T z * (z (Fin.last j))^m)) y
        by_cases hy : y ∈ S
        · rw [show H y = ENNReal.ofReal (T y) from indicator_of_mem hy _,indicator_of_mem hy]
          exact (ENNReal.ofReal_mul (abs_nonneg _)).symm
        · rw [show H y = 0 from indicator_of_notMem hy _,indicator_of_notMem hy,zero_mul]
      rw [he,lintegral_const_mul _ hm,hw,mul_assoc]
    _ ≤ _ := mul_le_mul' le_rfl (lintegral_besqArrayTerminal_weighted_le_envelope hν hθ ht ht1 (Fin.last j))

end MatrixBMDrift.AppendixB
